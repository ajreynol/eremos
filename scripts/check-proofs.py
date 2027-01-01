#!/usr/bin/env python3
"""Let Ethos check the proofs that Eremos prints, and the rules in proofs/eo/.

Without files, this checks that all files of the signature load, that the rules accept the steps in
test/proofs/rules.txt that they should and reject the others, and that the examples in test/proofs/ have
proofs. With `--random COUNT`, it takes the scripts of scripts/compare.py. With files, it says how far their
proofs get. scripts/README.md explains the results."""

import argparse
import collections
import concurrent.futures
import importlib.util
import itertools
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import threading
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
SIGNATURE = ROOT / "proofs" / "eo" / "Skepe.eo"
TESTS = ROOT / "test" / "proofs"

RESERVED = ("_", "!", "as", "let", "forall", "exists", "match", "par")

# What Ethos says at the end. A proof is incomplete if it has a step of the rule `todo`.
ANSWERS = ("correct", "incomplete")


def run(command, timeout):
    """The output of a command, or nothing if it takes too long."""
    try:
        done = subprocess.run([str(c) for c in command], capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return None
    return (done.stdout + done.stderr).decode(errors="replace")


def verdict(output):
    """The answer of Ethos, or its error."""
    if output is None:
        return "timeout"
    error = re.search(r"Error: .*", output, re.S)
    if error:
        return " ".join(error[0].split())
    return next((line for line in output.splitlines() if line in ANSWERS), output[-300:])


# --- Scripts ---

def parse(text):
    """The commands of a script as nested lists of tokens."""
    stack = [[]]
    for token in re.findall(r';[^\n]*|"(?:[^"]|"")*"|\|[^|]*\||[()]|[^\s()"|;]+', text):
        if token == "(":
            stack.append([])
        elif token == ")":
            done = stack.pop()
            stack[-1].append(done)
        elif not token.startswith(";"):
            # `x` and `|x|` are the same symbol.
            simple = re.fullmatch(r"\|([A-Za-z~!@$%^&*_+=<>.?/-][\w~!@$%^&*+=<>.?/-]*)\|", token)
            stack[-1].append(simple[1] if simple and simple[1] not in RESERVED else token)
    return stack[0]


def show(term):
    return term if isinstance(term, str) else "(" + " ".join(map(show, term)) + ")"


def readable(commands):
    """The commands without two things that Ethos does not know: names of terms (`:named`), and testers
    that are called `is-C`."""
    own = {c[1] for c in commands if c[0] in ("define-fun", "declare-fun", "define-const", "declare-const")}
    names = named = {}
    # Symbols in what replaces a name. A variable that is bound where the name is used cannot be called that.
    taken = set()

    def symbols(term):
        return {term} if isinstance(term, str) else {x for t in term for x in symbols(t)}

    def bind(variables, names):
        return {**names, **{x: f"{x.strip('|')}!".join("||") if x in taken else x for x in variables}}

    def change(term, names):
        if isinstance(term, str):
            return names.get(term, term)
        if term and term[0] == "!":
            body = change(term[1], names)
            for key, value in zip(term[2:], term[3:]):
                if key == ":named":
                    named[value] = body
                    taken.update(symbols(body))
            return body
        if term and term[0] == "let":
            inner = bind([x for x, _ in term[1]], names)
            return ["let", [[inner[x], change(t, names)] for x, t in term[1]], change(term[2], inner)]
        if term and term[0] in ("forall", "exists"):
            inner = bind([x for x, _ in term[1]], names)
            return [term[0], [[inner[x], sort] for x, sort in term[1]], change(term[2], inner)]
        if term and isinstance(term[0], str) and term[0].startswith("is-") and term[0] not in own:
            term = [["_", "is", term[0][3:]], *term[1:]]
        return [change(t, names) for t in term]

    result = []
    for c in commands:
        if c[0] == "define-fun":
            inner = bind([x for x, _ in c[2]], names)
            c = [*c[:2], [[inner[x], sort] for x, sort in c[2]], c[3], change(c[4], inner)]
        elif c[0] in ("assert", "define-const"):
            c = [*c[:-1], change(c[-1], dict(names))]
        result.append(c)
    return result


def questions(commands):
    """A script with one question for each `check-sat`, without `push` and `pop`."""
    levels = [[]]
    for command in commands:
        name = command[0]
        if name == "push":
            levels += [[] for _ in range(int(command[1]) if command[1:] else 1)]
        elif name == "pop":
            count = int(command[1]) if command[1:] else 1
            levels = levels[:len(levels) - count]
        elif name == "reset-assertions":
            levels = [[c for level in levels for c in level if c[0] != "assert"]]
        elif name in ("check-sat", "check-sat-assuming"):
            extra = [["assert", t] for t in command[1]] if command[1:] else []
            yield [c for level in levels for c in level] + extra + [["check-sat"]]
        elif name.startswith(("set-logic", "declare-", "define-", "assert")):
            levels[-1].append(command)


# --- Proofs ---

def check(options, path, folder):
    """Print a proof for a file and check it: the answer, what Ethos says, the kinds of steps without a rule,
    and the times."""
    proof = folder / (re.sub(r"\W", "_", str(path))[-80:] + ".proof")
    proof.unlink(missing_ok=True)
    start = time.time()
    steps = ["--steps", options.steps] if options.steps else []
    output = run([options.eremos, *steps, "--proof", proof, path], options.timeout)
    solved = time.time()
    if output is None:
        return "timeout", "", {}, 0, 0
    answer = next((x for x in output.splitlines() if x in ("sat", "unsat", "unknown")), "error")
    if answer == "error":
        return answer, "no answer: " + output[:200], {}, solved - start, 0
    if answer != "unsat":
        return answer, "", {}, solved - start, 0
    if not proof.exists():
        return answer, "no proof: " + output.splitlines()[-1], {}, solved - start, 0
    result, missing = ask_ethos(options, proof, path)
    return answer, result, missing, solved - start, time.time() - solved


def ask_ethos(options, proof, path):
    """What Ethos says about a proof for a file with one question, and the kinds of steps without a rule."""
    missing = collections.Counter(re.findall(r':rule todo .*:args \("([^"]*)"\)\)$', proof.read_text(), re.M))
    text = path.read_text(errors="replace")
    reference = path
    commands = parse(text)
    if commands != readable(commands):
        reference = proof.with_suffix(".smt2")
        reference.write_text("\n".join(map(show, readable(commands))) + "\n")
    logic = next((c[1] for c in commands if c[0] == "set-logic"), "")
    result = verdict(run([options.ethos, f"--include={SIGNATURE}", f"--reference={reference}",
                          "--reference-define-fun=macro",
                          *(["--normalize-num"] if re.search("(LRA|NRA|RDL)$", logic) else []), proof],
                         options.timeout))
    if result.startswith(f"Error: {reference}:"):
        result = "unreadable: " + result
    return result, dict(missing)


def is_wrong(result):
    """Ethos rejects a step, or there is no proof."""
    return result not in ("", "timeout", *ANSWERS) and not result.startswith(("unreadable", "no answer"))


def report(results):
    """Print the errors and how many proofs there are of each kind. Return whether all is well."""
    kinds = collections.Counter()
    missing = collections.Counter()
    for path, (answer, result, steps, _, _) in results:
        kinds[f"{answer} {result.split(':')[0]}".strip() if not is_wrong(result) else "unsat, wrong"] += 1
        missing.update(steps.keys())
        if is_wrong(result):
            print(f"{path}: {result[:600]}")
    for kind, count in kinds.most_common():
        print(f"{count:7} {kind}")
    if missing:
        print("proofs with steps without a rule:", ", ".join(f"{k} {n}" for k, n in missing.most_common()))
    return not any(is_wrong(r[1]) for _, r in results)


def check_all(options, paths, folder):
    # Some scripts have thousands of `let` inside each other.
    sys.setrecursionlimit(100_000)
    threading.stack_size(512 * 1024 * 1024)
    with concurrent.futures.ThreadPoolExecutor(options.jobs) as pool:
        return list(zip(paths, pool.map(lambda p: check(options, p, folder), paths)))


# --- Tests ---

def check_signature(options):
    files = sorted((ROOT / "proofs" / "eo").rglob("*.eo"))
    with concurrent.futures.ThreadPoolExecutor(options.jobs) as pool:
        results = list(pool.map(lambda f: verdict(run([options.ethos, "--parse-signature", f], options.timeout)),
                                files))
    wrong = [f"{f}: {r}" for f, r in zip(files, results) if r != "correct"]
    print(*wrong, f"{len(files)} files of the signature, {len(wrong)} wrong", sep="\n")
    return not wrong


def check_rules(options, folder):
    """Each line of rules.txt is `accept PROOF` or `reject PROOF`. The last step is the one that matters."""
    declarations = (TESTS / "rules-declarations.txt").read_text()
    lines = [(n, line) for n, line in enumerate((TESTS / "rules.txt").read_text().splitlines(), 1)
             if line and not line.startswith("#")]

    def test(numbered):
        number, line = numbered
        kind, proof = line.split(None, 1)
        path = folder / f"rule{number}.proof"
        path.write_text(declarations + proof + "\n")
        result = verdict(run([options.ethos, f"--include={SIGNATURE}", path], options.timeout))
        rule = re.findall(r":rule (\S+)", proof)[-1]
        expected = result == "correct" if kind == "accept" else \
            result != "correct" and re.search(rf"\brule {re.escape(rule)}\b", result) is not None
        return None if expected else f"rules.txt:{number}: {kind}, but: {result[:500]}"

    with concurrent.futures.ThreadPoolExecutor(options.jobs) as pool:
        wrong = [r for r in pool.map(test, lines) if r]
    print(*wrong, f"{len(lines)} steps for the rules, {len(wrong)} wrong", sep="\n")
    return not wrong


def check_examples(options, folder):
    """An example has a proof without gaps, unless its first line is `; incomplete: STEPS`."""
    paths = sorted(TESTS.glob("*.smt2"))
    wrong = []
    for path, (answer, result, missing, _, _) in check_all(options, paths, folder):
        gaps = re.match(r"; incomplete: (.*)", path.read_text())
        expected = ("incomplete", set(gaps[1].split(", "))) if gaps else ("correct", set())
        if (answer, result, set(missing)) != ("unsat", *expected):
            wrong.append(f"{path.relative_to(ROOT)}: {answer} {result[:500]} {missing or ''}")
    print(*wrong, f"{len(paths)} examples, {len(wrong)} wrong", sep="\n")
    return not wrong


def dumps(output):
    """The answers in the output of `--dump-proofs`, each with the lines of its proof."""
    lines = iter(output.splitlines())
    result = []
    for line in lines:
        if line in ("sat", "unsat", "unknown"):
            result.append((line, None))
        elif line == "(":
            result[-1] = (result[-1][0], list(itertools.takewhile(lambda x: x != ")", lines)))
    return result


def check_dumps(options, paths, folder, complete=True):
    """Scripts can have several questions. Each proof has to be right for a script with only its question."""
    def test(path):
        output = run([options.eremos, *(["--steps", options.steps] if options.steps else []), "--dump-proofs", path],
                     options.timeout)
        answers = dumps(output or "")
        scripts = list(questions(readable(parse(path.read_text()))))
        if len(answers) != len(scripts):
            return 0, [f"{path.name}: {len(answers)} answers for {len(scripts)} questions: {(output or 'timeout')[-300:]}"]
        wrong = []
        for number, ((answer, lines), script) in enumerate(zip(answers, scripts), 1):
            if answer != "unsat":
                continue
            if lines is None:
                wrong.append(f"{path.name}, question {number}: no proof")
                continue
            question = folder / f"{path.stem}-question-{number}.smt2"
            question.write_text("\n".join(map(show, script)) + "\n")
            proof = question.with_suffix(".proof")
            proof.write_text("\n".join(lines) + "\n")
            result, _ = ask_ethos(options, proof, question)
            if is_wrong(result) or complete and result != "correct":
                wrong.append(f"{path.name}, question {number}: {result[:500]}")
        return sum(answer == "unsat" for answer, _ in answers), wrong

    with concurrent.futures.ThreadPoolExecutor(options.jobs) as pool:
        results = list(pool.map(test, paths))
    wrong = [w for _, some in results for w in some]
    print(*wrong, f"{sum(n for n, _ in results)} proofs in {len(paths)} scripts with several questions, "
          f"{len(wrong)} wrong", sep="\n")
    return not wrong


def random_scripts(options, folder):
    spec = importlib.util.spec_from_file_location("compare", ROOT / "scripts" / "compare.py")
    compare = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(compare)
    for seed in range(options.seed, options.seed + options.random):
        script = readable(parse(compare.Generator(seed).script()))
        for number, question in enumerate(questions(script), 1):
            path = folder / f"random-{seed}-{number}.smt2"
            path.write_text("\n".join(map(show, question)) + "\n")
            yield path


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("files", nargs="*", type=pathlib.Path, help="files with one question")
    parser.add_argument("--ethos", default=ROOT / ".ethos" / "ethos",
                        help="Ethos (default: the one that scripts/get-ethos.sh builds)")
    parser.add_argument("--eremos", default=ROOT / ".lake" / "build" / "bin" / "eremos", help="the solver")
    parser.add_argument("--random", type=int, metavar="COUNT", help="check proofs of this many random scripts")
    parser.add_argument("--seed", type=int, default=1, help="the seed of the first random script")
    parser.add_argument("--steps", type=int, help="the step limit for Eremos")
    parser.add_argument("--timeout", type=float, default=60, help="seconds for each program and file")
    parser.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) // 2))
    parser.add_argument("--keep", type=pathlib.Path, help="write scripts and proofs to this folder and keep them")
    options = parser.parse_args()
    for program, script in ((options.eremos, "lake build"), (options.ethos, "scripts/get-ethos.sh")):
        if not os.access(program, os.X_OK):
            parser.error(f"{program} is missing (run {script})")
    if options.random:
        options.steps = options.steps or 1000
    with tempfile.TemporaryDirectory() as temporary:
        folder = options.keep or pathlib.Path(temporary)
        folder.mkdir(parents=True, exist_ok=True)
        if options.random:
            return report(check_all(options, list(random_scripts(options, folder)), folder))
        if options.files:
            results = check_all(options, options.files, folder)
            for path, (answer, result, missing, solving, checking) in results:
                gaps = f" ({', '.join(f'{k} {n}' for k, n in missing.items())})" if missing else ""
                print(f"{path}: {answer} {'wrong' if is_wrong(result) else result}{gaps} "
                      f"[{solving:.2f} s, Ethos {checking:.2f} s]")
            return report(results)
        several = sorted((TESTS / "incremental").glob("*.smt2"))
        return all([check_signature(options), check_rules(options, folder), check_examples(options, folder),
                    check_dumps(options, several, folder)])


if __name__ == "__main__":
    sys.exit(0 if main() else 1)
