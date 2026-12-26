#!/usr/bin/env python3
"""Run solvers on SMT-LIB files.

    scripts/benchmark.py DIR [--logic L]... [--without L]... [--count N] [--held-out | --all]
                         [--timeout S] [--memory MB] [--jobs N] [--solver FILE]...
                         [--output FILE [--report]]

DIR has one directory for each logic, as in a release of SMT-LIB. Logics are patterns, such as
`QF_*`. The sample depends only on the names of the files. A quarter of the files are held out:
they are run with `--held-out`, to see whether a change that helps on the sample helps elsewhere.
Look at the totals for them, and never at a single file. `--all` runs every file, and is for
reports, not for finding out what to work on.

With several solvers, it also says how many files each of them solves alone, and on which files
they contradict each other.

With `--output`, each result is added to a file with one JSON object in each line. A run that is
started again with the same file leaves out what is in it. The files of all logics are mixed, so
that the first results are a sample of all of them. `--report` runs nothing, and reports what is in
the file for those that all solvers have run on. It can be used while another run adds to it.

Exits with 1 if an answer contradicts the status recorded in a file, or that of another solver.
"""

import argparse
import collections
import concurrent.futures
import contextlib
import fnmatch
import hashlib
import json
import os
import pathlib
import re
import signal
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
EREMOS = ROOT / ".lake" / "build" / "bin" / "eremos"

# An access out of bounds in Eremos ends the run, instead of a message that nobody sees.
ENVIRONMENT = {**os.environ, "LEAN_ABORT_ON_PANIC": "1"}

KINDS = ["sat", "unsat", "unknown", "timeout", "memory", "error"]


def sample(directory, logic, count, part):
    """The first files in the order of their hashes, of one of the two parts or of both, with these."""
    files = []
    for path in (directory / logic).rglob("*.smt2"):
        digest = hashlib.sha256(str(path.relative_to(directory)).encode()).digest()
        if part == "all" or (digest[0] < 64) == (part == "held out"):
            files.append((digest, path))
    return sorted(files)[:count]


def status(path):
    match = re.search(rb"\(set-info\s+:status\s+(sat|unsat)\s*\)", path.read_bytes())
    return match.group(1).decode() if match else None


def answer(solver, path, timeout, memory):
    """The answer, and what the solver says about it if there is none."""
    limit = ["prlimit", f"--as={memory * 2 ** 20}"] if memory else []
    with subprocess.Popen([*limit, solver, str(path)], stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, env=ENVIRONMENT, start_new_session=True) as run:
        try:
            stdout, stderr = run.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            return "timeout", ""
        finally:
            # A solver can start others, such as a portfolio. They would go on without it, and slow
            # down everything that is measured later.
            with contextlib.suppress(ProcessLookupError):
                os.killpg(run.pid, signal.SIGKILL)
    words = stdout.decode(errors="replace").split()
    message = (stderr or stdout).decode(errors="replace").strip()
    if re.search(r"out of memory|bad_alloc|memory exhausted", message):
        return "memory", ""
    if words and words[-1] in ("sat", "unsat"):
        return words[-1], ""
    kind = "unknown" if words and words[-1] == "unknown" else "error"
    return kind, message[:300] or f"exit code {run.returncode}"


def measure(task, args):
    solver, logic, path = task
    start = time.monotonic()
    result, message = answer(solver, path, args.timeout, args.memory)
    return {"solver": solver, "logic": logic, "file": str(path.relative_to(args.directory)),
            "answer": result, "seconds": round(time.monotonic() - start, 2),
            "status": status(path), "message": message}


def compare(results, solvers):
    """Print what each solver solves alone. Returns the files on which two solvers disagree."""
    answers = collections.defaultdict(dict)
    for result in results:
        if result["answer"] in ("sat", "unsat"):
            answers[result["file"]][result["solver"]] = result["answer"]
    alone = collections.Counter(next(iter(by)) for by in answers.values() if len(by) == 1)
    print(f"{len(answers):>9} files solved by at least one solver")
    for solver in solvers:
        print(f"{alone[solver]:>9} only by {solver}")
    return [(file, by) for file, by in sorted(answers.items()) if len(set(by.values())) > 1]


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("directory", type=pathlib.Path)
    parser.add_argument("--logic", action="append", help="logics to run, as patterns")
    parser.add_argument("--without", action="append", default=[], help="logics to leave out")
    parser.add_argument("--count", type=int, default=100,
                        help="the most files of a logic (0 for no limit)")
    part = parser.add_mutually_exclusive_group()
    part.add_argument("--held-out", dest="part", action="store_const", const="held out")
    part.add_argument("--all", dest="part", action="store_const", const="all")
    parser.set_defaults(part="sample")
    parser.add_argument("--timeout", type=float, default=2.5, help="seconds for a file")
    # Eremos needs more than 3000 to start, for the stacks of its threads. They are hardly used.
    parser.add_argument("--memory", type=int, default=8192,
                        help="megabytes of address space for a solver (0 for no limit)")
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--solver", action="append")
    parser.add_argument("--output", type=pathlib.Path)
    parser.add_argument("--report", action="store_true", help="only report what is in the output file")
    parser.add_argument("--reasons", type=int, default=0, metavar="N",
                        help="list the N most frequent reasons for having no answer")
    args = parser.parse_args()
    patterns = args.logic or ["QF_LIA", "QF_NIA", "QF_IDL", "QF_BV"]
    solvers = args.solver or [str(EREMOS)]
    logics = [path.name for path in sorted(args.directory.iterdir()) if path.is_dir()
              and any(fnmatch.fnmatchcase(path.name, p) for p in patterns)
              and not any(fnmatch.fnmatchcase(path.name, p) for p in args.without)]

    files = sorted((digest, logic, path) for logic in logics
                   for digest, path in sample(args.directory, logic, args.count or None, args.part))
    tasks = [(solver, logic, path) for _, logic, path in files for solver in solvers]
    if not tasks:
        sys.exit("no files found")
    results = []
    if args.output and args.output.exists():
        wanted = {(solver, str(path.relative_to(args.directory))) for solver, _, path in tasks}
        text = args.output.read_text()
        for line in text.splitlines():
            try:
                result = json.loads(line)
            except ValueError:
                # Another run is just writing this line, or was stopped when it did.
                continue
            if (result["solver"], result["file"]) in wanted:
                results.append(result)
        done = {(result["solver"], result["file"]) for result in results}
        tasks = [(solver, logic, path) for solver, logic, path in tasks
                 if (solver, str(path.relative_to(args.directory))) not in done]
        print(f"{len(done)} results from before, {len(tasks)} to go", file=sys.stderr)
        if text and not text.endswith("\n") and not args.report:
            with args.output.open("a") as output:
                output.write("\n")
    if args.report:
        number = collections.Counter(result["file"] for result in results)
        results = [result for result in results if number[result["file"]] == len(solvers)]
        tasks = []
        if not results:
            sys.exit("no results to report")

    output = args.output.open("a") if args.output and not args.report else None
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        try:
            for number, result in enumerate(pool.map(lambda task: measure(task, args), tasks), 1):
                results.append(result)
                if output:
                    output.write(json.dumps(result) + "\n")
                    output.flush()
                if number % 500 == 0:
                    print(f"{number} of {len(tasks)}", file=sys.stderr)
        except KeyboardInterrupt:
            pool.shutdown(cancel_futures=True)
            sys.exit("stopped")

    totals = collections.defaultdict(collections.Counter)
    for result in results:
        for logic in (result["logic"], "total"):
            totals[logic, result["solver"]][result["answer"]] += 1
    width = max(len(logic) for logic, _ in totals) + 1
    print(f"{'logic':<{width}}" + "".join(f"{word:>9}" for word in ["files", "solved"] + KINDS)
          + "  solver")
    for (logic, solver), total in sorted(totals.items(), key=lambda t: (t[0][0] == "total", t[0])):
        row = [sum(total.values()), total["sat"] + total["unsat"]] + [total[kind] for kind in KINDS]
        print(f"{logic:<{width}}" + "".join(f"{cell:>9}" for cell in row) + f"  {solver}")
    if args.reasons:
        reasons = collections.Counter((result["logic"], result["message"].split("\n")[-1])
                                      for result in results if result["message"])
        for (logic, message), number in reasons.most_common(args.reasons):
            print(f"{number:>6}  {logic}: {message}")
    wrong = [result for result in results if {result["answer"], result["status"]} == {"sat", "unsat"}]
    for result in wrong:
        print(f"{result['solver']} answers {result['answer']}: {result['file']}")
    disagreements = compare(results, solvers) if len(solvers) > 1 else []
    for file, by in disagreements:
        print(f"disagreement: {', '.join(f'{s} answers {a}' for s, a in by.items())}: {file}")
    sys.exit(1 if wrong or disagreements else 0)


if __name__ == "__main__":
    main()
