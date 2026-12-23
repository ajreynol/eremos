#!/usr/bin/env python3
"""Compare Eremos with another SMT solver on random scripts.

The theorems about Eremos start from the problem that its reader produces, so the
reader needs testing. This generates scripts that use every construct the reader
accepts, runs both solvers, and compares the answers one by one. Constants have
few values, and many have one, so that Eremos can decide most of them.

    scripts/compare.py --reference cvc5 --count 200 --seed 1

A script on which the solvers disagree is saved in scratch/. The exit code is 1 if
there is one, or if Eremos fails on a script.
"""

import argparse
import collections
import concurrent.futures
import os
import pathlib
import random
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
EREMOS = ROOT / ".lake/build/bin/eremos"


class Generator:
    """Writes one script."""

    def __init__(self, seed):
        self.rng = random.Random(seed)
        self.lines = []
        self.fresh = 0
        # The names that can be used, by sort. The scopes of push and pop nest.
        self.names = {"Bool": [], "Int": []}
        self.functions = []

    def new_name(self, prefix):
        self.fresh += 1
        name = f"{prefix}{self.fresh}"
        # Names that need quotes, names of operators with a change, and plain ones.
        return self.rng.choice([name] * 4 + [f"|{name} b|", f"|{name}|", f"<{name}", f"|let {name}|"])

    def use(self, name):
        """The name as written, or with quotes that change nothing."""
        if not name.startswith("|") and self.rng.random() < 0.2:
            return f"|{name}|"
        return name

    def literal(self):
        n = self.rng.choice([0, 1, 2, 3, 5, 7, 12, 40])
        return f"(- {n})" if self.rng.random() < 0.3 else str(n)

    def divisor(self):
        n = self.rng.choice([1, 2, 3, 5, 7])
        return f"(- {n})" if self.rng.random() < 0.4 else str(n)

    def leaf(self, sort, scope):
        names = scope[sort]
        if names and self.rng.random() < 0.8:
            return self.use(self.rng.choice(names))
        return self.rng.choice(["true", "false"]) if sort == "Bool" else self.literal()

    def let(self, sort, depth, scope):
        bindings, inner = [], {s: list(names) for s, names in scope.items()}
        bound = set()
        for _ in range(self.rng.randint(1, 3)):
            s = self.rng.choice(["Bool", "Int"])
            # Often reuse a name, possibly of the other sort, to test shadowing.
            old = [n for names in scope.values() for n in names]
            name = self.rng.choice(old) if old and self.rng.random() < 0.5 else self.new_name("l")
            if name.strip("|") in bound:
                continue
            bound.add(name.strip("|"))
            bindings.append(f"({name} {self.term(s, depth - 1, scope)})")
            for names in inner.values():
                names[:] = [n for n in names if n.strip("|") != name.strip("|")]
            inner[s] = inner[s] + [name] * 3
        return f"(let ({' '.join(bindings)}) {self.term(sort, depth - 1, inner)})"

    def term(self, sort, depth, scope):
        rng = self.rng
        if depth <= 0 or rng.random() < 0.1:
            return self.leaf(sort, scope)

        def terms(s, least, most):
            return " ".join(self.term(s, depth - 1, scope) for _ in range(rng.randint(least, most)))

        if rng.random() < 0.15:
            return self.let(sort, depth, scope)
        if rng.random() < 0.05:
            return f"(! {self.term(sort, depth - 1, scope)} :note (a |b c| \"d\") :flag)"
        functions = [f for f in self.functions if f[2] == sort]
        if functions and rng.random() < 0.2:
            name, params, _ = rng.choice(functions)
            args = " ".join(self.term(s, depth - 1, scope) for s in params)
            return f"({self.use(name)} {args})"
        if rng.random() < 0.12:
            return f"(ite {terms('Bool', 1, 1)} {terms(sort, 2, 2)})"
        if sort == "Bool":
            return rng.choice([
                lambda: f"(not {terms('Bool', 1, 1)})",
                lambda: f"(and {terms('Bool', 2, 4)})",
                lambda: f"(or {terms('Bool', 2, 4)})",
                lambda: f"(xor {terms('Bool', 2, 3)})",
                lambda: f"(=> {terms('Bool', 2, 4)})",
                lambda: f"(= {terms('Bool', 2, 3)})",
                lambda: f"(distinct {terms('Bool', 2, 3)})",
                lambda: f"(= {terms('Int', 2, 3)})",
                lambda: f"(distinct {terms('Int', 2, 4)})",
                lambda: f"({rng.choice(['<', '<=', '>', '>='])} {terms('Int', 2, 4)})",
                lambda: f"({rng.choice(['<', '<=', '>', '>='])} {terms('Int', 2, 2)})",
                lambda: f"((_ divisible {rng.choice([1, 2, 3, 5])}) {terms('Int', 1, 1)})",
            ])()
        return rng.choice([
            lambda: f"(+ {terms('Int', 2, 4)})",
            lambda: f"(- {terms('Int', 2, 4)})",
            lambda: f"(- {terms('Int', 1, 1)})",
            lambda: f"(* {terms('Int', 2, 2)})",
            lambda: f"(* {self.literal()} {terms('Int', 1, 1)})",
            lambda: f"(div {terms('Int', 1, 1)} {self.divisor()})",
            lambda: f"(div {terms('Int', 1, 1)} {self.divisor()} {self.divisor()})",
            lambda: f"(mod {terms('Int', 1, 1)} {self.divisor()})",
            lambda: f"(abs {terms('Int', 1, 1)})",
        ])()

    def declare(self):
        rng = self.rng
        sort = rng.choice(["Bool", "Int"])
        name = self.new_name("c")
        if rng.random() < 0.5:
            self.lines.append(f"(declare-const {name} {sort})")
        else:
            self.lines.append(f"(declare-fun {name} () {sort})")
        if sort == "Int":
            low = rng.randint(-8, 8)
            high = low + rng.choice([0, 0, 1, 3, 6])
            low, high = (f"(- {-n})" if n < 0 else str(n) for n in (low, high))
            self.lines.append(f"(assert (<= {low} {name} {high}))")
        elif rng.random() < 0.3:
            self.lines.append(f"(assert {rng.choice([name, f'(not {name})'])})")
        self.names[sort].append(name)

    def define(self):
        rng = self.rng
        sort = rng.choice(["Bool", "Int"])
        if rng.random() < 0.4:
            name = self.new_name("d")
            self.lines.append(f"(define-fun {name} () {sort} {self.term(sort, 2, self.names)})")
            self.names[sort].append(name)
            return
        params = [(self.new_name("p"), rng.choice(["Bool", "Int"])) for _ in range(rng.randint(1, 3))]
        inner = {s: names + [p for p, t in params if t == s] * 3 for s, names in self.names.items()}
        name = self.new_name("f")
        body = self.term(sort, 3, inner)
        listed = " ".join(f"({p} {s})" for p, s in params)
        self.lines.append(f"(define-fun {name} ({listed}) {sort} {body})")
        self.functions.append((name, [s for _, s in params], sort))

    def script(self):
        rng = self.rng
        self.lines += ["; A comment with ( and | and \"", "(set-info :source |text ( with \" and ;|)",
                       "(set-option :incremental true)", "(set-logic ALL)"]
        for _ in range(rng.randint(2, 6)):
            self.declare()
        for _ in range(rng.randint(1, 3)):
            self.define()
        saved = []
        for _ in range(rng.randint(15, 30)):
            action = rng.random()
            if action < 0.12:
                self.lines.append("(push 1)")
                names = {s: list(n) for s, n in self.names.items()}
                saved.append((names, list(self.functions), self.fresh))
            elif action < 0.22 and saved:
                n = rng.randint(1, len(saved))
                self.lines.append(f"(pop {n})")
                for _ in range(n):
                    # Restoring `fresh` reuses the names of what is popped, which
                    # must then have their new meaning.
                    self.names, self.functions, self.fresh = saved.pop()
            elif action < 0.27:
                self.declare()
            elif action < 0.32:
                self.define()
            elif action < 0.37:
                name = self.new_name("n")
                self.lines.append(f"(assert (or true (! {self.term('Bool', 2, self.names)} :named {name})))")
                self.names["Bool"].append(name)
            elif action < 0.45:
                self.lines.append(f"(assert (or {self.term('Bool', 2, self.names)}"
                                  f" {self.term('Bool', 2, self.names)}))")
            else:
                # A test of one term, which leaves nothing behind.
                t = self.term("Bool", rng.randint(2, 4), self.names)
                if rng.random() < 0.3:
                    self.lines.append(f"(check-sat-assuming ({t} {self.leaf('Bool', self.names)}))")
                else:
                    self.lines += ["(push 1)", f"(assert {t})", "(check-sat)", "(pop 1)"]
        self.lines.append("(check-sat)")
        return "\n".join(self.lines) + "\n"


def answers(command, script):
    try:
        run = subprocess.run(command, input=script.encode(), capture_output=True, timeout=60)
    except subprocess.TimeoutExpired:
        return ["timeout"]
    lines = run.stdout.decode(errors="replace").split("\n")
    return [line for line in lines if line.strip()] or [f"no output: {run.stderr[:200]}"]


def compare(seed, options):
    script = Generator(seed).script()
    ours = answers([EREMOS, "--steps", str(options.steps)], script)
    theirs = answers([options.reference, *options.reference_option], script)
    counts = collections.Counter()
    problem = None
    known = ("sat", "unsat", "unknown")
    if any(a not in known for a in ours):
        problem = f"Eremos: {next(a for a in ours if a not in known)}"
    elif any(a not in known for a in theirs):
        # A script that the reference rejects or cannot finish tests nothing.
        counts["reference failed"] += 1
    elif len(ours) != len(theirs):
        problem = f"{len(ours)} answers and {len(theirs)} from the reference"
    else:
        for number, (a, b) in enumerate(zip(ours, theirs), 1):
            if "unknown" in (a, b):
                counts["unknown to Eremos" if a == "unknown" else "unknown to the reference"] += 1
            elif a == b:
                counts[f"both {a}"] += 1
            else:
                problem = problem or f"answer {number} is {a}, and {b} from the reference"
    if problem:
        counts["failed scripts"] += 1
        path = ROOT / "scratch" / f"compare-{seed}.smt2"
        path.parent.mkdir(exist_ok=True)
        path.write_text(script)
        problem = f"{path.relative_to(ROOT)}: {problem}"
    return counts, problem


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--reference", default="cvc5", help="the other solver (default: cvc5)")
    parser.add_argument("--reference-option", action="append", default=[],
                        help="an option for the other solver; may be repeated")
    parser.add_argument("--count", type=int, default=200, help="the number of scripts")
    parser.add_argument("--seed", type=int, default=1, help="the seed of the first script")
    parser.add_argument("--steps", type=int, default=2000, help="the step limit for Eremos")
    parser.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) // 2))
    options = parser.parse_args()

    totals = collections.Counter()
    with concurrent.futures.ThreadPoolExecutor(options.jobs) as pool:
        seeds = range(options.seed, options.seed + options.count)
        for counts, problem in pool.map(lambda seed: compare(seed, options), seeds):
            totals += counts
            if problem:
                print(problem)
    for name, count in sorted(totals.items()):
        print(f"{count:7} {name}")
    if not totals["both sat"] or not totals["both unsat"]:
        print("error: nothing was compared", file=sys.stderr)
        return 1
    return 1 if totals["failed scripts"] else 0


if __name__ == "__main__":
    sys.exit(main())
