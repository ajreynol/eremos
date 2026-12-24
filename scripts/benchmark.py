#!/usr/bin/env python3
"""Run solvers on a fixed sample of SMT-LIB files.

    scripts/benchmark.py DIR [--held-out] [--logic L]... [--count N] [--timeout S]
                         [--jobs N] [--solver FILE]...

DIR has one directory for each logic, as in a release of SMT-LIB. The sample depends
only on the names of the files. A quarter of the files are held out: they are run with
`--held-out`, to see whether a change that helps on the sample helps elsewhere. Look at
the totals for them, and never at a single file.

Exits with 1 if an answer contradicts the status recorded in a file.
"""

import argparse
import collections
import concurrent.futures
import hashlib
import os
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
EREMOS = ROOT / ".lake" / "build" / "bin" / "eremos"

# An access out of bounds in Eremos ends the run, instead of a message that nobody sees.
ENVIRONMENT = {**os.environ, "LEAN_ABORT_ON_PANIC": "1"}


def sample(directory, logic, count, held_out):
    """The first files in the order of their hashes, of one of the two parts."""
    files = []
    for path in (directory / logic).rglob("*.smt2"):
        digest = hashlib.sha256(str(path.relative_to(directory)).encode()).digest()
        if (digest[0] < 64) == held_out:
            files.append((digest, path))
    return [path for _, path in sorted(files)[:count]]


def status(path):
    match = re.search(rb"\(set-info\s+:status\s+(sat|unsat)\s*\)", path.read_bytes())
    return match.group(1).decode() if match else None


def answer(solver, path, timeout):
    try:
        run = subprocess.run([solver, str(path)], capture_output=True, timeout=timeout,
                             env=ENVIRONMENT)
    except subprocess.TimeoutExpired:
        return "timeout"
    words = run.stdout.decode(errors="replace").split()
    return words[-1] if words and words[-1] in ("sat", "unsat", "unknown") else "error"


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("directory", type=pathlib.Path)
    parser.add_argument("--held-out", action="store_true")
    parser.add_argument("--logic", action="append")
    parser.add_argument("--count", type=int, default=100)
    parser.add_argument("--timeout", type=float, default=2.5)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--solver", action="append")
    args = parser.parse_args()
    logics = args.logic or ["QF_LIA", "QF_NIA", "QF_IDL", "QF_BV"]
    solvers = args.solver or [str(EREMOS)]

    tasks = [(solver, logic, path) for logic in logics
             for path in sample(args.directory, logic, args.count, args.held_out)
             for solver in solvers]
    if not tasks:
        sys.exit("no files found")
    totals = collections.defaultdict(collections.Counter)
    wrong = []
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        results = pool.map(lambda task: answer(task[0], task[2], args.timeout), tasks)
        for (solver, logic, path), result in zip(tasks, results):
            totals[logic, solver][result] += 1
            if {result, status(path)} == {"sat", "unsat"}:
                wrong.append(f"{solver} answers {result}: {path}")
    kinds = ["sat", "unsat", "unknown", "timeout", "error"]
    print("".join(f"{word:>9}" for word in ["logic", "solved"] + kinds) + "  solver")
    for (logic, solver), total in totals.items():
        row = [logic, total["sat"] + total["unsat"]] + [total[kind] for kind in kinds]
        print("".join(f"{cell:>9}" for cell in row) + f"  {solver}")
    for line in wrong:
        print(line)
    sys.exit(1 if wrong else 0)


if __name__ == "__main__":
    main()
