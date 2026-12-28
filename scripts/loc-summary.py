#!/usr/bin/env python3
"""Count nonblank, noncomment Lean lines by role in Eremos, without building it."""

import argparse
from collections import Counter, defaultdict
import json
import os
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LOGOS = ROOT / "verification/.lake/packages/LogosVerification"
STANDALONE = "Standalone proofs in solver files"

# Whole-file roles, with one exception for standalone proofs in solver files.
# Keep the first group in sync with "What is trusted" in the README.
GROUPS = {
    "Trusted code and specification": {
        "Reader and command loop": "Eremos/Sexp Eremos/Reader Eremos/Script",
        "Translation to Logos": "verification/EremosProofs/Meaning",
    },
    "Solver": {
        "CLI, model printing and statistics": "Main Eremos/Printer Eremos/Statistics",
        "Proof output": (
            "Eremos/Proof Eremos/ProofPrinter Eremos/Circuit/Explain Eremos/Cover/Explain "
            "Eremos/Cover/ExplainText Eremos/Cover/Lines"
        ),
        "Core, evaluation and scheduling": (
            "Eremos Eremos/Engine Eremos/Solve Eremos/Model Eremos/Problem Eremos/Regex Eremos/Sort "
            "Eremos/Text Eremos/TextOp Eremos/TextSet Eremos/Traced Eremos/Word"
        ),
        "Rules and certificate checking": (
            "Eremos/Bits Eremos/Dom Eremos/Equality Eremos/Itv Eremos/Linear Eremos/LinearReal "
            "Eremos/Polynomial Eremos/Products Eremos/Quantifier Eremos/Rational Eremos/Roots "
            "Eremos/Rewrite Eremos/Rules Eremos/Span Eremos/WordRules "
            "Eremos/Cover/Axioms Eremos/Cover/Check Eremos/Cover/TextAxioms "
            "Eremos/Circuit/Clauses Eremos/Circuit/Steps Eremos/Circuit/Wires"
        ),
        "Cover search and model construction": (
            "Eremos/Cover/Arithmetic Eremos/Cover/Classes Eremos/Cover/Core "
            "Eremos/Cover/Definitions Eremos/Cover/Differences Eremos/Cover/Engine Eremos/Cover/Game "
            "Eremos/Cover/Graph Eremos/Cover/Heap "
            "Eremos/Cover/Match Eremos/Cover/Model Eremos/Cover/Near Eremos/Cover/Nonlinear "
            "Eremos/Cover/Play Eremos/Cover/Project Eremos/RootSteps "
            "Eremos/Cover/Sample Eremos/Cover/Search Eremos/Cover/Simplex Eremos/Cover/Strategy "
                "Eremos/Cover/Strings"
        ),
        "Circuit search": (
            "Eremos/Circuit/Classes Eremos/Circuit/Engine Eremos/Circuit/Log Eremos/Circuit/Plan "
            "Eremos/Circuit/Numbers Eremos/Circuit/Products Eremos/Circuit/Queue Eremos/Circuit/Ranges "
            "Eremos/Circuit/Refine Eremos/Circuit/Relax Eremos/Circuit/Rows "
            "Eremos/Circuit/Sat Eremos/Circuit/Simplify"
        ),
        "Repair search": "Eremos/Repair",
    },
    "Verification proofs": {
        "Proof project": "",
        STANDALONE: "",
    },
    "Support": {
        "Tests": "",
        "Audit and tools": "verification/EremosAudit",
    },
}
ROLES = {f"{name}.lean": (group, area) for group, areas in GROUPS.items()
         for area, names in areas.items() for name in names.split()}


def role(path):
    if path in ROLES:
        return ROLES[path]
    if path.startswith("verification/EremosProofs/") or path == "verification/EremosProofs.lean":
        return "Verification proofs", "Proof project"
    if path.startswith("test/"):
        return "Support", "Tests"
    if path.startswith("scripts/"):
        return "Support", "Audit and tools"
    raise ValueError(f"unclassified Lean file {path} (update scripts/loc-summary.py)")


# Consume literals before looking for comments or declarations inside them.
TOKEN = re.compile(r'--[^\n]*|/-|(?<!\w)r(?P<hash>#*)".*?"(?P=hash)|'
                   r"'(?:\\.|[^'\\\n])'|" r'"(?:\\.|[^"\\])*"', re.S)
BLOCK = re.compile(r"/-|-/")


def source(path):
    """Remove nested comments. Keep one marker on each nonempty line of a literal."""
    text = path.read_text(encoding="utf-8")
    parts = []
    pos = 0
    while match := TOKEN.search(text, pos):
        parts.append(text[pos:match.start()])
        token = match[0]
        pos = match.end()
        if token == "/-":
            depth = 1
            while depth:
                marker = BLOCK.search(text, pos)
                if not marker:
                    raise ValueError(f"unterminated block comment in {path}")
                depth += 1 if marker[0] == "/-" else -1
                pos = marker.end()
            parts.append(" " + "\n" * text.count("\n", match.start(), pos))
        elif not token.startswith("--"):
            parts.append(re.sub(r"\S+", '"', token))
    return "".join(parts) + text[pos:]


COMMAND = re.compile(
    r"^(\s*)(?:@\[.*?\]\s*)*(?:(?:private|public|protected|noncomputable|unsafe|nonrec)\s+)*"
    r"(theorem|lemma|partial\s+def|def|abbrev|structure|class|instance|inductive|opaque|"
    r"variable|namespace|section|end|mutual|open|attribute|set_option|#\w+)\b"
)


def measure(text, split=False):
    """Split out theorems up to the next command at the same or lesser indentation."""
    body, proofs = Counter(loc=0, theorems=0, partial=0, guards=0), Counter()
    proof_indent = None
    for line in text.splitlines():
        if not line.strip():
            continue
        command = COMMAND.match(line)
        kind = command[2] if command else ""
        theorem = kind in ("theorem", "lemma")
        if split and command:
            indent = len(command[1])
            if proof_indent is None or indent <= proof_indent:
                proof_indent = indent if theorem else None
        counts = body if proof_indent is None else proofs
        counts["loc"] += 1
        counts["theorems"] += int(theorem)
        counts["partial"] += int(kind.startswith("partial"))
        counts["guards"] += int(kind == "#guard")
    return body, proofs


def inventory():
    rows = defaultdict(dict)
    for base, dirs, names in os.walk(ROOT):
        dirs[:] = sorted(set(dirs) - {".git", ".lake", ".ethos", "scratch"})
        for name in sorted(names):
            if not name.endswith(".lean"):
                continue
            path = Path(base) / name
            rel = path.relative_to(ROOT).as_posix()
            group, area = role(rel)
            body, proofs = measure(source(path), split=group == "Solver")
            rows[area][rel] = body
            if proofs:
                rows[STANDALONE][rel] = proofs
    return rows


def logos_files(root):
    """Count only the Logos modules reachable from the specification."""
    files = {}
    todo = ["Cpc.SmtModel"]
    while todo:
        module = todo.pop()
        rel = module.replace(".", "/") + ".lean"
        if rel in files:
            continue
        text = source(root / rel)
        files[rel] = measure(text)[0]
        for line in re.findall(r"^[ \t]*(?:(?:public|meta)\s+)*import\s+(.+)$", text, re.M):
            todo.extend(m for m in line.split() if m.startswith(("Cpc.", "Logos.")))
    return files


def total(rows):
    counts = Counter(loc=0, theorems=0, partial=0, guards=0)
    for row in rows:
        counts.update(row)
    return counts


def report(rows, logos, files):
    areas = {a: total(rows[a].values()) for parts in GROUPS.values() for a in parts}
    groups = {g: total(areas[a] for a in parts) for g, parts in GROUPS.items()}
    data = {
        "groups": groups,
        "areas": areas,
        "production": total(counts for g, counts in groups.items() if g != "Support"),
        "repository": total(groups.values()),
        "logos": total(logos.values()) if logos is not None else None,
    }
    if files:
        data.update(files=rows, logos_files=logos)
    return data


def table(data):
    for group, areas in GROUPS.items():
        if group == "Support":
            yield "Production total", data["production"]
        yield group, data["groups"][group]
        for area in areas:
            yield "  " + area, data["areas"][area]
            if "files" in data:
                for path, counts in sorted(data["files"][area].items()):
                    yield "    " + path + (" (proofs)" if area == STANDALONE else ""), counts
    yield "Repository total", data["repository"]
    if data["logos"] is not None:
        yield "External Logos (Cpc.SmtModel closure)", data["logos"]
        for path, counts in sorted(data.get("logos_files", {}).items()):
            yield "    " + path, counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--files", action="store_true", help="show individual file contributions")
    parser.add_argument("--logos", type=Path, help="use this Logos checkout for the external count")
    parser.add_argument("--json", action="store_true", help="print machine-readable counts")
    args = parser.parse_args()
    try:
        rows = inventory()
        logos = logos_files(args.logos or LOGOS) if args.logos or LOGOS.is_dir() else None
    except (OSError, ValueError) as error:
        parser.error(str(error))
    summary = report(rows, logos, args.files)
    if args.json:
        print(json.dumps(summary, indent=2))
        return
    lines = list(table(summary))
    width = max(len(name) for name, _ in lines)
    print(f"{'Lean source':<{width}}     LOC  Thms  Partial  #guard")
    for name, counts in lines:
        print(f"{name:<{width}} {counts['loc']:7} {counts['theorems']:5} "
              f"{counts['partial']:8} {counts['guards']:7}")
    print("\nStandalone theorems and lemmas count as proofs. Inline proofs stay with definitions.")
    if logos is None:
        print("External Logos unavailable. Pass --logos DIR or fetch the verification dependencies.")


if __name__ == "__main__":
    main()
