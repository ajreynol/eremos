#!/usr/bin/env python3
"""Compare Eremos with another SMT solver on random scripts.

The theorems about Eremos start from the problem that its reader produces, so the
reader needs testing. This generates scripts that use every construct the reader
accepts, runs both solvers, and compares the answers one by one. Constants have
few values, and many have one, so that Eremos can decide most of them.

Before that, it compares the operators on bit-vectors for all values of width 3, integer division
for small numbers, and the operators on strings for short words, because random terms seldom reach
every case.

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

# An access out of bounds in Eremos ends the run, instead of a message that nobody sees.
ENVIRONMENT = {**os.environ, "LEAN_ABORT_ON_PANIC": "1"}


def word(width):
    return f"(_ BitVec {width})"


def width_of(sort):
    """The width of a sort of bit-vectors, or `None` for other sorts."""
    return int(sort.split()[-1].rstrip(")")) if sort.startswith("(_ BitVec") else None


class Generator:
    """Writes one script."""

    def __init__(self, seed):
        self.rng = random.Random(seed)
        self.lines = []
        self.fresh = 0
        # The names that can be used, by sort. The scopes of push and pop nest.
        self.sorts = ["Bool", "Int"]
        if self.rng.random() < 0.6:
            widths = self.rng.sample([1, 2, 3, 4, 5, 6, 8], self.rng.randint(1, 3))
            self.sorts += [word(w) for w in widths]
            if self.rng.random() < 0.7:
                self.sorts.remove("Int")
        if self.rng.random() < 0.4:
            self.sorts.insert(1, "Real")
        if self.rng.random() < 0.3:
            self.sorts.insert(1, "String")
        # Declared sorts come first. Each has a constant that nothing shadows.
        self.declared = []
        if self.rng.random() < 0.3:
            self.declared = ["U", "|a sort|"][:self.rng.randint(1, 2)]
            self.sorts = self.declared + self.sorts
        # The sorts of finite sets, each with the sort of its elements. Some are in arrays, or have
        # arrays or sets as elements.
        self.sets = {}
        early = self.rng.random() < 0.5
        if self.rng.random() < 0.35 and early:
            self.add_sets()
        # The sorts of arrays, each with the sorts of its indices and elements.
        self.arrays = {}
        if self.rng.random() < 0.35:
            for _ in range(self.rng.randint(1, 2)):
                # cvc5 has no arrays with arrays as indices.
                index = self.rng.choice([s for s in self.sorts if s not in self.arrays])
                element = self.rng.choice(self.sorts)
                if f"(Array {index} {element})" not in self.arrays:
                    self.arrays[f"(Array {index} {element})"] = index, element
                    self.sorts.insert(0, f"(Array {index} {element})")
        if self.rng.random() < 0.35 and not early:
            self.add_sets()
        # For each datatype, its constructors, each with its selectors and their sorts. The
        # terms of the first constructor in `base` do not need others of the same datatype.
        self.datatypes, self.base = {}, {}
        self.functions = []
        self.declarations = []
        if self.rng.random() < 0.35:
            for _ in range(self.rng.randint(1, 2)):
                self.declare_datatypes()
        self.names = {s: [] for s in self.sorts}
        for sort, constructors in self.datatypes.items():
            for name, fields in constructors:
                if fields:
                    self.functions.append((name, [s for _, s in fields], sort))
                else:
                    self.names[sort].append(name)
                self.functions += [(selector, [sort], s) for selector, s in fields]
        self.quantifiers = self.rng.random() < 0.3
        # Some scripts are only about words, numbers and terms of declared sorts, functions of these, and
        # arrays of words.
        self.wired = self.rng.random() < 0.2
        if self.wired:
            self.only_wires()

    def add_sets(self):
        for _ in range(self.rng.randint(1, 2)):
            element = self.rng.choice(self.sorts)
            if f"(Set {element})" not in self.sets:
                self.sets[f"(Set {element})"] = element
                self.sorts.insert(0, f"(Set {element})")

    def only_wires(self):
        rng = self.rng
        widths = rng.sample([1, 2, 3, 4, 5, 6, 8], rng.randint(1, 2))
        flat = ["Bool", *map(word, widths)]
        self.declared = ["U", "|a sort|"][:rng.choice([0, 0, 1, 1, 2])]
        self.datatypes, self.base = {}, {}
        self.functions, self.declarations, self.quantifiers = [], [], False
        self.arrays, self.sets = {}, {}
        for _ in range(rng.randint(1, 2)):
            index = rng.choice(flat if rng.random() < 0.2 else flat[1:])
            element = rng.choice(flat if rng.random() < 0.3 else flat[1:])
            self.arrays[f"(Array {index} {element})"] = index, element
        numbers = rng.choice([[], ["Int"], ["Real"], ["Int", "Real"]])
        if numbers and rng.random() < 0.5:
            # Without words, more of the terms are about numbers.
            self.arrays, flat = {}, ["Bool"]
        self.sorts = [*self.arrays, *self.declared, *flat, *numbers]
        self.names = {s: [] for s in self.sorts}

    def declare_datatypes(self):
        """Declare datatypes that can contain each other and the sorts before them."""
        rng = self.rng
        names = [self.new_name("D") for _ in range(rng.choice([1, 1, 2, 3]))]
        outside = list(self.sorts)
        for i, sort in enumerate(names):
            if rng.random() < 0.25:
                fields = [[] for _ in range(rng.randint(1, 4))]
            else:
                # Each datatype needs a constructor that refers only to later ones.
                fields = [[rng.choice(outside + names[i + 1:]) for _ in range(rng.randint(0, 2))]]
                for _ in range(rng.randint(0, 2)):
                    fields.append([rng.choice(outside + names * 2) for _ in range(rng.randint(0, 3))])
            constructors = [(self.new_name("k"), [(self.new_name("s"), s) for s in f]) for f in fields]
            self.base[sort] = constructors[0]
            rng.shuffle(constructors)
            self.datatypes[sort] = constructors
        self.sorts = names + self.sorts
        rng.shuffle(names)

        def body(sort):
            return "(" + " ".join(f"({' '.join([c] + [f'({f} {s})' for f, s in fields])})"
                                  for c, fields in self.datatypes[sort]) + ")"

        if len(names) == 1 and rng.random() < 0.5:
            self.declarations.append(f"(declare-datatype {names[0]} {body(names[0])})")
        else:
            self.declarations.append(f"(declare-datatypes ({' '.join(f'({n} 0)' for n in names)})"
                                     f" ({' '.join(body(n) for n in names)}))")

    def value(self, sort, depth=2):
        """A term without variables, built by constructors and literals only."""
        if sort not in self.datatypes:
            return self.leaf(sort, {})
        name, fields = self.rng.choice(self.datatypes[sort]) if depth > 0 else self.base[sort]
        if not fields and self.rng.random() < 0.2:
            return f"(as {self.use(name)} {sort})"
        return self.build(name, [self.value(s, depth - 1) for _, s in fields])

    def build(self, name, args):
        return f"({self.use(name)} {' '.join(args)})" if args else self.use(name)

    def structural(self):
        """A formula about datatypes that is often valid, or the opposite of a valid one."""
        rng = self.rng
        sort = rng.choice(list(self.datatypes))
        constructors = self.datatypes[sort]
        name, fields = rng.choice(constructors)
        args = [self.value(s, 1) for _, s in fields]
        term = self.build(name, args)
        x = rng.choice(self.names[sort] + [f"some{list(self.datatypes).index(sort)}"])

        def test(name, t):
            if "|" not in name and rng.random() < 0.2:
                return f"(is-{name} {t})"
            return f"((_ is {self.use(name)}) {t})"

        def selected():
            if not fields:
                return tested()
            k = rng.randrange(len(fields))
            other = rng.choice([args[k], args[k], self.value(fields[k][1], 1)])
            return f"(= ({self.use(fields[k][0])} {term}) {other})"

        def misapplied():
            # Nothing is known of a selector of the wrong constructor, but it is a function.
            selectors = [(f, s) for _, fields in constructors for f, s in fields]
            if not selectors:
                return tested()
            f, _ = rng.choice(selectors)
            return f"(=> (= {x} {term}) (= ({f} {x}) ({f} {term})))"

        def tested():
            return test(rng.choice(constructors)[0], rng.choice([term, self.value(sort)]))

        def equal():
            changed = [self.value(s, 1) if rng.random() < 0.3 else a for a, (_, s) in zip(args, fields)]
            return f"(= {term} {self.build(name, changed)})"

        def rebuilt():
            parts = [f"({f} {x})" for f, _ in fields]
            tester = rng.choice([name, name, rng.choice(constructors)[0]])
            return f"(=> {test(tester, x)} (= {x} {self.build(name, parts)}))"

        def covered():
            some = [c for c, _ in constructors if rng.random() < 0.9]
            return f"(or false {' '.join(test(c, x) for c in some)})"

        def exclusive():
            return f"(not (and {test(name, x)} {test(rng.choice(constructors)[0], x)}))"

        return rng.choice([selected, selected, misapplied, tested, equal, rebuilt, covered, exclusive])()

    def nested(self):
        """A question about values that contain each other, where some would contain themselves."""
        rng = self.rng
        recursive = [s for s in self.datatypes
                     if any(t in self.datatypes for _, fields in self.datatypes[s] for _, t in fields)]
        if not recursive:
            return []
        names = {}
        for i in range(rng.randint(2, 5)):
            names.setdefault(rng.choice(recursive), []).append(f"part{i}")
        lines = ["(push 1)"] + [f"(declare-const {x} {s})" for s in names for x in names[s]]
        for sort in names:
            for x in names[sort]:
                if rng.random() < 0.15:
                    continue
                name, fields = rng.choice([(c, f) for c, f in self.datatypes[sort]
                                           if f or rng.random() < 0.3] or self.datatypes[sort])
                args = [rng.choice(names[t]) if t in names and rng.random() < 0.8 else self.value(t, 1)
                        for _, t in fields]
                parts = [f"(= {x} {self.build(name, args)})"]
                if rng.random() < 0.5:
                    parts = [f"((_ is {self.use(name)}) {x})"]
                    parts += [f"(= ({f} {x}) {a})" for (f, _), a in zip(fields, args) if rng.random() < 0.8]
                    if rng.random() < 0.1:
                        parts.pop(0)
                fact = f"(and true {' '.join(parts)})"
                if rng.random() < 0.2:
                    fact = f"(or {fact} (= {x} {rng.choice(names[sort] + [self.value(sort, 1)])}))"
                lines.append(f"(assert {fact})")
        for sort in names:
            if len(names[sort]) > 1 and rng.random() < 0.3:
                a, b = rng.sample(names[sort], 2)
                lines.append(f"(assert ({rng.choice(['=', 'distinct'])} {a} {b}))")
        return lines + ["(check-sat)", "(pop 1)"]

    def equations(self):
        """A question about equations between a few constants, some of them arguments themselves."""
        rng = self.rng
        numbers = [s for s in ("Int", "Real") if s in self.sorts] if self.wired else ["Int"]
        sort = rng.choice(self.declared + (numbers or ["Bool"]) + ["Bool"])
        names = [f"point{i}" for i in range(rng.randint(3, 6))]
        lines = ["(push 1)"] + [f"(declare-const {x} {sort})" for x in names]
        lines += [f"(declare-fun move ({sort}) {sort})", f"(declare-fun mark (Bool) {sort})"]

        def point():
            x = rng.choice(names)
            return rng.choice([x, x, x, f"(move {x})", f"(mark (= {rng.choice(names)} {x}))"])

        def equation():
            a, b = point(), point()
            return rng.choice([f"(= {a} {b})", f"(= {a} {b})", f"(= {b} {a})", f"(not (= {a} {b}))",
                               f"(= (= {a} {b}) (= {point()} {point()}))"])

        for _ in range(rng.randint(2, 3 * len(names))):
            lines.append(f"(assert (or {' '.join(equation() for _ in range(rng.randint(1, 3)))} false))")
        return lines + ["(check-sat)", "(pop 1)"]

    def table(self):
        """A question about an operation on a few constants, which are nearly all the values it has."""
        rng = self.rng
        sort = rng.choice(self.declared)
        points = [f"point{i}" for i in range(rng.randint(2, 4))]
        lines = ["(push 1)"] + [f"(declare-const {x} {sort})" for x in points]
        lines += [f"(declare-fun product ({sort} {sort}) {sort})",
                  f"(declare-fun inverse ({sort}) {sort})", f"(declare-fun good ({sort}) Bool)"]
        if rng.random() < 0.8:
            lines.append(f"(assert (distinct {' '.join(points)}))")

        def term(depth):
            if depth == 0:
                return rng.choice(points)
            kind = rng.random()
            if kind < 0.6:
                return f"(product {term(depth - 1)} {term(depth - 1)})"
            if kind < 0.9:
                return f"(inverse {term(depth - 1)})"
            return f"(ite (good {rng.choice(points)}) {term(depth - 1)} {term(depth - 1)})"

        def equation(a, b):
            return rng.choice([f"(= {a} {b})", f"(= {b} {a})"])

        for t in [f"(product {x} {y})" for x in points for y in points] + [f"(inverse {x})" for x in points]:
            if rng.random() < 0.95:
                some = points if rng.random() < 0.9 else rng.sample(points, len(points) - 1)
                parts = [equation(t, x) for x in some]
                lines.append(f"(assert (or {' '.join(parts)}))" if len(parts) > 1 else f"(assert {parts[0]})")
        for form in ["(product {x} {y})", "(product {y} {x})"]:
            if rng.random() < 0.6:
                for x in points:
                    row = [form.format(x=x, y=y) for y in points]
                    lines.append(f"(assert (distinct {' '.join(row)}))")
        for _ in range(rng.randint(1, 6)):
            x, y, z = (rng.choice(points) for _ in range(3))
            text = rng.choice([
                equation(term(2), term(rng.randint(0, 2))), equation(term(1), term(rng.randint(0, 1))),
                f"(good {term(rng.randint(0, 2))})", equation(f"(product {x} (inverse {x}))", y),
                equation(f"(product {x} (product {y} {z}))", f"(product (product {x} {y}) {z})"),
                equation(f"(product {x} {x})", x), f"(= (good {term(1)}) (good {term(1)}))"])
            lines.append(f"(assert {text if rng.random() < 0.7 else f'(not {text})'})")
        return lines + ["(check-sat)", "(pop 1)"]

    def branches(self):
        """A row of disjunctions that make two terms equal, over different terms in between."""
        rng = self.rng
        sort = rng.choice(self.declared)
        ends = [f"end{i}" for i in range(rng.randint(2, 5))]
        names, lines = list(ends), []
        for a, b in zip(ends, ends[1:]):
            branches = []
            for _ in range(rng.randint(2, 3)):
                between = [f"between{len(names) + i}" for i in range(rng.randint(0, 2))]
                names += between
                way = [a, *between, b]
                steps = [rng.choice([f"(= {x} {y})", f"(= {y} {x})"]) for x, y in zip(way, way[1:])]
                if len(steps) > 1 and rng.random() < 0.05:
                    steps.pop()
                rng.shuffle(steps)
                branches.append(f"(and {' '.join(steps)})" if len(steps) > 1 else steps[0])
            if rng.random() < 0.2:
                branches.append("guard")
            lines.append(f"(assert (or {' '.join(branches)}))")
        lines.append(f"(assert {rng.choice(['(not guard)', '(not guard)', 'guard', '(or guard true)'])})")
        a, b = (ends[0], ends[-1]) if rng.random() < 0.7 else rng.sample(names, 2)
        lines.append(f"(assert (not (= {a} {b})))")
        return ["(push 1)", "(declare-const guard Bool)", *(f"(declare-const {x} {sort})" for x in names),
                *lines, "(check-sat)", "(pop 1)"]

    def elements(self):
        """A formula about arrays that is often valid, or the opposite of a valid one."""
        rng = self.rng
        sort = rng.choice(list(self.arrays))
        index, element = self.arrays[sort]
        a, b = (self.term(sort, rng.choice([0, 0, 1]), self.names) for _ in range(2))
        i, j = (self.term(index, rng.choice([0, 0, 1]), self.names) for _ in range(2))
        e, f = (self.term(element, rng.choice([0, 0, 1]), self.names) for _ in range(2))
        return rng.choice([
            f"(= (select (store {a} {i} {e}) {j}) (ite (= {i} {j}) {e} (select {a} {j})))",
            f"(=> (distinct {i} {j}) (= (store (store {a} {i} {e}) {j} {f}) (store (store {a} {j} {f}) {i} {e})))",
            f"(= (store (store {a} {i} {e}) {j} {f}) (store (store {a} {j} {f}) {i} {e}))",
            f"(= (store (store {a} {i} {e}) {i} {f}) (store {a} {i} {f}))",
            f"(= (store {a} {i} (select {a} {rng.choice([i, i, j])})) {a})",
            f"(=> (= (store {a} {i} {e}) (store {b} {i} {f})) (= (select {a} {j}) (select {b} {j})))",
            f"(=> (and (= (store {a} {i} {e}) (store {b} {i} {f})) (distinct {i} {j}))"
            f" (= (select {a} {j}) (select {b} {j})))",
            f"(=> (= {a} (store {b} {i} {e})) (= (select {a} {rng.choice([i, i, j])}) {e}))",
            *([] if self.wired else [
                f"(=> (distinct {a} {b}) (exists ((k {index})) (distinct (select {a} k) (select {b} k))))",
                f"(=> (forall ((k {index})) (= (select {a} k) (select {b} k))) (= {a} {b}))",
            ]),
        ])

    def calls(self):
        """Equations between a few reads, writes and applications of functions, and their opposites."""
        rng = self.rng
        lines = ["(push 1)"]
        names = {s: list(n) for s, n in self.names.items()}
        for s in self.sorts:
            some = [self.new_name("v") for _ in range(rng.randint(2, 4))]
            lines += [f"(declare-const {x} {s})" for x in some]
            names[s] = some

        def side(sort, depth):
            """A term that mostly consists of calls."""
            calls = [("select", [a, i]) for a, (i, e) in self.arrays.items() if e == sort]
            calls += [(self.use(f), params) for f, params, result in self.functions if result == sort]
            if sort in self.arrays:
                calls = [("store", [sort, *self.arrays[sort]])] * 3 + calls
            if sort in ("Int", "Real") and depth > 0 and rng.random() < 0.3:
                return f"(+ {side(sort, depth - 1)} {side(sort, depth - 1)})"
            if depth == 0 or not calls or rng.random() < 0.2:
                return rng.choice(names[sort])
            if rng.random() < 0.15:
                return f"(ite {side('Bool', depth - 1)} {side(sort, depth - 1)} {side(sort, depth - 1)})"
            name, params = rng.choice(calls)
            return f"({name} {' '.join(side(s, depth - 1) for s in params)})"

        def atom():
            sort = rng.choice(self.sorts)
            relation = rng.choice(["=", "=", "<=", "<"]) if sort in ("Int", "Real") else "="
            text = f"({relation} {side(sort, 2)} {side(sort, rng.randint(0, 2))})"
            if sort in self.declared and rng.random() < 0.2:
                text = f"(distinct {' '.join(side(sort, 1) for _ in range(rng.randint(3, 4)))})"
            return f"(not {text})" if rng.random() < 0.4 else text

        for _ in range(rng.randint(2, 9)):
            lines.append(f"(assert {atom() if rng.random() < 0.8 else f'(or {atom()} {atom()})'})")
        return lines + ["(check-sat)", "(pop 1)"]

    def written(self):
        """A formula with a quantifier about an array, or about an element that is written into one."""
        rng = self.rng
        sort = rng.choice(list(self.arrays))
        index, element = self.arrays[sort]
        a, b = (self.leaf(sort, self.names) for _ in range(2))
        i, j = (self.leaf(index, self.names) for _ in range(2))
        e = self.leaf(element, self.names)
        write = f"(store {b} {i} v)"
        kind = rng.choice(["forall", "forall", "exists"])
        return rng.choice([
            f"(forall ((v {element})) (distinct {a} {write}))",
            f"(forall ((v {element})) (distinct {a} (store {write} {j} {e})))",
            f"(forall ((v {element})) (=> (= {a} {write}) (= v {e})))",
            f"({kind} ((v {element})) (= {e} (select {write} {j})))",
            f"({kind} ((w {sort})) (= (select w {i}) {e}))",
            f"(forall ((w {sort})) (=> (= (select w {i}) {e}) (distinct w {a})))",
            f"(exists ((w {sort})) (and (= (select w {i}) (select {a} {i})) (distinct w {a})))",
            f"(exists ((w {sort})) (forall ((x {index})) (= (select w x) {e})))",
            f"({kind} ((w {sort})) (exists ((x {index})) (distinct (select w x) (select {a} x))))",
            f"({kind} ((w {sort}) (x {index})) (= (select (store w x {e}) {i}) (select {a} x)))",
        ])

    def renamed(self):
        """A question about a function whose body uses a name that has another meaning afterwards."""
        rng = self.rng
        sort = rng.choice(list(self.datatypes))
        names = [name for name, _ in self.datatypes[sort] if "|" not in name]
        if not names:
            return []
        name = rng.choice(names)
        x = rng.choice([self.value(sort), rng.choice(self.names[sort] or [self.value(sort)])])
        # The tester in `early` is that of the constructor, and `is-` with its name is not any more.
        inner = "(early x)" if rng.random() < 0.5 else f"(is-{name} x)"
        formula = rng.choice([
            f"(= (later {x}) ((_ is {name}) {x}))", f"(= (later {x}) (is-{name} {x}))",
            f"(and (later {x}) (not (is-{name} {x})))", f"(=> (is-{name} {x}) (later {x}))"])
        if rng.random() < 0.5:
            formula = f"(not {formula})"
        return ["(push 1)", f"(define-fun early ((x {sort})) Bool (is-{name} x))",
                f"(define-fun later ((x {sort})) Bool {inner})", f"(declare-fun is-{name} ({sort}) Bool)",
                f"(assert {formula})", "(check-sat)", "(pop 1)"]

    def mixture(self):
        """An assertion that several terms are distinct, of which some are integers."""
        rng = self.rng
        terms = [self.term("Real", 1, self.names)] + [
            str(rng.randint(0, 3)) if rng.random() < 0.6 else self.leaf("Real", self.names)
            for _ in range(rng.randint(2, 3))]
        rng.shuffle(terms)
        return ["(push 1)", f"(assert (distinct {' '.join(terms)}))", "(check-sat)", "(pop 1)"]

    def products(self, sort):
        """Assertions about products of a few numbers, with small coefficients."""
        rng = self.rng
        isReal = sort == "Real"
        names = [self.leaf(sort, self.names) for _ in range(rng.randint(1, 4))]
        coefficients = ["2", "3", "(- 1)", *(["0.5"] if isReal else [])]
        ends = ["0.0", "0.0", "1.0"] if isReal else ["0", "0", "1", "(- 1)", "2"]
        # Some factors are sums, which can have terms in common.
        hasSums = rng.random() < 0.3

        def factor():
            if not hasSums or rng.random() < 0.4:
                return rng.choice(names)
            return f"({rng.choice('+-')} {rng.choice(names)} {rng.choice([*names, ends[2]])})"

        def product():
            factors = [factor() for _ in range(rng.choice([1, 1, 2, 2, 2, 3]))]
            if hasSums and rng.random() < 0.3:
                factors[1:] = [factors[0]] * max(len(factors) - 1, 1)
            text = f"(* {' '.join(factors)})" if len(factors) > 1 else factors[0]
            if isReal and rng.random() < 0.15:
                text = f"(/ {text} {rng.choice(names)})"
            return f"(* {rng.choice(coefficients)} {text})" if rng.random() < 0.4 else text

        lines = ["(push 1)"]
        # Often only one point at the end of the domains is a solution.
        edge = rng.random() < 0.5
        if edge:
            bounds = {name: (rng.choice([">=", "<=", ">", "<"]), rng.choice(ends)) for name in names}
            lines += [f"(assert ({relation} {name} {bound}))" for name, (relation, bound) in bounds.items()]
            total = f"(* {' '.join(rng.choice(names) for _ in range(2))})"
            lines.append(f"(assert ({rng.choice(['<=', '>=', '='])} {total} {rng.choice(ends)}))")
        # What two of them say together can need a product that is not there.
        for _ in range(rng.choice([0, 0, 1, 2]) if len(names) > 1 else 0):
            lines.append(f"(assert ({rng.choice(['<', '<='])} {' '.join(rng.sample(names, 2))}))")
        for _ in range(rng.randint(0, 2) if edge else rng.randint(1, 4)):
            terms = [product() for _ in range(rng.randint(1, 3))]
            total = f"(+ {' '.join(terms)})" if len(terms) > 1 else terms[0]
            literal = self.real_literal() if isReal else self.literal()
            other = literal if rng.random() < 0.7 else product()
            relation = rng.choice(["<", "<=", ">", ">=", "=", "distinct"])
            lines.append(f"(assert ({relation} {total} {other}))")
        return lines + ["(check-sat)", "(pop 1)"]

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

    def word_literal(self, width):
        n = self.rng.choice([0, 1, 2, 3, 2 ** width - 1, 2 ** (width - 1), self.rng.randrange(2 ** width)])
        n %= 2 ** width
        if width % 4 == 0 and self.rng.random() < 0.3:
            digits = f"{n:0{width // 4}x}"
            return f"#x{digits.upper() if self.rng.random() < 0.5 else digits}"
        return self.rng.choice([f"#b{n:0{width}b}", f"(_ bv{n} {width})"])

    def divisor(self):
        n = self.rng.choice([1, 2, 3, 5, 7])
        return f"(- {n})" if self.rng.random() < 0.4 else str(n)

    def members(self):
        """A formula about sets that is often valid, or the opposite of a valid one."""
        rng = self.rng
        sort = rng.choice(list(self.sets))
        element = self.sets[sort]
        a, b, c = (self.term(sort, rng.choice([0, 0, 1]), self.names) for _ in range(3))
        x, y = (self.term(element, rng.choice([0, 0, 1]), self.names) for _ in range(2))
        union, inter, minus = (f"(set.{op} {a} {b})" for op in ("union", "inter", "minus"))
        one, two, empty = f"(set.singleton {x})", f"(set.singleton {y})", f"(as set.empty {sort})"
        return rng.choice([
            f"(= (set.member {x} {union}) (or (set.member {x} {a}) (set.member {x} {b})))",
            f"(= (set.member {x} {minus}) (xor (set.member {x} {a}) (set.member {x} {inter})))",
            f"(= (set.union {minus} {inter}) {a})",
            f"(= (set.minus {a} {minus}) {rng.choice([inter, inter, b])})",
            f"(= (set.inter {union} {c}) (set.union (set.inter {a} {c}) (set.inter {b} {c})))",
            f"(= (set.minus {union} {c}) (set.union (set.minus {a} {c}) (set.minus {b} {c})))",
            f"(= (set.inter {union} {c}) (set.union {a} (set.inter {b} {c})))",
            f"(= (set.subset {a} {b}) (= {rng.choice([f'{union} {b}', f'{inter} {a}', f'{minus} {empty}'])}))",
            f"(=> (and (set.subset {a} {b}) (set.subset {b} {rng.choice([a, a, c])})) (= {a} {b}))",
            f"(=> (and (set.subset {a} {b}) (set.member {x} {a})) (set.member {rng.choice([x, x, y])} {b}))",
            f"(= (= {one} {two}) (= {x} {y}))",
            f"(= (set.member {x} (set.insert {y} {a})) (or (= {x} {y}) (set.member {x} {a})))",
            f"(= (set.insert {x} {y} {a}) (set.insert {y} {rng.choice([x, x, y])} {a}))",
            f"(=> (set.member {x} {a}) (= (set.union (set.minus {a} {one}) {rng.choice([one, one, two])}) {a}))",
            f"(=> (set.is_singleton {a}) (=> (and (set.member {x} {a}) (set.member {y} {a})) (= {x} {y})))",
            f"(=> (and (set.is_singleton {a}) (set.member {x} {a})) (= {a} {rng.choice([one, one, two])}))",
            f"(= (set.is_singleton (set.union {one} {two})) (= {x} {y}))",
            f"(=> (set.is_singleton {a}) (or (set.is_empty {minus}) (set.is_empty {inter})))",
            f"(= (set.is_empty {union}) (and (set.is_empty {a}) (= {b} {empty})))",
            f"(or (set.is_empty {a}) (set.is_singleton {a}) (= {a} {b}) (set.member {x} {a}))",
            f"(=> (distinct {a} {b}) (exists ((k {element})) (xor (set.member k {a}) (set.member k {b}))))",
            f"(=> (forall ((k {element})) (= (set.member k {a}) (set.member k {b}))) (= {a} {b}))",
        ])

    def leaf(self, sort, scope):
        names = scope.get(sort, [])
        if names and self.rng.random() < 0.8:
            return self.use(self.rng.choice(names))
        if sort == "Bool":
            return self.rng.choice(["true", "false"])
        if sort in self.declared:
            return f"element{self.declared.index(sort)}"
        if sort in self.datatypes:
            return f"some{list(self.datatypes).index(sort)}"
        if sort in self.arrays:
            return f"array{list(self.arrays).index(sort)}"
        if sort in self.sets:
            some = f"set{list(self.sets).index(sort)}"
            return some if self.rng.random() < 0.7 else f"(as set.empty {sort})"
        if sort == "Real":
            return self.real_literal()
        if sort == "String":
            return self.text_literal()
        return self.word_literal(width_of(sort)) if width_of(sort) else self.literal()

    def real_literal(self):
        n, d = self.rng.randint(0, 6), self.rng.choice([1, 1, 2, 3, 4])
        text = self.rng.choice([f"{n / 4}", f"{n}.0", f"(/ {n} {d})", f"(/ {n}.0 {d}.0)"])
        return f"(- {text})" if self.rng.random() < 0.3 else text

    def text_literal(self):
        """A literal, most often with few different characters."""
        if self.rng.random() < 0.15:
            return self.rng.choice(['"\\u{61}"', '"\\u0062a"', '"\\u{1F600}"', '"\\x"', '"\\u{}"', '"\"\""',
                                    '"; |"', '"\\u{2FFFF}"', '"10"', '"007"', '"-1"'])
        return '"' + "".join(self.rng.choices("aab0", k=self.rng.choice([0, 1, 1, 2, 2, 3]))) + '"'

    def regex(self, depth):
        rng = self.rng
        if depth <= 0 or rng.random() < 0.2:
            return rng.choice([
                lambda: f"(str.to_re {self.text_literal()})",
                lambda: f"(str.to_re {self.text_literal()})",
                lambda: "re.allchar",
                lambda: rng.choice(["re.all", "re.none"]),
                lambda: f"(re.range {rng.choice(['\"a\"', '\"0\"', '\"b\"', '\"ab\"'])} \"b\")",
            ])()
        r, s = self.regex(depth - 1), self.regex(depth - 1)
        low = rng.randint(0, 3)
        return rng.choice([
            f"(re.++ {r} {s})", f"(re.++ {r} {s} {self.regex(0)})", f"(re.union {r} {s})",
            f"(re.inter {r} {s})", f"(re.diff {r} {s})", f"(re.* {r})", f"(re.* {r})", f"(re.+ {r})",
            f"(re.opt {r})", f"(re.comp {r})", f"((_ re.^ {low}) {r})",
            f"((_ re.loop {low} {rng.randint(0, 4)}) {r})",
        ])

    def text_term(self, terms):
        """An operator with a string as its result. `terms` writes the arguments."""
        rng = self.rng
        return rng.choice([
            lambda: f"(str.++ {terms('String', 2, 3)})",
            lambda: f"(str.++ {terms('String', 2, 2)})",
            lambda: f"(str.at {terms('String', 1, 1)} {terms('Int', 1, 1)})",
            lambda: f"(str.substr {terms('String', 1, 1)} {terms('Int', 2, 2)})",
            lambda: f"(str.replace {terms('String', 3, 3)})",
            lambda: f"(str.replace_all {terms('String', 3, 3)})",
            lambda: f"(str.from_int {terms('Int', 1, 1)})",
            lambda: f"(str.from_code {terms('Int', 1, 1)})",
        ])()

    def text_number(self, terms):
        return self.rng.choice([
            lambda: f"(str.len {terms('String', 1, 1)})",
            lambda: f"(str.len {terms('String', 1, 1)})",
            lambda: f"(str.indexof {terms('String', 2, 2)} {terms('Int', 1, 1)})",
            lambda: f"(str.to_int {terms('String', 1, 1)})",
            lambda: f"(str.to_code {terms('String', 1, 1)})",
        ])()

    def text_atom(self, terms):
        rng = self.rng
        return rng.choice([
            lambda: f"(= {terms('String', 2, 2)})",
            lambda: f"(= {terms('String', 2, 3)})",
            lambda: f"(distinct {terms('String', 2, 3)})",
            lambda: f"(str.contains {terms('String', 2, 2)})",
            lambda: f"(str.prefixof {terms('String', 2, 2)})",
            lambda: f"(str.suffixof {terms('String', 2, 2)})",
            lambda: f"(str.in_re {terms('String', 1, 1)} {self.regex(rng.randint(1, 3))})",
            lambda: f"(str.in_re {terms('String', 1, 1)} {self.regex(rng.randint(1, 3))})",
            lambda: f"({rng.choice(['str.<', 'str.<='])} {terms('String', 2, 2)})",
            lambda: f"(str.is_digit {terms('String', 1, 1)})",
        ])()

    def texts(self):
        """Assertions about a few short strings, which both solvers can decide."""
        rng = self.rng
        names = ["t0", "t1", "t2"][:rng.randint(1, 3)]

        def leaf(sort):
            if sort == "Int":
                return rng.choice(["n0", str(rng.randint(0, 3)), str(rng.randint(0, 3)), "(- 1)",
                                   f"(str.len {rng.choice(names)})"])
            return rng.choice(names) if rng.random() < 0.75 else self.text_literal()

        def terms(depth):
            def one(sort):
                if depth <= 0 or rng.random() < 0.4:
                    return leaf(sort)
                if sort == "String":
                    return self.text_term(terms(depth - 1))
                if rng.random() < 0.3:
                    return f"({rng.choice('+-')} {one('Int')} {one('Int')})"
                return self.text_number(terms(depth - 1))
            return lambda sort, least, most: " ".join(one(sort) for _ in range(rng.randint(least, most)))

        def atom():
            write = terms(rng.randint(0, 2))
            t = self.text_atom(write) if rng.random() < 0.7 else \
                f"({rng.choice(['=', 'distinct', '<', '<='])} {write('Int', 2, 2)})"
            return f"(not {t})" if rng.random() < 0.35 else t

        lines = ["(push 1)", "(declare-const n0 Int)"] + [f"(declare-const {x} String)" for x in names]
        lines += [f"(assert (<= (str.len {x}) {rng.randint(1, 5)}))" for x in names if rng.random() < 0.9]
        lines.append("(assert (<= (- 2) n0 12))")
        for _ in range(rng.randint(1, 5)):
            lines.append(f"(assert {atom() if rng.random() < 0.8 else f'(or {atom()} {atom()})'})")
        return lines + ["(check-sat)", "(pop 1)"]

    def sides(self):
        """Equations whose sides have mostly the same strings in another order, of any length."""
        rng = self.rng
        names = ["w0", "w1", "w2"][:rng.randint(1, 3)]

        def side(some):
            pieces = some + [f'"{"".join(rng.choices("ab", k=rng.randint(1, 3)))}"' for _ in range(rng.randint(0, 2))]
            rng.shuffle(pieces)
            return f"(str.++ {' '.join(pieces)} {rng.choice(['w0', '\"\"', '\"a\"'])})"

        lines = ["(push 1)"] + [f"(declare-const {x} String)" for x in names]
        for _ in range(rng.choice([1, 1, 2])):
            some = rng.choices(names, k=rng.randint(1, 4))
            other = some if rng.random() < 0.8 else rng.choices(names, k=rng.randint(1, 4))
            t = f"(= {side(list(some))} {side(list(other))})"
            lines.append(f"(assert {t if rng.random() < 0.9 else f'(not {t})'})")
        if rng.random() < 0.3:
            x = rng.choice(names)
            lines.append(rng.choice([f"(assert (> (str.len {x}) {rng.randint(0, 3)}))", f"(assert (<= (str.len {x}) 3))",
                                     f'(assert (str.contains {x} "{rng.choice(["a", "b", "ab"])}"))']))
        return lines + ["(check-sat)", "(pop 1)"]

    def characters(self):
        """Assertions about short parts of strings that match an expression and can have any length."""
        rng = self.rng
        names = ["s0", "s1"][:rng.randint(1, 2)]
        some = ['(re.range "0" "1")', '(re.range "2" "9")', '(str.to_re "a")', '(str.to_re "ab")', '(re.range "a" "c")']

        def expression():
            r = rng.choice(some) if rng.random() < 0.6 else f"(re.union {rng.choice(some)} {rng.choice(some)})"
            r = f"({rng.choice(['re.+', 're.*'])} {r})"
            return rng.choice([r, r, f"(re.++ {rng.choice(some)} {r})", f"(re.++ {r} {rng.choice(some)})", self.regex(2)])

        def part():
            x = rng.choice(names)
            place = rng.choice(["0", "1", "n0", f"(- (str.len {x}) 1)", f"(- (str.len {x}) 2)"])
            return rng.choice([f"(str.at {x} {place})", f"(str.at {x} {place})", f"(str.substr {x} {place} {rng.randint(1, 3)})"])

        def atom():
            number = rng.choice([f"(str.to_int {part()})", f"(str.to_int {part()})", f"(str.to_code {part()})",
                                 f"(+ (str.to_int {part()}) (str.to_int {part()}))"])
            least = rng.choice(["48", "49", "97", "99"]) if "to_code" in number else str(rng.choice([0, 1, 2, 9, 10, 12]))
            t = rng.choice([f'(= {part()} "{rng.choice(["0", "1", "7", "a", "b", "ab", "01", "10a"])}")', f"(= {part()} {part()})",
                            f"({rng.choice(['>=', '<=', '='])} {number} {least})", f"({rng.choice(['>=', '='])} {number} {least})",
                            f"(str.in_re {part()} {expression()})"])
            return f"(not {t})" if rng.random() < 0.3 else t

        lines = ["(push 1)", "(declare-const n0 Int)"] + [f"(declare-const {x} String)" for x in names]
        lines += [f"(assert (str.in_re {x} {expression()}))" for x in names]
        lines += [f"(assert (<= (str.len {x}) {rng.randint(1, 5)}))" for x in names if rng.random() < 0.4]
        lines += [f"(assert (> (str.len {x}) {rng.randint(0, 2)}))" for x in names if rng.random() < 0.6]
        for _ in range(rng.randint(1, 4)):
            lines.append(f"(assert {atom() if rng.random() < 0.8 else f'(or {atom()} {atom()})'})")
        return lines + ["(check-sat)", "(pop 1)"]

    def let(self, sort, depth, scope):
        bindings, inner = [], {s: list(names) for s, names in scope.items()}
        bound = set()
        for _ in range(self.rng.randint(1, 3)):
            s = self.rng.choice(self.sorts)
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

    def quantifier(self, depth, scope):
        """A quantifier, whose variables often hide other names or each other."""
        rng = self.rng
        old = [n for names in scope.values() for n in names]
        variables = []
        for _ in range(rng.randint(1, 3)):
            name = rng.choice(old) if old and rng.random() < 0.3 else self.new_name("x")
            if name.strip("|") not in [n.strip("|") for n, _ in variables]:
                variables.append((name, rng.choice(self.sorts)))
        hidden = {n.strip("|") for n, _ in variables}
        inner = {s: [n for n in names if n.strip("|") not in hidden] for s, names in scope.items()}
        for name, s in variables:
            inner[s] = inner[s] + [name] * 4
        body = self.term("Bool", depth - 1, inner)
        # Patterns are applications with a variable. They mean nothing.
        usable = [f for f in self.functions if f[0].strip("|") not in hidden and any(s in f[1] for _, s in variables)]
        if usable and rng.random() < 0.5:
            f, params, _ = rng.choice(usable)
            bound = {s: [n for n, t in variables if t == s] for s in params}
            args = " ".join(self.use(rng.choice(bound[s])) if bound[s] else self.leaf(s, inner) for s in params)
            body = f"(! {body} :pattern (({self.use(f)} {args})) :qid some.name)"
        listed = " ".join(f"({n} {s})" for n, s in variables)
        return f"({rng.choice(['forall', 'forall', 'exists'])} ({listed}) {body})"

    def closed(self):
        """A short formula about little else than its quantifiers, so that its truth depends
        on them. An inner variable often has the name of an outer one."""
        rng = self.rng
        sorts = [s for s in self.sorts if s != "Bool"][:2] or ["Bool"]
        variables, prefix = [], []
        for _ in range(rng.randint(1, 3)):
            block = []
            for _ in range(rng.randint(1, 2)):
                name = rng.choice(["x", "y", "z"])
                if name not in [n for n, _ in block]:
                    block.append((name, rng.choice(sorts)))
            prefix.append(f"({rng.choice(['forall', 'exists'])} ({' '.join(f'({n} {s})' for n, s in block)}) ")
            variables = [v for v in variables if v[0] not in [n for n, _ in block]] + block

        def atom():
            name, sort = rng.choice(variables)
            same = [n for n, s in variables if s == sort and n != name]
            other = rng.choice(same) if same and rng.random() < 0.8 else self.leaf(sort, {})
            if sort in ("Int", "Real") and rng.random() < 0.5:
                return f"({rng.choice(['<', '<='])} {name} {other})"
            return f"(= {name} {other})"

        body = rng.choice([atom, lambda: f"(not {atom()})", lambda: f"(or {atom()} {atom()})",
                           lambda: f"(=> {atom()} {atom()})", lambda: f"(and {atom()} {atom()})"])()
        return "".join(prefix) + body + ")" * len(prefix)

    def term(self, sort, depth, scope):
        rng = self.rng
        if depth <= 0 or rng.random() < 0.1:
            return self.leaf(sort, scope)

        def terms(s, least, most):
            return " ".join(self.term(s, depth - 1, scope) for _ in range(rng.randint(least, most)))

        if rng.random() < 0.15:
            return self.let(sort, depth, scope)
        if self.quantifiers and sort == "Bool" and rng.random() < 0.2:
            return self.quantifier(depth, scope)
        if rng.random() < 0.05:
            return f"(! {self.term(sort, depth - 1, scope)} :note (a |b c| \"d\") :flag)"
        functions = [f for f in self.functions if f[2] == sort]
        if functions and rng.random() < (0.7 if sort in self.datatypes else 0.2):
            name, params, _ = rng.choice(functions)
            args = " ".join(self.term(s, depth - 1, scope) for s in params)
            return f"({self.use(name)} {args})"
        if rng.random() < 0.12:
            return f"(ite {terms('Bool', 1, 1)} {terms(sort, 2, 2)})"
        if sort in self.arrays and rng.random() < 0.7:
            index, element = self.arrays[sort]
            return f"(store {terms(sort, 1, 1)} {terms(index, 1, 1)} {terms(element, 1, 1)})"
        if sort in self.sets and rng.random() < 0.8:
            element = self.sets[sort]
            return rng.choice([
                lambda: f"(set.singleton {terms(element, 1, 1)})",
                lambda: f"(set.insert {terms(element, 1, 2)} {terms(sort, 1, 1)})",
                lambda: f"(set.{rng.choice(['union', 'inter', 'minus'])} {terms(sort, 2, 2)})",
                lambda: f"(set.{rng.choice(['union', 'inter', 'minus'])} {terms(sort, 2, 3)})",
            ])()
        arrays = [a for a, (_, element) in self.arrays.items() if element == sort]
        if arrays and rng.random() < 0.3:
            a = rng.choice(arrays)
            return f"(select {terms(a, 1, 1)} {terms(self.arrays[a][0], 1, 1)})"
        if sort in self.declared or sort in self.datatypes or sort in self.arrays or sort in self.sets:
            return self.leaf(sort, scope)
        if sort == "Bool" and self.sets and rng.random() < 0.4:
            s = rng.choice(list(self.sets))
            return rng.choice([
                lambda: f"(set.member {terms(self.sets[s], 1, 1)} {terms(s, 1, 1)})",
                lambda: f"(set.member {terms(self.sets[s], 1, 1)} {terms(s, 1, 1)})",
                lambda: f"(set.subset {terms(s, 2, 2)})",
                lambda: f"({rng.choice(['=', '=', 'distinct'])} {terms(s, 2, 3)})",
                lambda: f"(set.is_empty {terms(s, 1, 1)})",
                lambda: f"(set.is_singleton {terms(s, 1, 1)})",
            ])()
        if width_of(sort):
            return self.word_term(width_of(sort), depth, scope)
        if sort == "Real":
            return self.real_term(depth, scope)
        if sort == "String":
            return self.text_term(terms)
        if sort == "Bool" and "String" in self.sorts and rng.random() < 0.4:
            return self.text_atom(terms)
        if sort == "Int" and "String" in self.sorts and rng.random() < 0.3:
            return self.text_number(terms)
        if sort == "Bool" and "Real" in self.sorts and rng.random() < 0.5:
            compare = rng.choice(["<", "<=", ">", ">="])
            return rng.choice([
                lambda: f"(= {terms('Real', 2, 2)})",
                lambda: f"(distinct {terms('Real', 2, 3)})",
                lambda: f"({compare} {terms('Real', 2, 3)})",
                lambda: f"({compare} {terms('Real', 2, 2)})",
                lambda: f"({compare} {terms('Real', 1, 1)} {terms('Int', 1, 1)})",
                lambda: f"(is_int {terms('Real', 1, 1)})",
            ])()
        if sort == "Int" and "Real" in self.sorts and rng.random() < 0.15:
            return f"(to_int {terms('Real', 1, 1)})"
        if sort == "Bool" and self.words() and rng.random() < 0.6:
            s = rng.choice(self.words())
            compare = ["bvult", "bvule", "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt", "bvsge"]
            return rng.choice([
                lambda: f"(= {terms(s, 2, 3)})",
                lambda: f"(distinct {terms(s, 2, 3)})",
                lambda: f"({rng.choice(compare)} {terms(s, 2, 2)})",
                lambda: f"({rng.choice(compare)} {terms(s, 2, 2)})",
            ])()
        if sort == "Bool" and self.declared and rng.random() < 0.5:
            return f"({rng.choice(['=', '=', 'distinct'])} {terms(rng.choice(self.declared), 2, 3)})"
        if sort == "Bool" and self.arrays and rng.random() < 0.3:
            return f"({rng.choice(['=', '=', 'distinct'])} {terms(rng.choice(list(self.arrays)), 2, 3)})"
        if sort == "Bool" and self.datatypes and rng.random() < 0.5:
            s = rng.choice(list(self.datatypes))
            # A variable can hide a constructor without fields. The name in a tester means the
            # constructor all the same, but not every solver knows that. A variable of the same
            # sort is there too, but more than once.
            testers = [c for c, fields in self.datatypes[s] if fields or scope[s].count(c) == 1]
            if testers and rng.random() < 0.5:
                return f"((_ is {self.use(rng.choice(testers))}) {terms(s, 1, 1)})"
            return f"({rng.choice(['=', '=', 'distinct'])} {terms(s, 2, 3)})"
        if sort == "Int" and self.words() and not self.wired and rng.random() < 0.3:
            s = rng.choice(self.words())
            return f"({rng.choice(['ubv_to_int', 'sbv_to_int'])} {terms(s, 1, 1)})"
        if sort == "Bool":
            return rng.choice([
                lambda: f"(not {terms('Bool', 1, 1)})",
                lambda: f"(and {terms('Bool', 2, 4)})",
                lambda: f"(or {terms('Bool', 2, 4)})",
                lambda: f"(xor {terms('Bool', 2, 3)})",
                lambda: f"(=> {terms('Bool', 2, 4)})",
                lambda: f"(= {terms('Bool', 2, 3)})",
                lambda: f"(distinct {terms('Bool', 2, 3)})",
                *([] if self.wired and "Int" not in self.sorts else [
                    lambda: f"(= {terms('Int', 2, 3)})",
                    lambda: f"(distinct {terms('Int', 2, 4)})",
                    lambda: f"({rng.choice(['<', '<=', '>', '>='])} {terms('Int', 2, 4)})",
                    lambda: f"({rng.choice(['<', '<=', '>', '>='])} {terms('Int', 2, 2)})",
                    lambda: f"((_ divisible {rng.choice([1, 2, 3, 5])}) {terms('Int', 1, 1)})",
                ]),
            ])()
        return rng.choice([
            lambda: f"(+ {terms('Int', 2, 4)})",
            lambda: f"(- {terms('Int', 2, 4)})",
            lambda: f"(- {terms('Int', 1, 1)})",
            lambda: f"(* {self.literal()} {terms('Int', 1, 1)})",
            lambda: f"(div {terms('Int', 1, 1)} {self.divisor()})",
            lambda: f"(div {terms('Int', 1, 1)} {self.divisor()} {self.divisor()})",
            lambda: f"(mod {terms('Int', 1, 1)} {self.divisor()})",
            lambda: f"(abs {terms('Int', 1, 1)})",
            lambda: f"(* {terms('Int', 2, 2)})",
            *([] if self.wired else [
                lambda: f"({rng.choice(['div', 'mod'])} {terms('Int', 2, 2)})",
                lambda: f"({rng.choice(['div', 'mod'])} {terms('Int', 1, 1)} 0)",
            ]),
        ])()

    def real_term(self, depth, scope):
        rng = self.rng

        def terms(s, least, most):
            return " ".join(self.term(s, depth - 1, scope) for _ in range(rng.randint(least, most)))

        return rng.choice([
            lambda: f"(+ {terms('Real', 2, 3)})",
            lambda: f"(+ {terms('Real', 2, 3)})",
            lambda: f"(- {terms('Real', 2, 3)})",
            lambda: f"(- {terms('Real', 1, 1)})",
            lambda: f"(* {self.real_literal()} {terms('Real', 1, 1)})",
            lambda: f"(* {terms('Real', 1, 1)} {self.real_literal()})",
            lambda: f"(/ {terms('Real', 1, 1)} {self.real_literal()})",
            lambda: f"(/ {terms('Real', 1, 1)} {rng.randint(1, 4)})",
            lambda: f"(to_real {terms('Int', 1, 1)})",
            lambda: f"(+ {terms('Real', 1, 1)} {terms('Int', 1, 1)})",
            *([] if self.wired else [
                lambda: f"({rng.choice(['*', '/'])} {terms('Real', 2, 2)})",
                lambda: f"(/ {terms('Real', 1, 1)} 0.0)",
            ]),
        ])()

    def word_term(self, width, depth, scope):
        rng, sort = self.rng, word(width)

        def terms(s, least, most):
            return " ".join(self.term(s, depth - 1, scope) for _ in range(rng.randint(least, most)))

        def extract():
            low = rng.randint(0, 3)
            wide = width + low + rng.randint(0, 3)
            return f"((_ extract {low + width - 1} {low}) {terms(word(wide), 1, 1)})"

        def concat():
            if width == 1:
                return extract()
            low = rng.randint(1, width - 1)
            return f"(concat {terms(word(width - low), 1, 1)} {terms(word(low), 1, 1)})"

        def extend():
            count = rng.randint(0, width - 1)
            name = rng.choice(["zero_extend", "sign_extend"])
            return f"((_ {name} {count}) {terms(word(width - count), 1, 1)})"

        def repeat():
            count = rng.choice([n for n in range(1, width + 1) if width % n == 0])
            return f"((_ repeat {count}) {terms(word(width // count), 1, 1)})"

        def from_int():
            return f"((_ int_to_bv {width}) {terms('Int', 1, 1)})" if "Int" in self.sorts and not self.wired \
                else concat()

        division = ["bvudiv", "bvurem", "bvsdiv", "bvsrem", "bvsmod"]
        return rng.choice([
            lambda: f"({rng.choice(['bvnot', 'bvneg'])} {terms(sort, 1, 1)})",
            lambda: f"({rng.choice(['bvand', 'bvor', 'bvxor'])} {terms(sort, 2, 3)})",
            lambda: f"({rng.choice(['bvnand', 'bvnor', 'bvxnor'])} {terms(sort, 2, 2)})",
            lambda: f"(bvadd {terms(sort, 2, 3)})",
            lambda: f"(bvsub {terms(sort, 2, 2)})",
            lambda: f"(bvmul {terms(sort, 2, 2)})",
            lambda: f"({rng.choice(division)} {terms(sort, 2, 2)})",
            lambda: f"({rng.choice(['bvshl', 'bvlshr', 'bvashr'])} {terms(sort, 2, 2)})",
            lambda: f"((_ {rng.choice(['rotate_left', 'rotate_right'])} {rng.randint(0, 9)}) {terms(sort, 1, 1)})",
            lambda: f"(bvcomp {terms(rng.choice(self.words()), 2, 2)})" if width == 1 else extend(),
            extract, concat, extend, repeat, from_int,
        ])()

    def words(self):
        return [s for s in self.sorts if width_of(s)]

    def declare(self):
        rng = self.rng
        sort = rng.choice(self.sorts)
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
        elif width_of(sort):
            if rng.random() < 0.4:
                self.lines.append(f"(assert (= {name} {self.word_literal(width_of(sort))}))")
        elif sort in self.datatypes and rng.random() < 0.5:
            self.lines.append(f"(assert (= {name} {self.value(sort)}))")
        elif sort == "Bool" and rng.random() < 0.3:
            self.lines.append(f"(assert {rng.choice([name, f'(not {name})'])})")
        self.names[sort].append(name)

    def declare_function(self):
        # The engine for circuits leaves arrays as arguments to others.
        sorts = [s for s in self.sorts if s not in self.arrays] \
            if self.wired and self.rng.random() < 0.9 else self.sorts
        params = [self.rng.choice(sorts) for _ in range(self.rng.randint(1, 3))]
        name, sort = self.new_name("g"), self.rng.choice(self.sorts)
        self.lines.append(f"(declare-fun {name} ({' '.join(params)}) {sort})")
        self.functions.append((name, params, sort))

    def define(self):
        rng = self.rng
        sort = rng.choice(self.sorts)
        if rng.random() < 0.4:
            name = self.new_name("d")
            self.lines.append(f"(define-fun {name} () {sort} {self.term(sort, 2, self.names)})")
            self.names[sort].append(name)
            return
        sorts = [s for s in self.sorts if s not in self.arrays] if self.wired else self.sorts
        params = [(self.new_name("p"), rng.choice(sorts)) for _ in range(rng.randint(1, 3))]
        inner = {s: names + [p for p, t in params if t == s] * 3 for s, names in self.names.items()}
        name = self.new_name("f")
        body = self.term(sort, 3, inner)
        listed = " ".join(f"({p} {s})" for p, s in params)
        self.lines.append(f"(define-fun {name} ({listed}) {sort} {body})")
        self.functions.append((name, [s for _, s in params], sort))

    def masks(self):
        """A formula about masks, and shifts by terms."""
        rng = self.rng
        sort = rng.choice(self.words())
        width = width_of(sort)
        one = f"(_ bv1 {width})"

        def term(depth):
            if depth == 0 or rng.random() < 0.15:
                return self.leaf(sort, self.names)
            a, o = term(depth - 1), self.leaf(sort, self.names)
            power = f"(_ bv{2 ** rng.randrange(width)} {width})"
            return rng.choice([
                lambda: f"(bvshl {one} {o})",
                lambda: f"(bvsub (bvshl {one} {o}) {one})",
                lambda: f"(bvshl (bvnot (_ bv0 {width})) {o})",
                lambda: f"({rng.choice(['bvshl', 'bvlshr'])} {a} {o})",
                lambda: f"({rng.choice(['bvshl', 'bvlshr'])} {a} (_ bv{rng.randrange(width)} {width}))",
                lambda: f"({rng.choice(['bvand', 'bvor', 'bvxor'])} {a} {term(depth - 1)})",
                lambda: f"({rng.choice(['bvand', 'bvor', 'bvxor'])} {a} {term(depth - 1)})",
                lambda: f"({rng.choice(['bvnot', 'bvneg'])} {a})",
                lambda: f"(bvsub {a} {one})",
                lambda: f"(bvand {a} (bvneg {a}))",
                lambda: f"({rng.choice(['bvurem', 'bvudiv', 'bvmul'])} {a} {power})",
                lambda: f"(ite {self.leaf('Bool', self.names)} {a} {term(depth - 1)})",
            ])()

        def atom():
            op = rng.choice(["=", "=", "distinct", "bvult", "bvule"])
            return f"({op} {term(rng.randint(1, 3))} {term(rng.randint(0, 2))})"

        def identity():
            a, b, o = term(1), term(1), self.leaf(sort, self.names)
            mask = f"(bvsub (bvshl {one} {o}) {one})"
            return rng.choice([
                f"(= (bvand {a} (bvnot {mask})) (bvshl (bvlshr {a} {o}) {o}))",
                f"(= (bvadd (bvand {a} {mask}) (bvand {a} (bvnot {mask}))) {a})",
                f"(= (bvadd (bvor {a} {b}) (bvand {a} {b})) (bvadd {a} {b}))",
                f"(= (bvlshr (bvand {a} {b}) {o}) (bvand (bvlshr {a} {o}) (bvlshr {b} {o})))",
                f"(= (bvand {a} (bvsub {a} {one})) (bvsub {a} (bvand {a} (bvneg {a}))))",
                f"(=> (bvule {a} {mask}) (= (bvand {a} {mask}) {a}))",
                f"(= (= (bvand {a} (bvshl {one} {o})) (_ bv0 {width})) "
                f"(= ((_ extract 0 0) (bvlshr {a} {o})) #b0))",
            ])

        atoms = [identity() if rng.random() < 0.3 else atom() for _ in range(rng.randint(1, 3))]
        return atoms[0] if len(atoms) == 1 else f"(and {' '.join(atoms)})"

    def pieces(self):
        """A formula about words that are put together from pieces by `bvor`, `bvxor` or `bvadd`."""
        rng = self.rng
        width = rng.choice([6, 8, 12, 16])
        lines = ["(push 1)"] + [f"(declare-const {x} (_ BitVec {width}))" for x in ("w0", "w1", "w2")]

        def piece(low, high):
            """The bits from `low` to `high` of a word, most often at their place."""
            x, size = rng.choice(["w0", "w1", "w2"]), high - low + 1
            mask = f"(_ bv{(2 ** size - 1) << low} {width})"
            short = f"((_ extract {high} {low}) {x})"
            # Sometimes too far, so that bits are lost, or the pieces have bits in common.
            place = low if rng.random() < 0.8 else rng.randrange(width)
            return rng.choice([
                lambda: f"(bvand {x} {mask})",
                lambda: f"(bvshl (bvlshr {x} (_ bv{low} {width})) (_ bv{low} {width}))",
                lambda: f"(bvshl ((_ zero_extend {width - size}) {short}) (_ bv{place} {width}))",
                lambda: f"(bvshl (bvand {x} (_ bv{2 ** size - 1} {width})) (_ bv{place} {width}))",
                lambda: f"(bvmul ((_ zero_extend {width - size}) {short}) (_ bv{2 ** low} {width}))",
                lambda: f"(_ bv{rng.randrange(2 ** size) << low} {width})",
            ])()

        def word():
            cuts = sorted(rng.sample(range(1, width), rng.randint(1, 3)))
            ends = list(zip([0] + cuts, cuts + [width]))
            if rng.random() < 0.4:
                k = rng.randrange(1, len(ends))
                ends[k] = (max(0, ends[k][0] - 1), ends[k][1])
            parts = [piece(low, high - 1) for low, high in ends if rng.random() < 0.9] or ["w0"]
            rng.shuffle(parts)
            whole = parts[0]
            for part in parts[1:]:
                whole = f"({rng.choice(['bvor', 'bvor', 'bvxor', 'bvadd'])} {whole} {part})"
            return whole

        for _ in range(rng.randint(1, 3)):
            other = rng.choice(["w0", "w1", word(), f"(bvadd w0 (_ bv{rng.randrange(2 ** width)} {width}))"])
            op = rng.choice(["=", "=", "distinct", "bvult", "bvule", "bvsle"])
            lines.append(f"(assert ({op} {word()} {other}))")
        if rng.random() < 0.4:
            # The same pieces, but added.
            whole = word()
            other = whole.replace("(bvor", "(bvadd").replace("(bvxor", "(bvadd")
            lines[4:] = [f"(assert (distinct {whole} {other}))"]
        for x in ("w0", "w1", "w2"):
            if rng.random() < 0.4:
                lines.append(f"(assert (bvule (_ bv{rng.randrange(2 ** width)} {width}) {x}))")
        return lines + ["(check-sat)", "(pop 1)"]

    def crowd(self):
        """A question in which many terms are distinct, or are not, or that depends on something else."""
        rng = self.rng
        sort = rng.choice(["Int", "Int", "Real", "Crowd"])
        names = [f"crowd{i}" for i in range(rng.randint(8, 13))]
        lines = ["(push 1)"] + (["(declare-sort Crowd 0)"] if sort == "Crowd" else [])
        lines += [f"(declare-const {x} {sort})" for x in names]
        lines += [f"(declare-fun crowd-step ({sort}) {sort})", "(declare-const crowd-when Bool)"]

        def term():
            x = rng.choice(names)
            choices = [f"(crowd-step {x})", f"(crowd-step (crowd-step {x}))", f"(ite crowd-when {x} {rng.choice(names)})"]
            if sort != "Crowd":
                number = str(rng.randint(0, 12)) + (".0" if sort == "Real" else "")
                choices += [number, number, f"(+ {x} {number})", f"(- {x} {rng.choice(names)})"]
            return rng.choice(choices)

        listed = rng.sample(names, rng.randint(6, len(names)))
        while len(listed) < rng.randint(9, 13):
            listed.append(term())
        if rng.random() < 0.15:
            listed.append(rng.choice(listed))
        rng.shuffle(listed)
        crowd = f"(distinct {' '.join(listed)})"
        other = rng.choice(["crowd-when", "(not crowd-when)", f"(= {rng.choice(names)} {term()})"])
        lines.append("(assert " + rng.choice([
            crowd, crowd, f"(not {crowd})", f"(and {other} {crowd})", f"(or {other} {crowd})", f"(= {other} {crowd})",
            f"(not (or {other} (not {crowd})))", f"(let ((all {crowd})) (ite {other} all (not all)))",
            f"(or (not {crowd}) (and {other} {crowd}))"]) + ")")
        for _ in range(rng.randint(0, 4)):
            a, b = rng.sample(listed, 2)
            fact = rng.choice([f"(= {a} {b})", f"(= {a} {term()})", f"(= {term()} {b})"])
            lines.append(f"(assert {rng.choice([fact, f'(not {fact})', f'(or {fact} {other})'])})")
        if sort != "Crowd" and rng.random() < 0.6:
            for x in names:
                lines.append(f"(assert (<= 0 {x} {rng.randint(4, 14)}))" if sort == "Int" else
                             f"(assert (<= 0.0 {x} {rng.randint(1, 14)}.0))")
        if rng.random() < 0.2:
            # The terms that are bound are not those of the problem.
            lines.append(f"(assert (forall ((v {sort})) (or (= v {listed[0]}) (distinct v {' '.join(names)}) "
                         f"{' '.join(f'(= v {x})' for x in names)})))")
        return lines + ["(check-sat)", "(pop 1)"]

    def multiples(self):
        """A question about sums of words with factors, and products of words with few bits."""
        rng = self.rng
        width = rng.choice([4, 6, 8, 9, 12])
        short = rng.randint(1, width // 2)
        lines = ["(push 1)"] + [f"(declare-const {x} (_ BitVec {width}))" for x in ("m0", "m1", "m2")]
        lines += [f"(declare-const {x} (_ BitVec {short}))" for x in ("s0", "s1")]

        def literal():
            place = rng.randrange(width)
            n = rng.choice([rng.randint(0, 3), 2 ** place, 2 ** place - 1, 2 ** place + 1, -2 ** place - 1,
                            2 ** place + 2 ** rng.randrange(width) - 1, -rng.randint(1, 4), rng.randrange(2 ** width)])
            return f"(_ bv{n % 2 ** width} {width})"

        def narrow():
            extend = f"(_ {rng.choice(['zero_extend', 'sign_extend'])} {width - short})"
            x, y = (f"({extend} {rng.choice(['s0', 's1'])})" for _ in range(2))
            return rng.choice([x, x, f"(bvsub {x} {y})", f"(bvsub {literal()} {x})", f"(bvadd {x} {y})"])

        def term(depth):
            if depth == 0 or rng.random() < 0.1:
                return rng.choice(["m0", "m0", "m1", "m2", literal(), narrow()])
            a, b = term(depth - 1), term(rng.randrange(depth))
            return rng.choice([
                lambda: f"(bvmul {literal()} {a})", lambda: f"(bvmul {a} {literal()})",
                lambda: f"(bvadd {a} {b})", lambda: f"(bvadd {a} {b})", lambda: f"(bvsub {a} {b})",
                lambda: f"({rng.choice(['bvneg', 'bvnot'])} {a})",
                lambda: f"(bvshl {a} (_ bv{rng.randrange(width + 1)} {width}))",
                lambda: f"(bvmul {narrow()} {narrow()})",
                lambda: f"(bvadd {a} (bvmul {narrow()} {rng.choice([narrow(), 'm0'])}))",
                lambda: f"(let ((square {narrow()})) (bvmul square square))",
            ])()

        def atom():
            if rng.random() < 0.4:
                # Both sides are the same sum, or nearly.
                a, b, c, k = term(2), term(1), term(1), literal()
                last = c if rng.random() < 0.7 else f"(bvadd {c} {literal()})"
                left, right = rng.choice([
                    (f"(bvmul {k} (bvadd {a} {b}))", f"(bvadd (bvmul {k} {b}) (bvmul {a} {k}))"),
                    (f"(bvsub {a} {b})", f"(bvneg (bvadd {b} (bvneg {a})))"),
                    (f"(bvadd {a} {k})", f"(bvsub (bvadd {a} {b}) (bvsub {b} {k}))"),
                    (f"(bvnot {a})", f"(bvsub (bvsub {k} {a}) (bvadd {k} (_ bv1 {width})))"),
                    (f"(bvmul {a} (bvmul {b} {b}))", f"(bvmul {b} (bvmul {a} {b}))"),
                    (f"(bvmul (bvadd {a} {k}) {b})", f"(bvadd (bvmul {a} {b}) (bvmul {b} {k}))"),
                    (f"(bvshl (bvmul {a} m1) {b})", f"(bvmul m1 (bvshl {a} {b}))"),
                    (f"(bvshl (bvadd {a} {k}) m2)", f"(bvadd (bvshl {k} m2) (bvmul {a} (bvshl (_ bv1 {width}) m2)))"),
                ])
                return f"(= (bvadd {left} {c}) (bvadd {last} {right}))"
            op = rng.choice(["=", "=", "=", "distinct", "bvult", "bvslt"])
            return f"({op} {term(rng.randint(1, 3))} {term(rng.randint(0, 2))})"

        for _ in range(rng.randint(1, 3)):
            lines.append(f"(assert {atom() if rng.random() < 0.6 else f'(not {atom()})'})")
        return lines + ["(check-sat)", "(pop 1)"]

    def orders(self):
        """A question about bounds on the differences of a few numbers."""
        rng = self.rng
        sort = rng.choice(["Int", "Real"])
        names = [f"time{i}" for i in range(rng.randint(3, 7))]
        lines = ["(push 1)"] + [f"(declare-const {x} {sort})" for x in names]

        def number():
            n = rng.randint(-6, 6)
            text = str(abs(n)) if sort == "Int" else rng.choice([f"{abs(n)}.0", f"(/ {abs(n)} 3)", f"{abs(n)}.25"])
            return f"(- {text})" if n < 0 else text

        def atom():
            x, y = rng.sample(names, 2)
            relation = rng.choice(["<=", "<", ">=", ">", "="])
            left, right = rng.choice([(f"(- {x} {y})", number()), (f"(- {x} {y})", number()), (x, y), (x, number()),
                                      (f"(+ {x} {number()})", y)])
            return rng.choice([f"({relation} {left} {right})"] * 3 + [f"(not ({relation} {left} {right}))"])

        for _ in range(rng.randint(len(names), 4 * len(names))):
            lines.append(f"(assert (or {' '.join(atom() for _ in range(rng.randint(1, 3)))} false))")
        if rng.random() < 0.3:
            lines.append(f"(assert (distinct {' '.join(names)}))")
        return lines + ["(check-sat)", "(pop 1)"]

    def games(self, most=8):
        """A question about real numbers with quantifiers that take turns, at most this many inside each other."""
        rng = self.rng
        lines = ["(push 1)", "(declare-const r0 Real)", "(declare-const r1 Real)", "(declare-const b0 Bool)"]
        # Some questions are about one formula with all quantifiers in front.
        in_front = rng.random() < 0.6
        near = rng.choice([1, 2, 5, 20])

        def number():
            n = rng.randint(-near, near)
            text = rng.choice([f"{abs(n)}.0"] * 4 + [f"(/ {abs(n)} 3)", f"{abs(n)}.5"])
            return f"(- {text})" if n < 0 else text

        def total(numbers, truths, depth):
            parts = [rng.choice([lambda: f"(* {number()} {rng.choice(numbers)})", lambda: rng.choice(numbers)])()
                     for _ in range(rng.randint(1, 3))]
            if depth > 0 and rng.random() < 0.15:
                parts.append(f"(ite {atom(numbers, truths, 0)} {total(numbers, truths, 0)} {number()})")
            if rng.random() < 0.1:
                parts.append(f"(/ (- {rng.choice(numbers)} {rng.choice(numbers)}) (- 4.0))")
            return f"(+ {' '.join(parts)} {number()})"

        def atom(numbers, truths, depth=1):
            if truths and rng.random() < 0.15:
                return rng.choice(truths)
            relation = rng.choice(["<=", "<=", "<", ">=", ">", "=", "distinct"])
            other = number() if rng.random() < 0.6 else total(numbers, truths, depth)
            return f"({relation} {total(numbers, truths, depth)} {other})"

        def formula(numbers, truths, depth, more):
            if more > 0 and rng.random() < 0.35:
                return quantified(numbers, truths, depth, more)
            if depth == 0:
                return atom(numbers, truths)
            a, b = (formula(numbers, truths, depth - 1, more // 2) for _ in range(2))
            return rng.choice([
                lambda: f"(and {a} {b})", lambda: f"(or {a} {b})", lambda: f"(or {a} {b})", lambda: f"(and {a} {b})",
                lambda: f"(not {a})", lambda: f"(=> {a} {b})", lambda: f"(= {a} {b})", lambda: f"(xor {a} {b})",
                lambda: f"(ite {atom(numbers, truths)} {a} {b})", lambda: f"(ite {a} {b} {atom(numbers, truths)})",
            ])()

        def quantified(numbers, truths, depth, more):
            # A name can hide another one, and a variable need not occur.
            names = rng.sample([f"q{i}" for i in range(8)], rng.choice([1, 1, 1, 2, 3]))
            sorts = {x: rng.choice(["Real"] * 7 + ["Bool"]) for x in names}
            numbers = [x for x in numbers if x not in names] + [x for x in names if sorts[x] == "Real"] * 2
            truths = [x for x in truths if x not in names] + [x for x in names if sorts[x] == "Bool"]
            variables = " ".join(f"({x} {sorts[x]})" for x in names)
            inside = quantified if in_front and more > 1 else formula
            body = inside(numbers, truths, depth, 0 if in_front and more <= 1 else more - 1)
            return f"({rng.choice(['forall', 'exists'])} ({variables}) {body})"

        for _ in range(rng.choice([1, 1, 2])):
            free = (["r0", "r1"], ["b0"]) if rng.random() < 0.4 else (["r0"], [])
            lines.append(f"(assert {quantified(*free, rng.randint(1, 4), rng.randint(1, most))})")
        return lines + ["(check-sat)", "(pop 1)"]

    def multipliers(self, most=3):
        """A question about inequalities with unknown coefficients: whether one point satisfies all of them, and
        whether a sum of them with multipliers is false, or says what another one does."""
        rng = self.rng
        points, rows = rng.randint(1, most), rng.randint(1, most)
        near = rng.choice([1, 1, 2])
        coefficients = [[f"slope{i}_{j}" for j in range(points)] for i in range(rows)]
        lines = ["(push 1)"] + [f"(declare-const {x} Int)" for row in coefficients for x in row]
        lines += [f"(declare-const {x}{i} Int)" for x, n in (("point", points), ("height", rows)) for i in range(n)]

        def number(most):
            n = rng.randint(-most, most)
            return f"(- {-n})" if n < 0 else str(n)

        def product(x, y):
            return rng.choice([f"(* {x} {y})"] * 4 + [f"(* (+ 0 {y}) {x})"])

        for row in coefficients:
            for x in row:
                # Without bounds, no factor of a product has few values.
                if rng.random() < 0.95:
                    lines.append(f"(assert (<= (- {near}) {x} {near}))")
        guard = [number(2) for _ in range(points)] + [number(3)]
        parts = [f"(<= (+ height{i} {' '.join(product(a, f'point{j}') for j, a in enumerate(row))}) 0)"
                 for i, row in enumerate(coefficients)]
        parts.append(f"(<= (+ {guard[-1]} {' '.join(f'(* {g} point{j})' for j, g in enumerate(guard[:-1]))}) 0)")
        rng.shuffle(parts)
        lines.append(f"(assert (and {' '.join(parts[:rng.choice([len(parts), len(parts), len(parts) - 1])])} true))")

        def block(name):
            """The sum of the rows with the multipliers `name` is the false inequality, or some other one."""
            lines.extend(f"(declare-const {name}_{i} Int)" for i in range(rows + 1))
            goal = [number(1) if rng.random() < 0.4 else "0" for _ in range(points)]
            if rng.random() < 0.3:
                goal = rng.choice(coefficients)
            sign = rng.choice([">="] * 9 + ["<="])
            parts = [f"({sign if i == 0 else '>='} {name}_{i} 0)" for i in range(rows + 1)]
            constant = [product(f"height{i}", f"{name}_{i}") for i in range(rows)] + [f"(* {guard[-1]} {name}_{rows})"]
            parts.append(f"(> (+ {' '.join(constant)}) {rng.choice(['0', '0', number(2), 'height0'])})")
            for j in range(points):
                sums = [product(row[j], f"{name}_{i}") for i, row in enumerate(coefficients)]
                parts.append(f"(= (+ {' '.join(sums)} (* {guard[j]} {name}_{rows})) {goal[j]})")
            return f"(and {' '.join(parts)})"

        names = iter(["first", "second", "third", "fourth"])
        for _ in range(rng.randint(1, 2)):
            lines.append(f"(assert (or {' '.join(block(next(names)) for _ in range(rng.randint(1, 2)))} false))")
        return lines + ["(check-sat)", "(pop 1)"]

    def programs(self):
        """A question like that of a program verifier: whether a small program has some property. Each value has a
        name, defined in the branch that uses it, and quantifiers with patterns say what the functions are."""
        rng = self.rng
        lines = ["(push 1)", "(declare-sort Box 0)", "(declare-fun wrap (Int) Box)", "(declare-fun unwrap (Box) Int)",
                 "(declare-fun price (Box) Int)", "(declare-fun total (Box Box) Int)", "(declare-const start Int)",
                 "(assert (forall ((x Int)) (! (= (unwrap (wrap x)) x) :pattern ((wrap x)))))"]
        small = rng.randint(0, 3)
        kind = rng.randrange(3)
        price = [f"(+ {{}} {small})", f"(ite (< {{}} {small}) 0 {{}})", "(* 2 {})"][kind]
        lines.append(f"(assert (forall ((x Box)) (! (= (price x) {price.replace('{}', '(unwrap x)')})"
                     " :pattern ((price x)))))")
        exact = rng.random() < 0.5
        fact = "(= (total x y) (+ (price x) (price y)))" if exact else "(< (price x) (total x y))"
        lines.append(f"(assert (forall ((x Box) (y Box)) (! {fact} :pattern ((total x y)))))")
        count = 0

        def value(known):
            """An expression, and what holds for a name with its value."""
            x, y, k = rng.choice(known), rng.choice(known), rng.randint(1, 3)
            return rng.choice([
                (f"(+ {x} {k})", f"(< {x} {{}})"), (f"(- {x} {k})", f"(<= (+ {{}} {k}) {x})"),
                (f"(price (wrap {x}))", f"(= {{}} {price.replace('{}', x)})"),
                (f"(price (wrap (- {x} 1)))", f"(<= {price.replace('{}', f'(- {x} 1)')} {{}})"),
                (f"(total (wrap {x}) (wrap {y}))",
                 f"(= {{}} (+ {price.replace('{}', x)} (price (wrap {y}))))" if exact
                 else f"(< {price.replace('{}', x)} {{}})")])

        def test(known, facts):
            if facts and rng.random() < 0.85:
                return rng.choice(facts[-2:])
            return f"({rng.choice(['<', '<=', '='])} {rng.choice(known)} {rng.choice([value(known)[0], str(small)])})"

        def run(known, facts, depth):
            """What has to hold for the rest of the program."""
            nonlocal count
            if depth == 0:
                return test(known, facts)
            if depth > 2 or rng.random() < 0.5:
                count += 1
                name = f"value{count}"
                lines.append(f"(declare-const {name} Int)")
                expression, fact = value(known)
                rest = run(known + [name], facts + [fact.replace("{}", name)], depth - 1)
                return f"(=> (= {name} {expression}) {rest})"
            c = test(known, [])
            if rng.random() < 0.7:
                return (f"(and (=> {c} {run(known, facts + [c], depth - 1)})"
                        f" (=> (not {c}) {run(known, facts + [f'(not {c})'], depth - 1)}))")
            return f"(and {test(known, facts)} (=> {c} {run(known, facts + [c], depth - 1)}))"

        goal = run(["start"], [], rng.randint(2, 5))
        return lines + [f"(assert (not {goal}))", "(check-sat)", "(pop 1)"]

    def identities(self):
        """A question about a rule for quotients, remainders and products, most often one that holds. The function
        with a quantifier has nothing to do with it, but then only the search with covers can answer."""
        rng = self.rng
        k = rng.choice(["2", "3", "8", "factor", "factor"])
        names = ["left", "right", "other"]

        def term(depth):
            if depth == 0 or rng.random() < 0.3:
                return rng.choice(names)
            divisor = rng.choice(["unit", k, f"(* unit {k})"])
            inner = term(depth - 1)
            return rng.choice([f"(+ {inner} {rng.choice(['1', 'unit', *names])})", f"(- {inner} {rng.randint(1, 5)})",
                               f"(* {rng.choice(['unit', k])} {inner})", f"(div {inner} {divisor})",
                               f"(mod {inner} {divisor})"])

        x, y = term(1), term(1)
        goal = rng.choice([
            f"(= (div {x} (* unit {k})) (div (div {x} unit) {k}))",
            f"(= (div (mod {x} (* unit {k})) unit) (mod (div {x} unit) {k}))",
            f"(= (mod (mod {x} (* unit {k})) unit) (mod {x} unit))",
            f"(= (div (+ (* unit {y}) {x}) unit) (+ {y} (div {x} unit)))",
            f"(= (mod (+ {x} (* unit {k})) unit) (mod {x} unit))", f"(= (div (* {x} {k}) (* unit {k})) (div {x} unit))",
            f"(=> (<= {x} {y}) (<= (div {x} unit) (div {y} unit)))", f"(=> (< {x} (* {y} unit)) (< (div {x} unit) {y}))",
            f"(=> (= (mod {x} unit) 0) (= (* unit (div {x} unit)) {x}))", f"(= {term(2)} {term(2)})"])
        if rng.random() < 0.2:
            goal = goal.replace(k, rng.choice(["unit", "3", "right"]), 1)
        lines = ["(push 1)", "(declare-fun grows (Int) Int)",
                 *(f"(declare-const {n} Int)" for n in ["unit", "factor", *names]),
                 "(assert (forall ((n Int)) (! (<= n (grows n)) :pattern ((grows n)))))", "(assert (< 0 unit))"]
        lines += [f"(assert (<= 0 {n}))" for n in names if rng.random() < 0.7]
        if rng.random() < 0.8:
            lines.append("(assert (< 0 factor))")
        return lines + [f"(assert (not {goal}))", "(check-sat)", "(pop 1)"]

    def choices(self):
        """A question about integers that are chosen from a few, most often from literals."""
        rng = self.rng
        lines = ["(push 1)"] + [f"(declare-const {c} Bool)" for c in ("c0", "c1", "c2", "c3", "c4")]
        lines += [f"(declare-const {x} Int)" for x in ("k0", "k1")] + ["(declare-fun pick (Int) Int)"]
        # What a script is about: only literals, or other integers too.
        others = rng.choice([[], [], ["k0"], ["k0", "k1", "(+ k0 k1)", "(pick k0)", "(* 2 k1)"]])
        near = rng.choice([1, 3, 3, 9, 200])
        known = []

        def number():
            n = rng.choice([rng.randint(-near, near)] * 6 + [rng.choice([-1, 1]) * 2 ** rng.randint(1, 70)])
            return f"(- {-n})" if n < 0 else str(n)

        def leaf():
            return rng.choice(others) if others and rng.random() < 0.3 else number()

        def term(depth):
            if known and rng.random() < 0.3:
                return rng.choice(known)
            if depth == 0:
                return leaf()
            a = term(depth - 1)
            return rng.choice([lambda: f"(ite {condition(depth - 1)} {a} {term(depth - 1)})"] * 6 + [
                lambda: f"(+ {a} {number()})", lambda: f"(+ {number()} {a} {number()})",
                lambda: f"(* {number()} {a})", lambda: f"(- {a})", lambda: f"(- {a} {term(depth - 1)})",
                lambda: f"(+ {a} {term(depth - 1)})", lambda: f"(pick {a})" if others else a])()

        def condition(depth):
            if depth <= 0 or rng.random() < 0.5:
                return rng.choice(["c0", "c1", "c2", "c3", "c4"])
            return comparison(depth - 1)

        def comparison(depth):
            op = rng.choice(["=", "=", "=", "<=", "<", ">", ">=", "distinct"])
            return f"({op} {term(depth)} {rng.choice([number(), leaf(), term(depth)])})"

        for i in range(rng.randint(1, 5)):
            t = term(rng.randint(1, 3))
            lines.append(f"(define-fun chosen{i} () Int {t})")
            known.append(f"chosen{i}")
        for _ in range(rng.randint(1, 6)):
            clause = [comparison(rng.randint(1, 3)) for _ in range(rng.choice([1, 1, 2, 3]))]
            lines.append(f"(assert (or {' '.join(clause)} false))")
        return lines + ["(check-sat)", "(pop 1)"]

    def roots(self):
        """A question about real numbers that are roots of polynomials, with bounds close to them."""
        rng = self.rng
        lines = ["(push 1)"] + [f"(declare-const r{i} Real)" for i in range(4)] + ["(declare-const c Bool)"]
        # A solution, which most often has irrational values.
        value = {}

        def decimal(x):
            return f"(- {-x:.7f})" if x < 0 else f"{x:.7f}"

        def equation(a, b):
            a, b = (b, a) if rng.random() < 0.3 else (a, b)
            return f"(= {a} {b})" if rng.random() < 0.8 else f"(and (<= {a} {b}) (<= {b} {a}))"

        for i in range(rng.randint(1, 4)):
            x, n = f"r{i}", rng.randint(1, 9)
            y = rng.choice(list(value)) if value and rng.random() < 0.8 else None
            if y is None or abs(value[y]) > 50:
                degree = rng.choice([2, 2, 3, 5])
                value[x] = n ** (1 / degree) * (rng.choice([-1, 1]) if degree == 2 else 1)
                parts = [(f"(* {' '.join([x] * degree)})", f"{n}.0")]
                if rng.random() < 0.3:
                    # A root of a polynomial with more terms: (x - k) * x = n.
                    k = rng.randint(-3, 3)
                    value[x] = (k + rng.choice([-1, 1]) * (k * k + 4 * n) ** 0.5) / 2
                    parts = [(f"(* {x} (- {x} {decimal(k)}))", f"{n}.0")]
            else:
                v = value[y]
                kind = rng.choice(["square", "product", "linear", "circle", "power"])
                if kind == "square" and v > 0:
                    value[x], parts = rng.choice([-1, 1]) * v ** 0.5, [(f"(* {x} {x})", y)]
                elif kind == "product" and abs(v) > 0.1:
                    value[x], parts = n / v, [(f"(* {y} {x})", f"{n}.0")]
                elif kind == "circle":
                    r = int(v * v) + n
                    value[x] = rng.choice([-1, 1]) * (r - v * v) ** 0.5
                    parts = [(f"(+ (* {x} {x}) (* {y} {y}))", f"{r}.0")]
                elif kind == "power":
                    value[x], parts = v ** 3 - n, [(f"(+ {x} {n}.0)", f"(* {y} {y} {y})")]
                else:
                    value[x], parts = n - 2 * v, [(f"(+ {x} (* 2.0 {y}))", f"{n}.0")]
            lines += [f"(assert {equation(*part)})" for part in parts]
        # The sign of a square root is one more choice, so not all of these agree with the solution.
        for _ in range(rng.randint(0, 5)):
            x, y = rng.choice(list(value)), rng.choice(list(value))
            t, v = rng.choice([(x, value[x])] * 2 + [
                (f"(* {x} {y})", value[x] * value[y]), (f"(+ {x} {y})", value[x] + value[y]),
                (f"(- (* {x} {x}) {y})", value[x] ** 2 - value[y])])
            if abs(v) > 1e6:
                continue
            distance = rng.choice([1, 0.1, 0.01, 0.0001])
            above = rng.random() < 0.5
            bound = v + distance if above else v - distance
            holds = rng.random() < 0.9
            literal = f"({rng.choice(['<', '<=']) if above == holds else rng.choice(['>', '>='])} {t} {decimal(bound)})"
            lines.append(f"(assert {rng.choice([literal, literal, f'(or c {literal})', f'(ite c {literal} (= {x} {y}))'])})")
        return lines + ["(check-sat)", "(pop 1)"]

    def script(self):
        rng = self.rng
        self.lines += ["; A comment with ( and | and \"", "(set-info :source |text ( with \" and ;|)",
                       "(set-option :incremental true)", "(set-logic ALL)"]
        # Eremos only treats these as games if all assertions are about real numbers and Booleans, so they
        # come before any other assertion.
        for _ in range(8):
            self.lines += self.games(most=4)
        # These come first, since later ones share assertions with sums.
        for _ in range(0 if self.wired and "Int" not in self.sorts else 10):
            self.lines += self.orders()
            self.lines += self.choices()
        for i, sort in enumerate(self.declared):
            self.lines += [f"(declare-sort {sort} 0)", f"(declare-const element{i} {sort})"]
        self.lines += self.declarations
        self.lines += [f"(declare-const array{i} {sort})" for i, sort in enumerate(self.arrays)]
        self.lines += [f"(declare-const set{i} {sort})" for i, sort in enumerate(self.sets)]
        self.lines += [f"(declare-const some{i} {sort})" for i, sort in enumerate(self.datatypes)]
        for _ in range(rng.randint(2, 6)):
            self.declare()
        if self.declared or self.wired or rng.random() < 0.1:
            for _ in range(rng.randint(1, 3)):
                self.declare_function()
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
                if self.declared and rng.random() < 0.3:
                    # Where it is asserted, this is one node and not an equation for each pair.
                    s = rng.choice(self.declared)
                    listed = " ".join(self.term(s, 1, self.names) for _ in range(rng.randint(3, 5)))
                    self.lines += ["(push 1)", f"(assert (distinct {listed}))", f"(assert {t})",
                                   "(check-sat)", "(pop 1)"]
                elif rng.random() < 0.3:
                    self.lines.append(f"(check-sat-assuming ({t} {self.leaf('Bool', self.names)}))")
                else:
                    self.lines += ["(push 1)", f"(assert {t})", "(check-sat)", "(pop 1)"]
        closed = [self.closed() for _ in range(12 if self.quantifiers else 0)]
        closed += [self.structural() for _ in range(20 if self.datatypes else 0)]
        closed += [self.elements() for _ in range(20 if self.arrays else 0)]
        closed += [self.members() for _ in range(30 if self.sets else 0)]
        closed += [self.written() for _ in range(12 if self.arrays and self.quantifiers else 0)]
        closed += [self.masks() for _ in range(12 if self.words() else 0)]
        for formula in closed:
            for t in (formula, f"(not {formula})"):
                self.lines += ["(push 1)", f"(assert {t})", "(check-sat)", "(pop 1)"]
        for _ in range(4 if self.datatypes else 0):
            self.lines += self.renamed()
        for _ in range(10 if self.datatypes else 0):
            self.lines += self.nested()
        for _ in range(6 if self.declared or not self.wired else 0):
            self.lines += self.equations()
        for _ in range(5):
            self.lines += self.crowd()
        for _ in range((12 if self.wired else 4) if self.declared else 0):
            self.lines += self.table()
            self.lines += self.branches()
        for _ in range(25 if self.wired else 0):
            self.lines += self.calls()
        for _ in range(6 if self.words() else 0):
            self.lines += self.pieces()
            self.lines += self.multiples()
            self.lines += self.multiples()
        for _ in range(12 if "String" in self.sorts else 0):
            self.lines += self.texts()
            if self.rng.random() < 0.5:
                self.lines += self.characters()
                self.lines += self.sides()
        for _ in range(4 if "Real" in self.sorts else 0):
            self.lines += self.mixture()
        for _ in range(3 if "Real" in self.sorts and self.quantifiers else 0):
            self.lines += self.games(most=2)
        for _ in range(10 if "Real" in self.sorts and not self.wired else 0):
            self.lines += self.products("Real")
            self.lines += self.roots()
        for _ in range((25 if self.wired else 10) if "Int" in self.sorts else 0):
            self.lines += self.products("Int")
        for _ in range(4 if "Int" in self.sorts else 0):
            self.lines += self.multipliers(most=2)
        for _ in range(8 if "Int" in self.sorts and self.quantifiers else 0):
            self.lines += self.programs()
        for _ in range(8 if "Int" in self.sorts and self.quantifiers else 0):
            self.lines += self.identities()
        self.lines.append("(check-sat)")
        return "\n".join(self.lines) + "\n"


def tables():
    """Every bit of the result of each operator, for all bit-vectors of width 3, and results of
    integer division."""
    unary = ["bvnot", "bvneg"] + [f"(_ rotate_{side} {k})" for side in ("left", "right") for k in range(5)]
    binary = ["bvadd", "bvsub", "bvmul", "bvudiv", "bvurem", "bvsdiv", "bvsrem", "bvsmod", "bvand", "bvor",
              "bvxor", "bvnand", "bvnor", "bvxnor", "bvshl", "bvlshr", "bvashr"]
    relations = ["bvult", "bvule", "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt", "bvsge"]
    values = [f"#b{n:03b}" for n in range(8)]
    pairs = [f"{x} {y}" for x in values for y in values]
    results = [f"({op} {x})" for op in unary for x in values] + [f"({op} {xy})" for op in binary for xy in pairs]
    questions = [f"(= ((_ extract {k} {k}) {t}) #b1)" for t in results for k in range(3)]
    questions += [f"({op} {xy})" for op in relations for xy in pairs]
    questions += [f"(= (sbv_to_int {x}) {n})" for x in values for n in ["0", "1", "3", "(- 1)", "(- 4)"]]
    # Division of terms whose values only the assertions say.
    numbers = [f"(- {-n})" if n < 0 else str(n) for n in range(-8, 9)]
    questions += [f"(and (= a {x}) (= b {y}) (= ({op} a b) {k}))" for op in ("div", "mod")
                  for x in numbers[::3] + ["7"] for y in ("(- 3)", "(- 2)", "1", "2", "3") for k in numbers[3:14]]
    declared = "(declare-const a Int)(declare-const b Int)\n"
    return "(set-option :incremental true)\n(set-logic ALL)\n" + declared + "".join(f"(push 1)(assert {q})(check-sat)(pop 1)\n" for q in questions)


def text_tables():
    """The characters of the result of each operator on strings, for short words."""
    words = ["", "a", "b", "aa", "ab", "ba", "aab", "aba", "bab", "abab"]
    texts = [f'"{w}"' for w in words]
    short, numbers = texts[:5], ["(- 1)", "0", "1", "2", "3", "5"]
    regexes = ['(str.to_re "")', '(str.to_re "a")', '(str.to_re "ab")', "re.allchar", "re.all", "re.none",
               '(re.range "a" "b")', '(re.range "b" "a")', '(re.range "a" "ab")', '(re.* (str.to_re "ab"))',
               '(re.+ (str.to_re "a"))', '(re.opt (str.to_re "b"))', '(re.comp (str.to_re "a"))',
               '(re.comp (re.* re.allchar))', '(re.union (str.to_re "a") (str.to_re "ab"))',
               '(re.inter (re.+ re.allchar) (re.* (str.to_re "a")))',
               '(re.diff re.all (re.++ re.all (str.to_re "b") re.all))',
               '(re.diff re.all (str.to_re "a") (str.to_re "ab"))',
               '((_ re.^ 2) (str.to_re "a"))', '((_ re.^ 0) re.none)', '((_ re.loop 1 2) re.allchar)',
               '((_ re.loop 2 1) (str.to_re "a"))', '(re.++ re.all (str.to_re "b") re.allchar)']
    results = [f"(str.{op} {s} {u} {v})" for op in ("replace", "replace_all")
               for s in texts for u in short for v in short[:3] + ['"aa"']]
    results += [f"(str.substr {s} {i} {n})" for s in texts[4:] for i in numbers for n in numbers]
    results += [f"(str.at {s} {i})" for s in texts for i in numbers] + [f"(str.++ {s} {u} {s})" for s in short for u in short]
    results += [f'(str.{op} {s} {r} "b")' for op in ("replace_re", "replace_re_all") for s in texts for r in regexes]
    questions = [f"(= (str.at {t} {k}) \"{c}\")" for t in results for k in range(4) for c in "ab"]
    questions += [f"(= (str.len {t}) {n})" for t in results for n in range(5)]
    questions += [f"(= (str.indexof {s} {u} {i}) {k})" for s in texts for u in short for i in numbers
                  for k in ["(- 1)", "0", "1", "2", "3"]]
    questions += [f"(str.{op} {s} {u})" for op in ("contains", "prefixof", "suffixof", "<", "<=")
                  for s in texts for u in texts]
    questions += [f"(str.in_re {s} {r})" for s in texts for r in regexes]
    questions += [f"(= (str.indexof_re {s} {r} {i}) {k})" for s in texts for r in regexes
                  for i in ["(- 1)", "0", "1", "3"] for k in ["(- 1)", "0", "1", "3"]]
    digits = ['""', '"0"', '"9"', '"00"', '"012"', '"120"', '"-1"', '"1a"', '" 1"', '"\\u{30}"', '"\\u{ff11}"']
    questions += [f"(= (str.to_int {s}) {n})" for s in digits for n in ["(- 1)", "0", "1", "9", "12", "120"]]
    questions += [f"(= (str.from_int {n}) {s})" for s in digits for n in ["(- 1)", "0", "1", "9", "12", "120"]]
    codes = ["(- 1)", "0", "48", "97", "65297", "196607", "196608"]
    questions += [f"(= (str.to_code {s}) {n})" for s in digits + ['"a"'] for n in codes]
    questions += [f"(= (str.len (str.from_code {n})) {k})" for n in codes for k in (0, 1)]
    questions += [f"(= (str.from_code {n}) {s})" for n in codes for s in digits + ['"a"', '"\\u{0}"']]
    questions += [f"(str.is_digit {s})" for s in digits + ['"/"', '":"', '"5"']]
    # How literals are written.
    written = ['"\\u{61}"', '"\\u0061"', '"\\u{061}"', '"\\u{00061}"', '"\\u{000061}"', '"\\u61"', '"\\u{}"',
               '"\\x61"', '"\\n"', '"\\\\"', '"\"\""', '"\\u{2ffff}"', '"\\u{30000}"', '"\\u{6 1}"', '"\\U0061"',
               '"\\u00611"', '"\\u{61"', '"; ("', '"|"']
    questions += [f"(= (str.len {s}) {n})" for s in written for n in range(1, 10)]
    questions += [f"(= {s} {u})" for s in written for u in written[:6] + ['"a"', '"a1"']]
    return "(set-option :incremental true)\n(set-logic ALL)\n" + "".join(
        f"(push 1)(assert {q})(check-sat)(pop 1)\n" for q in questions)


def answers(command, script, timeout=60, reasons=None):
    """The answers to a script. The reasons for `unknown` go into the list `reasons`."""
    try:
        run = subprocess.run(command, input=script.encode(), capture_output=True, timeout=timeout,
                             env=ENVIRONMENT)
    except subprocess.TimeoutExpired:
        return ["timeout"]
    if reasons is not None:
        reasons += [line for line in run.stderr.splitlines() if line.startswith(b"eremos: ")]
    if run.returncode:
        # What went wrong comes after the reasons for each `unknown`, and before a list of addresses.
        lines = [line for line in run.stderr.splitlines() if not line.startswith(b"eremos: ")]
        return [f"exit code {run.returncode}: {b' '.join(lines)[:200]}"]
    lines = run.stdout.decode(errors="replace").split("\n")
    return [line for line in lines if line.strip()] or [f"no output: {run.stderr[:200]}"]


def compare(seed, options):
    """Compare on the script for a seed, or on tables, which are given by their function."""
    script = seed() if callable(seed) else Generator(seed).script()
    engine = ["--engine", options.engine] if options.engine else []
    reasons = []
    ours = answers([EREMOS, "--steps", str(options.steps), *engine], script, reasons=reasons)
    theirs = answers([options.reference, *options.reference_option], script, options.timeout)
    counts = collections.Counter()
    # Not an error, because the solver evaluated the model, but the engine has missed something.
    counts["models that Eremos rejected"] += sum(b"the model it found is wrong" in r for r in reasons)
    counts["refutations that Eremos rejected"] += sum(b"refutation was rejected" in r for r in reasons)
    counts["certificates that Eremos rejected"] += sum(b"the certificate was rejected" in r for r in reasons)
    problem = None
    known = ("sat", "unsat", "unknown")
    if any(a not in known for a in ours):
        problem = f"Eremos: {next(a for a in ours if a not in known)}"
    elif any(a not in known for a in theirs):
        # A script that the reference rejects or cannot finish tests nothing.
        counts["reference failed"] += 1
        if callable(seed):
            problem = f"the reference failed on the {seed.__name__}"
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
        path = ROOT / "scratch" / f"compare-{seed.__name__ if callable(seed) else seed}.smt2"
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
    parser.add_argument("--engine", help="the only engine that Eremos may use")
    parser.add_argument("--timeout", type=float, default=10,
                        help="seconds for the other solver on a script")
    parser.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) // 2))
    options = parser.parse_args()

    totals = collections.Counter()
    with concurrent.futures.ThreadPoolExecutor(options.jobs) as pool:
        seeds = [tables, text_tables, *range(options.seed, options.seed + options.count)]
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
