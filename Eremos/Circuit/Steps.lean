import Eremos.Circuit.Wires
import Eremos.Cover.Check

/-!
# From a problem to a circuit

A circuit is built in steps, one for each term. The order is up to a search, and so is the choice
between several ways to get the wires of a term. Each step is checked before it is done, so a wrong
one does nothing.

**Reading an array** is a choice: an element of `write a i e` is `e` at the index `i`, and otherwise
that of `a`. So the steps for a term that reads an array go through what was written, down to arrays
of which nothing is known. The elements of these are inputs. This needs terms that the problem does
not have, so a search may add some (`Problem.extend`).

`verification/EremosProofs/Circuit/Steps.lean` proves what the wires say after any steps.
-/

namespace Eremos.Circuit

/-- What is known about the nodes, given that the assertions are true. -/
structure Known where
  values : Array (Option Bool)
  /-- A node is both true and false, so the assertions cannot be true. -/
  isRefuted : Bool := false
deriving Inhabited

/-- Say that a node has a value. -/
def Known.set (k : Known) (i : Nat) (b : Bool) : Known :=
  let { values, isRefuted } := k
  match values[i]? with
  | some (some c) => { values, isRefuted := isRefuted || b != c }
  | _ => { values := values.set! i (some b), isRefuted }

/-- The arguments of an `and` are true if it is, and so on. -/
def facts (p : Problem) : Known :=
  go p.nodes.size <| p.asserts.foldl (init := { values := Array.replicate p.nodes.size none })
    fun known a => known.set a true
where
  go : Nat → Known → Known
    | 0, known => known
    | i + 1, known => go i <| match p.nodes[i]?, known.values[i]? with
      | some ⟨.not, [a]⟩, some (some b) => known.set a !b
      | some ⟨.and, [a, b]⟩, some (some true) => (known.set a true).set b true
      | some ⟨.or, [a, b]⟩, some (some false) => (known.set a false).set b false
      | _, _ => known

/-- A problem and what the steps need to know about it. -/
structure Context where
  problem : Problem
  sorts : Array (Option Srt)
  known : Known
  /-- Each integer as a sum. -/
  linears : Thunk (Array Linear)
  /-- Each bit-vector as a sum. -/
  sums : Thunk (Array Linear)
  /-- What the rules and axioms about numbers and other sorts need. -/
  tables : Thunk Tables
  /-- The values that each term can have because of its sort. -/
  root : Thunk Cover.Root
  index : Thunk Cover.Index
deriving Inhabited

def Context.of (p : Problem) : Context where
  problem := p
  sorts := p.sorts
  known := facts p
  linears := .mk fun _ => p.linears
  sums := .mk fun _ => p.sums p.linears
  tables := .mk fun _ => p.tables
  root := .mk fun _ => { doms := p.sorts.map Cover.domOfSort }
  index := .mk fun _ => p.nodes.size.fold (init := {}) fun i _ index =>
    index.insertIfNew p.nodes[i] i

namespace Context

variable (t : Context)

@[inline] def node (i : Nat) : Option Node := t.problem.nodes[i]?

@[inline] def sort (i : Nat) : Option Srt := t.sorts.getD i none

/-- What the first word is more than the second, if they have the width `w`. -/
def difference (w x y : Nat) : Linear :=
  ((t.sums.get.getD x (.term x)).sub (t.sums.get.getD y (.term y))).wrap w

/-- Whether two terms are the same, or are words with the same sum. -/
def areEqual (x y : Nat) : Bool :=
  x == y || match t.sort x with
    | some (.word w) => t.sort y == some (.word w) && decide (t.difference w x y = {})
    | _ => false

/-- Whether two terms are words whose sums differ by a number other than `0`. -/
def areDifferent (x y : Nat) : Bool :=
  match t.sort x with
  | some (.word w) =>
    let d := t.difference w x y
    d.terms.isEmpty && d.const % (2 ^ w : Nat) != 0
  | _ => false

/-- A word as a sum of `terms`, modulo a power of two for its width. This goes at most `depth` levels down,
and what it does not know is a term too. -/
def expand (terms : List Nat) : (depth i : Nat) → Linear
  | 0, i => .term i
  | depth + 1, i =>
    if terms.contains i then .term i
    else match t.node i with
      | some n =>
        let exact (a : Nat) : Linear := match Node.word? (t.node a) with
          | some k => { const := k }
          | none => .term a
        n.sum exact (expand terms depth) i
      | none => .term i

/-- Whether the node `k` is `2 ^ b` modulo `2 ^ w`, where `b` is a node. -/
def isPower (w b k : Nat) : Bool := match t.node k with
  | some ⟨.wordBinary .shl v, [o, c]⟩ => v == w && c == b && Node.word? (t.node o) == some 1
  | _ => false

/-- A word as a polynomial over `terms`, modulo a power of two for its width. Like `expand`, this goes at most
`depth` levels down. A shift is a product with a power, if that is one of the terms. -/
def multiplyOut (terms : List Nat) : (depth i : Nat) → Polynomial
  | 0, i => .term i
  | depth + 1, i =>
    if terms.contains i then .term i
    else match t.node i with
      | some ⟨.word _ k, []⟩ => .constant k
      | some ⟨.wordUnary .neg _, [a]⟩ => (multiplyOut terms depth a).scale [] (-1)
      | some ⟨.wordUnary .not _, [a]⟩ => ((multiplyOut terms depth a).scale [] (-1)).add (.constant (-1))
      | some ⟨.wordBinary .add _, [a, b]⟩ => (multiplyOut terms depth a).add (multiplyOut terms depth b)
      | some ⟨.wordBinary .mul _, [a, b]⟩ => (multiplyOut terms depth a).mul (multiplyOut terms depth b)
      | some ⟨.wordBinary .shl w, [a, b]⟩ => match Node.word? (t.node b) with
        | some k => if k < w then (multiplyOut terms depth a).scale [] (2 ^ k : Nat) else []
        | none => match terms.find? (t.isPower w b) with
          | some k => (multiplyOut terms depth a).mul (.term k)
          | none => .term i
      | _ => .term i

/-- Whether the node `e` says that `x` and `y` are equal. -/
def isEquation (e x y : Nat) : Bool :=
  t.node e == some ⟨.eq, [x, y]⟩ || t.node e == some ⟨.eq, [y, x]⟩

/-- An integer as a sum. The table may not have literals that a search has added. -/
def number (a : Nat) : Linear :=
  match t.node a with
  | some ⟨.int k, []⟩ => { const := k }
  | _ => t.linears.get.getD a (.term a)

/-- What a node says about integers: `(true, x)` is `x = 0`, and `(false, x)` is `x ≤ 0`. -/
def comparison (i : Nat) : Option (Bool × Linear) :=
  match t.node i with
  | some ⟨.eq, [x, y]⟩ =>
    if t.sort x == some .int then some (true, (t.number x).sub (t.number y)) else none
  | some ⟨.le, [x, y]⟩ => some (false, (t.number x).sub (t.number y))
  | _ => none

def isTrue (i : Nat) : Bool := t.known.values[i]? == some (some true)

/-- Whether a term has a declared sort. Such a term has no wires. -/
def isElement (i : Nat) : Bool := t.sort i matches some (.declared _)

/-- Whether a term is a number, which has no wires either. -/
def isNumber (i : Nat) : Bool := t.sort i matches some .int | some .real

end Context

/-! ## Steps -/

/-- Why two nodes have the same value. -/
inductive Why where
  /-- An equation that is known to be true. -/
  | equation (e : Nat)
  /-- The first one reads what was written, and the second one is that. -/
  | written
  /-- The first one reads an array where nothing was written, and the second one reads it before. -/
  | kept
  /-- Both read an array at the same index, and an equation that is known says that the arrays are
  equal. -/
  | through (e : Nat)
  /-- They are equations between the same terms, in the other order. -/
  | mirrored
  /-- They compare integers whose difference is the same, or the opposite one in two equations. -/
  | rearranged
  /-- They are words that are the same sum of these terms, which are at most `depth` levels below. -/
  | summed (terms : List Nat) (depth : Nat)
  /-- They are equations between words. The differences of their arguments are the same sum of these terms, or
  one is the other with the opposite sign. -/
  | balanced (terms : List Nat) (depth : Nat)
  /-- They are words that are the same polynomial over these terms, which are at most `depth` levels below. -/
  | multiplied (terms : List Nat) (depth : Nat)
deriving Repr, Inhabited

def Why.holds (t : Context) (i j : Nat) : Why → Bool
  | equation e => t.isTrue e && t.isEquation e i j
  | written => match t.node i with
    | some ⟨.read, [w, k]⟩ => match t.node w with
      | some ⟨.write, [_, l, e]⟩ => e == j && t.areEqual k l
      | _ => false
    | _ => false
  | kept => match t.node i, t.node j with
    | some ⟨.read, [w, k]⟩, some ⟨.read, [a, m]⟩ => match t.node w with
      | some ⟨.write, [b, l, _]⟩ => a == b && k == m && t.areDifferent k l
      | _ => false
    | _, _ => false
  | through e => match t.node i, t.node j with
    | some ⟨.read, [a, k]⟩, some ⟨.read, [b, l]⟩ => k == l && t.isTrue e && t.isEquation e a b
    | _, _ => false
  | mirrored => match t.node i, t.node j with
    | some ⟨.eq, [x, y]⟩, some ⟨.eq, [u, v]⟩ => x == v && y == u
    | _, _ => false
  | rearranged => match t.comparison i, t.comparison j with
    | some (e, x), some (f, y) => e == f && (decide (x = y) || e && decide (x = y.scale (-1)))
    | _, _ => false
  | summed terms depth => match t.sort i with
    | some (.word w) => t.sort j == some (.word w) &&
      decide (((t.expand terms depth i).sub (t.expand terms depth j)).wrap w = {})
    | _ => false
  | balanced terms depth => match t.node i, t.node j with
    | some ⟨.eq, [x, y]⟩, some ⟨.eq, [u, v]⟩ => match t.sort x with
      | some (.word w) =>
        let d := (t.expand terms depth x).sub (t.expand terms depth y)
        let e := (t.expand terms depth u).sub (t.expand terms depth v)
        t.sort u == some (.word w) && (decide ((d.sub e).wrap w = {}) || decide ((d.add e).wrap w = {}))
      | _ => false
    | _, _ => false
  | multiplied terms depth => match t.sort i with
    | some (.word w) => t.sort j == some (.word w) &&
      ((t.multiplyOut terms depth i).add ((t.multiplyOut terms depth j).scale [] (-1))).isZero w
    | _ => false

/-- Whether the arguments `xs` are `us` if `c` is true, and otherwise `vs`. -/
def areChosen (t : Context) (c : Nat) : (xs us vs : List Nat) → Bool
  | [], [], [] => true
  | x :: xs, u :: us, v :: vs =>
    (x == u && x == v || t.node x == some ⟨.ite, [c, u, v]⟩) && areChosen t c xs us vs
  | _, _, _ => false

/-- Whether the nodes say the same about their arguments, and those of `i` are those of `x` if `c` is true, and
otherwise those of `y`. -/
def isDistributed (t : Context) (i c x y : Nat) : Bool :=
  match t.node i, t.node x, t.node y with
  | some ⟨f, xs⟩, some ⟨g, us⟩, some ⟨h, vs⟩ =>
    f == g && f == h && f.binds.isNone && t.sort c == some .bool && t.sort x == some .bool &&
      t.sort y == some .bool && areChosen t c xs us vs
  | _, _, _ => false

/-- Whether the node `i` is `x` if `c` is true, and otherwise `y`, because it reads an array that is
such a choice, or in which something was written. -/
def isChoice (t : Context) (i c x y : Nat) : Bool :=
  (t.sort x).isSome && t.sort x == t.sort y && match t.node i, t.node y with
  | some ⟨.read, [w, k]⟩, some ⟨.read, [b, l]⟩ => k == l && match t.node w with
    | some ⟨.write, [a, m, e]⟩ => a == b && x == e && t.isEquation c k m
    | some ⟨.ite, [d, u, v]⟩ => c == d && v == b && t.node x == some ⟨.read, [u, k]⟩
    | _ => false
  | _, _ => false

/-- What to do next for a circuit. -/
inductive Step where
  /-- Build the circuit for a node, if its arguments are done, and otherwise add inputs for it. -/
  | node (i : Nat)
  /-- Use the wires of `j` for `i`. -/
  | same (i j : Nat) (why : Why)
  /-- The node `i` is `x` if `c` is true, and otherwise `y`. -/
  | choice (i c x y : Nat)
  /-- The node `i` compares integers whose difference is a number. -/
  | constant (i : Nat)
  /-- The value of a Boolean node is known. -/
  | known (i : Nat)
deriving Inhabited

/-- The build after a step. -/
def Build.step (t : Context) : Build → Step → Build
  | ⟨g, done, fits⟩, .node i =>
    match t.node i with
    | none => ⟨g, done, fits⟩
    | some n =>
      match n.args.mapM (wires ⟨g, done, fits⟩) with
      | some args => extend done fits i (circuit g i (t.sort i) n.op args)
      | none => extend done fits i (inputs g i (t.sort i))
  | ⟨g, done, fits⟩, .same i j why =>
    if why.holds t i j then extend done fits i ⟨g, .rfl, wires ⟨g, done, fits⟩ j⟩
    else ⟨g, done, fits⟩
  | ⟨g, done, fits⟩, .choice i c x y =>
    if isChoice t i c x y || isDistributed t i c x y then
      match [c, x, y].mapM (wires ⟨g, done, fits⟩) with
      | some args => extend done fits i (circuit g i none .ite args)
      | none => ⟨g, done, fits⟩
    else ⟨g, done, fits⟩
  | ⟨g, done, fits⟩, .constant i =>
    match t.comparison i with
    | some (isEquation, x) =>
      if x.terms.isEmpty then
        let v := if isEquation then x.const == 0 else decide (x.const ≤ 0)
        extend done fits i (.here (.bool (g.mkConstCached v)))
      else ⟨g, done, fits⟩
    | none => ⟨g, done, fits⟩
  | ⟨g, done, fits⟩, .known i =>
    match t.known.values[i]? with
    | some (some v) => extend done fits i (.here (.bool (g.mkConstCached v)))
    | _ => ⟨g, done, fits⟩

/-- Circuits with more gates than this take too much memory. -/
def maxGates : Nat := 3200000

/-- The build after more steps, or after some of them if it gets too large. -/
def Build.steps (t : Context) (b : Build) (steps : Array Step) : Build :=
  steps.foldl (init := b) fun b s => if b.gates.decls.size > maxGates then b else b.step t s

def build (t : Context) (steps : Array Step) : Build :=
  (Build.empty t.problem.nodes.size).steps t steps

end Eremos.Circuit
