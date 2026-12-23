import Eremos.Dom
import Eremos.Problem

/-!
# Linear arithmetic

Every term is a linear expression over some terms: at worst, over itself. Domains
then give linear inequalities, and a sum of these with positive weights is an
inequality again. This is how facts about different terms are combined, which no
domain of a single term can do.
-/

namespace Eremos

/-- `const + Σ coefficient * term`, with the terms in increasing order. -/
structure Linear where
  const : Int := 0
  terms : List (Nat × Int) := []
deriving Repr, Inhabited, BEq, DecidableEq, Hashable

namespace Linear

/-- The expression that is just the term `i`. -/
def term (i : Nat) : Linear := { terms := [(i, 1)] }

/-- Add the terms of two expressions, and leave out those that cancel. -/
def merge : List (Nat × Int) → List (Nat × Int) → List (Nat × Int)
  | [], bs => bs
  | as, [] => as
  | (i, a) :: as, (j, b) :: bs =>
    if i < j then (i, a) :: merge as ((j, b) :: bs)
    else if j < i then (j, b) :: merge ((i, a) :: as) bs
    else if a + b = 0 then merge as bs
    else (i, a + b) :: merge as bs

def add (x y : Linear) : Linear := ⟨x.const + y.const, merge x.terms y.terms⟩

def scale (k : Int) (x : Linear) : Linear :=
  if k = 0 then {} else ⟨k * x.const, x.terms.map fun (i, a) => (i, k * a)⟩

def sub (x y : Linear) : Linear := x.add (y.scale (-1))

/-- The same expression modulo `2 ^ w`, with coefficients from `-2 ^ (w - 1)` on. -/
def wrap (w : Nat) (x : Linear) : Linear :=
  let half : Int := (2 ^ (w - 1) : Nat)
  let small (a : Int) : Int := (a + half) % (2 ^ w : Nat) - half
  ⟨small x.const, (x.terms.map fun (i, a) => (i, small a)).filter (·.2 ≠ 0)⟩

/-- The greatest common divisor of the coefficients. -/
def divisor (x : Linear) : Nat := x.terms.foldl (fun g (_, a) => g.gcd a.natAbs) 0

/-- If `x ≥ 0`, then dividing by a common divisor of the coefficients and rounding the
constant down also gives something `≥ 0`, because the terms are integers. -/
def tighten (x : Linear) : Linear :=
  let g : Int := x.divisor
  if g ≤ 1 then x
  else if x.terms.all fun (_, a) => a % g == 0 then
    ⟨x.const / g, x.terms.map fun (i, a) => (i, a / g)⟩
  else x

end Linear

/-- An expression with more terms than this is treated as a term of its own. -/
def maxTerms : Nat := 1000

/-- The expression, or the term `i` if it is too long. -/
def Linear.orTerm (i : Nat) (x : Linear) : Linear :=
  if x.terms.length > maxTerms then .term i else x

/-- A node as an expression, given those of its arguments. -/
def Node.linear (get : Nat → Linear) (i : Nat) (n : Node) : Linear :=
  match n.op, n.args with
  | .int k, [] => { const := k }
  | .add, [a, b] => ((get a).add (get b)).orTerm i
  | .mul, [a, b] =>
    let (x, y) := (get a, get b)
    if x.terms.isEmpty then y.scale x.const
    else if y.terms.isEmpty then x.scale y.const
    else .term i
  | .word _ k, [] => { const := k }
  | .wordUnary .not w, [a] => ({ const := (2 ^ w - 1 : Nat) } : Linear).sub (get a)
  | .zeroExtend _, [a] | .wordToInt, [a] => get a
  | .concat w, [a, b] => (((get a).scale (2 ^ w : Nat)).add (get b)).orTerm i
  | _, _ => .term i

/-- Every node as an expression. -/
def Problem.linears (p : Problem) : Array Linear :=
  Nat.fold p.nodes.size (init := Array.mkEmpty p.nodes.size) fun i _ done =>
    done.push (p.nodes[i].linear (fun a => done.getD a (.term a)) i)

/-- A bit-vector as an expression that equals it modulo `2 ^ w` for its width `w`. For the
arguments, `get` gives such expressions, and `exact` gives those that are equal to them. -/
def Node.sum (exact get : Nat → Linear) (i : Nat) (n : Node) : Linear :=
  match n.op, n.args with
  | .wordUnary .not w, [a] => (({ const := -1 } : Linear).sub (get a)).wrap w
  | .wordUnary .neg w, [a] => ((get a).scale (-1)).wrap w
  | .wordBinary .add w, [a, b] => (((get a).add (get b)).wrap w).orTerm i
  | .wordBinary .mul w, [a, b] =>
    let (x, y) := (get a, get b)
    if x.terms.isEmpty then (y.scale x.const).wrap w
    else if y.terms.isEmpty then (x.scale y.const).wrap w
    else .term i
  | .wordBinary .shl w, [a, b] =>
    let y := exact b
    if !y.terms.isEmpty then .term i
    else if y.const < w then ((get a).scale (2 ^ y.const.toNat : Nat)).wrap w
    else {}
  | .concat w, [a, b] => (((get a).scale (2 ^ w : Nat)).add (exact b)).orTerm i
  | .extract h 0, [a] => (get a).wrap (h + 1)
  | .intToWord w, [a] => (exact a).wrap w
  | _, _ => exact i

/-- Every bit-vector as an expression modulo `2 ^ w`. -/
def Problem.sums (p : Problem) (linears : Array Linear) : Array Linear :=
  let exact (a : Nat) : Linear := linears.getD a (.term a)
  Nat.fold p.nodes.size (init := Array.mkEmpty p.nodes.size) fun i _ done =>
    done.push (p.nodes[i].sum exact (fun a => done.getD a (exact a)) i)

/-- Where an inequality comes from: the domain of a node, or what the node's operator
says about its arguments (`relation`). Both can give two of them: an upper and a lower
bound, or one for each argument. -/
structure Source where
  node : Nat
  relation : Bool
  upper : Bool
deriving Repr, Inhabited, BEq, DecidableEq, Hashable

/-- `x ≤ y` if `upper`, and `y ≤ x` if not, as an expression that is not negative. -/
def Linear.compare (upper : Bool) (x y : Linear) : Linear := if upper then y.sub x else x.sub y

/-- An inequality, as an expression that is not negative, if the domains imply it. -/
def inequality (p : Problem) (linears : Array Linear) (get : Nat → Dom) (s : Source) :
    Option Linear :=
  let linear (a : Nat) : Linear := linears.getD a (.term a)
  let i := s.node
  if s.relation then
    match p.nodes[i]? with
    | some ⟨.le, [a, b]⟩ =>
      if (get i).itv.isTrue then some ((linear b).sub (linear a))
      else if (get i).itv.isFalse then some (((linear a).sub (linear b)).add { const := -1 })
      else none
    | some ⟨.wordLt, [a, b]⟩ =>
      if (get i).itv.isTrue then some (((linear b).sub (linear a)).add { const := -1 })
      else if (get i).itv.isFalse then some ((linear a).sub (linear b))
      else none
    | some ⟨.eq, [a, b]⟩ =>
      if (get i).itv.isTrue then some (.compare s.upper (linear a) (linear b)) else none
    | some ⟨.ite, [c, a, b]⟩ =>
      if (get c).itv.isTrue then some (.compare s.upper (linear i) (linear a))
      else if (get c).itv.isFalse then some (.compare s.upper (linear i) (linear b))
      else none
    | some ⟨.div k, [a]⟩ =>
      let remainder := (linear a).sub ((linear i).scale k)
      some (if s.upper then ({ const := k.natAbs - 1 } : Linear).sub remainder else remainder)
    | some ⟨.wordBinary .and _, [a, b]⟩ => some ((linear (if s.upper then a else b)).sub (linear i))
    | some ⟨.wordBinary .or _, [a, b]⟩ => some ((linear i).sub (linear (if s.upper then a else b)))
    | some ⟨.wordBinary .urem _, [a, _]⟩ | some ⟨.wordBinary .lshr _, [a, _]⟩ =>
      if s.upper then some ((linear a).sub (linear i)) else none
    | _ => none
  else
    match s.upper, (get i).itv.lo, (get i).itv.hi with
    | true, _, some h => some ({ const := h : Linear }.sub (linear i))
    | false, some l, _ => some ((linear i).sub { const := l })
    | _, _, _ => none

/-- What `x ≥ 0` implies: a contradiction if there is no term and the constant is
negative, and a bound if there is one term. -/
def Linear.implied (get : Nat → Dom) (x : Linear) : List (Nat × Dom) :=
  match x.terms with
  | [] => if x.const < 0 then [(0, .empty)] else []
  | [(i, a)] =>
    match get i with
    | .num _ =>
      if 0 < a then [(i, .num (.atLeast (-(x.const / a))))]
      else if a < 0 then [(i, .num (.atMost (x.const / -a)))]
      else []
    | _ => []
  | _ => []

/-- Add inequalities with weights. -/
def combine (p : Problem) (linears : Array Linear) (get : Nat → Dom)
    (weights : List (Nat × Source)) : Linear :=
  weights.foldl (init := {}) fun sum (w, s) =>
    match inequality p linears get s with
    | some x => sum.add (x.tighten.scale w)
    | none => sum

end Eremos
