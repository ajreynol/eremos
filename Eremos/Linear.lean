import Eremos.Bits
import Eremos.Equality
import Eremos.Problem
import Eremos.Rational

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
  let half : Int := pow2 (w - 1)
  let least := -half
  let small (a : Int) : Int := if least ≤ a ∧ a < half then a else (a + half) % (pow2 w : Nat) - half
  ⟨small x.const, (x.terms.map fun (i, a) => (i, small a)).filter (·.2 ≠ 0)⟩

/-- The greatest common divisor of the coefficients. -/
def divisor (x : Linear) : Nat := x.terms.foldl (fun g (_, a) => Rational.gcd g a.natAbs) 0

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

/-- The number, if the node is a literal of a bit-vector. -/
def Node.word? : Option Node → Option Nat
  | some ⟨.word _ k, []⟩ => some k
  | _ => none

/-- The bits that a bit-vector can have, as a number, as far as that follows from how it is built.
`literal` has the values of arguments that are literals, and `mask` the bits of the arguments. -/
def Node.mask (literal mask : Nat → Option Nat) (n : Node) : Option Nat :=
  match n.op, n.args with
  | .word _ k, [] => some k
  | .zeroExtend _, [a] => mask a
  | .concat w, [a, b] => (mask a).map fun m => m <<< w ||| (mask b).getD (2 ^ w - 1)
  | .wordBinary .and _, [a, b] => match mask a, mask b with
    | some x, some y => some (x &&& y)
    | some x, none | none, some x => some x
    | none, none => none
  | .wordBinary .or _, [a, b] | .wordBinary .xor _, [a, b] | .ite, [_, a, b] =>
    match mask a, mask b with
    | some x, some y => some (x ||| y)
    | _, _ => none
  | .wordBinary .shl w, [a, b] => match mask a, literal b with
    -- A shift can be a huge number, whose power of two must not be computed.
    | some x, some k => if k < w then some ((x <<< k) % 2 ^ w) else none
    | _, _ => none
  | .wordBinary .lshr w, [a, b] => match mask a, literal b with
    | some x, some k => if k < w then some (x >>> k) else none
    | _, _ => none
  | .extract h l, [a] => (mask a).map fun m => (m >>> l) % 2 ^ (h + 1 - l)
  | _, _ => none

/-- Every node with the bits that it can have. -/
def Problem.masks (p : Problem) : Array (Option Nat) :=
  Nat.fold p.nodes.size (init := Array.mkEmpty p.nodes.size) fun i _ done =>
    done.push (p.nodes[i].mask (fun a => Node.word? p.nodes[a]?) (done.getD · none))

/-- A node as an expression, given those of its arguments. For arguments that are literals of
bit-vectors, `literal` has the values, and `mask` has the bits that arguments can have. If two of them
have none in common, then taking them together is an addition. -/
def Node.linear (literal mask : Nat → Option Nat) (get : Nat → Linear) (i : Nat) (n : Node) :
    Linear :=
  match n.op, n.args with
  | .wordBinary .or _, [a, b] | .wordBinary .xor _, [a, b] =>
    match mask a, mask b with
    | some x, some y => if x &&& y = 0 then ((get a).add (get b)).orTerm i else .term i
    | _, _ => .term i
  | .wordBinary .add w, [a, b] =>
    match mask a, mask b with
    | some x, some y => if x + y < 2 ^ w then ((get a).add (get b)).orTerm i else .term i
    | _, _ => .term i
  | .wordBinary .shl w, [a, b] =>
    match mask a, literal b with
    | some x, some k =>
      if k < w then if x * 2 ^ k < 2 ^ w then (get a).scale (2 ^ k : Nat) else .term i
      else .term i
    | _, _ => .term i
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
  let masks := p.masks
  Nat.fold p.nodes.size (init := Array.mkEmpty p.nodes.size) fun i _ done =>
    done.push (p.nodes[i].linear (fun a => Node.word? p.nodes[a]?) (masks.getD · none)
      (fun a => done.getD a (.term a)) i)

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

/-- Where an inequality comes from. It is the same one in every smaller cell, because the search
can find it in a larger one than the checker. So numbers from domains are given here. -/
inductive Source where
  /-- The domain of a node says that it is at most `k` if `upper`, and at least `k` if not. -/
  | bound (node : Nat) (k : Int) (upper : Bool)
  /-- What a node's operator says about its arguments. It can say two things: an upper and
  a lower bound, or one for each argument. -/
  | relation (node : Nat) (upper : Bool)
  /-- A product `x * y` with a bound `k` for `x` and a bound `m` for `y`, upper or lower
  ones. Then `x - k` and `y - m` each have a known sign, and so does their product. -/
  | corner (node : Nat) (k m : Int) (upper₁ upper₂ : Bool)
  /-- A product with one argument, the first if `first`, that has the value `k`. -/
  | multiple (node : Nat) (k : Int) (first upper : Bool)
  /-- The square of an integer, for which `(x - k) * (x - k - 1) ≥ 0`. -/
  | square (node : Nat) (k : Int)
  /-- `a ≤ b`, because the links say that these terms are equal. -/
  | equal (links : List Link) (a b : Nat)
  /-- `x * y ≥ 0` for what two other sources say, `x ≥ 0` and `y ≥ 0`. These cannot be of this
  kind. `nodes` has the products of terms that this needs. -/
  | times (s t : Source) (nodes : List Nat)
  /-- `0 ≥ 0`. -/
  | zero
  /-- `w * x + y ≥ 0` for what two other sources say, `x ≥ 0` and `y ≥ 0`. All numbers are integers,
  so `x` is rounded first, and so is this where it is used. In this way a sum can be a cut. -/
  | add (w : Nat) (s t : Source)
deriving Repr, Inhabited, BEq, DecidableEq, Hashable

/-- Every number in the interval is at most `k` if `upper`, and at least `k` if not. -/
def Itv.within (I : Itv) (k : Int) (upper : Bool) : Bool :=
  if upper then I.hi.any (· ≤ k) else I.lo.any (k ≤ ·)

/-- `x ≤ y` if `upper`, and `y ≤ x` if not, as an expression that is not negative. -/
def Linear.compare (upper : Bool) (x y : Linear) : Linear := if upper then y.sub x else x.sub y

/-- The product of two expressions, where `name` gives a term for the product of two terms. -/
def Linear.times (name : Nat → Nat → Option Nat) (x y : Linear) : Option Linear :=
  x.terms.foldr (init := some (y.scale x.const)) fun (i, a) sum => do
    let row ← y.terms.foldr (init := some ((Linear.term i).scale y.const)) fun (j, b) row => do
      return (← row).add ((Linear.term (← name i j)).scale b)
    return (← sum).add (row.scale a)

/-- The first of the nodes that is the product of two terms. -/
def productOf (p : Problem) (linears : Array Linear) (nodes : List Nat) (i j : Nat) : Option Nat :=
  nodes.find? fun n => match p.nodes[n]? with
    | some ⟨.mul, [a, b]⟩ =>
      let (x, y) := (linears.getD a (.term a), linears.getD b (.term b))
      (x = .term i ∧ y = .term j) ∨ (x = .term j ∧ y = .term i)
    | _ => false

/-- An inequality, as an expression that is not negative, if the domains imply it. This is for
every source that is not made of others. -/
def simpleInequality (p : Problem) (sorts : Array (Option Srt)) (linears : Array Linear)
    (get : Nat → Dom) (s : Source) : Option Linear :=
  let linear (a : Nat) : Linear := linears.getD a (.term a)
  match s with
  | .relation i upper =>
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
      if (get i).itv.isTrue then some (.compare upper (linear a) (linear b)) else none
    | some ⟨.ite, [c, a, b]⟩ =>
      if (get c).itv.isTrue then some (.compare upper (linear i) (linear a))
      else if (get c).itv.isFalse then some (.compare upper (linear i) (linear b))
      else none
    -- This matters if the sum is so long that it is a term of its own.
    | some ⟨.add, [a, b]⟩ => some (.compare upper (linear i) ((linear a).add (linear b)))
    | some ⟨.div k, [a]⟩ =>
      let remainder := (linear a).sub ((linear i).scale k)
      some (if upper then ({ const := k.natAbs - 1 } : Linear).sub remainder else remainder)
    | some ⟨.wordBinary .and _, [a, b]⟩ => some ((linear (if upper then a else b)).sub (linear i))
    | some ⟨.wordBinary .or _, [a, b]⟩ => some ((linear i).sub (linear (if upper then a else b)))
    | some ⟨.wordBinary .urem _, [a, _]⟩ | some ⟨.wordBinary .lshr _, [a, _]⟩ =>
      if upper then some ((linear a).sub (linear i)) else none
    | _ => none
  | .bound i k upper =>
    if (get i).itv.within k upper then some (.compare upper (linear i) { const := k }) else none
  | .corner i k m upper₁ upper₂ =>
    match p.nodes[i]? with
    | some ⟨.mul, [a, b]⟩ =>
      if (get a).itv.within k upper₁ && (get b).itv.within m upper₂ then
        -- (x - k) * (y - m) = x * y - (m * x + k * y - k * m)
        let rest := (((linear a).scale m).add ((linear b).scale k)).add { const := -(k * m) }
        some (.compare (upper₁ != upper₂) (linear i) rest)
      else none
    | _ => none
  | .multiple i k first upper =>
    match p.nodes[i]? with
    | some ⟨.mul, [a, b]⟩ =>
      let (x, y) := if first then (a, b) else (b, a)
      if (get x).itv.within k true && (get x).itv.within k false then
        some (.compare upper (linear i) ((linear y).scale k))
      else none
    | _ => none
  | .square i k =>
    match p.nodes[i]? with
    | some ⟨.mul, [a, b]⟩ =>
      if linear a = linear b then
        some ((linear i).sub (((linear a).scale (2 * k + 1)).add { const := -(k * (k + 1)) }))
      else none
    | _ => none
  | .equal ls a b =>
    if (links p sorts get ls).same a b then some ((linear b).sub (linear a)) else none
  | .zero => some {}
  | .times .. | .add .. => none

/-- An inequality, as an expression that is not negative, if the domains imply it. -/
def inequality (p : Problem) (sorts : Array (Option Srt)) (linears : Array Linear)
    (get : Nat → Dom) : Source → Option Linear
  | .times s t nodes => do
    let x ← simpleInequality p sorts linears get s
    let y ← simpleInequality p sorts linears get t
    x.times (productOf p linears nodes) y
  | .add w s t => do
    let x ← inequality p sorts linears get s
    let y ← inequality p sorts linears get t
    return (x.tighten.scale w).add y
  | s => simpleInequality p sorts linears get s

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
def combine (p : Problem) (sorts : Array (Option Srt)) (linears : Array Linear) (get : Nat → Dom)
    (weights : List (Nat × Source)) : Linear :=
  weights.foldl (init := {}) fun sum (w, s) =>
    match inequality p sorts linears get s with
    | some x => sum.add (x.tighten.scale w)
    | none => sum

end Eremos
