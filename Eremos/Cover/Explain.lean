import Eremos.Cover.ExplainText
import Eremos.Cover.Lines

/-!
# From a refutation to a proof

The checker accepts a refutation by computing domains. This goes through the same steps and writes down
why each fact holds, as lines of a `Proof`. The kinds of steps map to the rules of Skepe like this:

* A learned cover: assume the opposite of each member, derive a contradiction, and close the assumptions
  that it used.
* A cover as a reason: `exclude`, with a fact for each member that is ruled out.
* The rule for a node: a rule for its operator.
* Linear arithmetic: `linear`, with a premise for each source.
* Equations: `chain` for a path between two terms, and `cong` for each congruence on it.

A fact is found by the domain that a step computes, so nothing here has to know how a rule for domains
works. What it cannot explain gets a line with the rule `todo`. All functions here are only about what is
printed: the answer does not depend on them, and nothing is proven about them.
-/

namespace Eremos.Cover.Explain

open Proof (Fact Says Arg Line)

/-! ## The rules for nodes -/

/-- Conjunctions, if `v`, and disjunctions. -/
def explainJunction (v : Bool) (i a b : Nat) (f : Fact) : M Nat := do
  let .holds t w := f | failure
  let below (x k y : Nat) : M Nat := do
    if t != x then failure
    if w == v then say "part" f [← need (.holds i v)] [.number k]
    else selecting f (← need (.holds i !v)) [← need (.holds y v)]
  if t == i then
    if w == v then say "join" f [← need (.holds a v), ← need (.holds b v)] [.fact f]
    else
      let member ← firstOf [need (.holds a !v), need (.holds b !v)]
      say "include" f [member] [.fact f]
  else firstOf [below a 0 b, below b 1 a]

def explainEquation (i a b : Nat) (f : Fact) : M Nat := do
  if f.term == i then
    if f == .holds i true then
      if a == b then return ← say "chain" f [] [.fact f]
      let (_, first) ← pinned a
      let (_, second) ← pinned b
      connect (first ++ second) a b
    else apart i a b
  else
    let other := if f.term == a then b else a
    let differ : M Nat := do
      let .holds _ v := f | failure
      say "differ" f [← need (.holds i false), ← need (.holds other !v)] [.fact f]
    firstOf [do transfer (← need (.holds i true)) f other, differ, notEqual i a b f]

def explainChoice (i c a b : Nat) (f : Fact) : M Nat := do
  let along (value : Bool) (from_ to : Nat) : M Nat := do
    if f.term != to then failure
    let (_, line) ← branch i value
    transfer line f from_
  let either : M Nat := do
    if f.term != i then failure
    say "either" f [← need (f.on a), ← need (f.on b)] [.term i, .fact f]
  let condition : M Nat := do
    let .holds t v := f | failure
    if t != c then failure
    -- The other branch cannot be what the node is.
    let x := if v then b else a
    let e ← mkEq i x
    let no ← apart e i x
    refuting f fun start => do
      let line ← say (if v then "branch_false" else "branch_true") (.holds e true) [start] [.fact (.holds e true)]
      sayFalse "clash" [line, no]
  firstOf [along true a i, along false b i, along true i a, along false i b, either, condition]

/-- The number that bounds a term on one side, and whether the term is known to be different from it. -/
def endOf (t : Nat) (upper : Bool) : M (Rat × Bool) := do
  if ← isLiteral t then
    let some q := (← sumOf t).const? | failure
    return (q, false)
  let ends := (← factsAt (← canonical (.least t 0)).term).filterMap fun (f, _) => match f, upper with
    | .least _ n, false | .most _ n, true => some ((n : Rat), false)
    | .above _ l, false | .below _ l, true => some (l.value, l.strict)
    | _, _ => none
  match ends, ← wordOf t with
  | q :: _, _ => return q
  | [], some (_, w) => return (if upper then (2 ^ w - 1 : Nat) else 0, false)
  | [], none => failure

/-- Say a fact about a product or one of its arguments: bounds of the arguments give bounds of the product, and
with the opposite of the fact these are a contradiction. Between the bounds, `(x - k) * (y - m)` has a known sign
if each of the numbers is the bound on one side. Sometimes it takes two of these with weights. -/
def boundProduct (i a b : Nat) (f : Fact) : M Nat := do
  let real := (← sortOf i) == some .real
  let within (t : Nat) (q : Rat) (upper strict : Bool) : Fact :=
    if real then if upper then .below t ⟨q, strict⟩ else .above t ⟨q, strict⟩
    else if upper then .most t q.floor else .least t q.floor
  let literal (q : Rat) : M Nat := mkNode (if real then .real q else .int q.floor) []
  let (sumOp, productOp, leOp) : Op × Op × Op := if real then (.realAdd, .realMul, .realLe) else (.add, .mul, .le)
  -- A line that bounds the product by `m * a + k * b - k * m`, and its weight.
  let corner (u v : Bool) : M (Weights × Rat × Rat) := do
    let ((k, isStrict), (m, isStrict')) := (← endOf a u, ← endOf b v)
    let strict := isStrict && isStrict'
    let first ← need (within a k u strict)
    let second ← need (within b m v strict)
    let sum ← mkNode sumOp [← mkNode productOp [← literal m, a], ← mkNode productOp [← literal k, b]]
    let sum ← mkNode sumOp [sum, ← literal (-(k * m))]
    let c ← mkNode leOp (if (u == v) != strict then [sum, i] else [i, sum])
    let line ← say "corner" (.holds c !strict) [first, second] [.term a, .term b]
    return ([(line, ← scaleOf (subtract (← sumOf sum) (← sumOf i)))], m, k)
  let times (w : Rat) (all : Weights) : Weights := all.map fun (i, v) => (i, w * v)
  -- `upper` if the product is known to be at most something, which is too little.
  let contradict (upper : Bool) : M Nat := do
    let known ← bound i upper
    let sign : Rat := if upper then 1 else -1
    let try_ (all : List (Rat × Weights × Rat × Rat)) : M Nat := do
      let x := all.foldl (fun x (w, _, m, _) => x + sign * w * m) 0
      let y := all.foldl (fun y (w, _, _, k) => y + sign * w * k) 0
      let part (t : Nat) (c : Rat) : M Weights := do
        if c == 0 then return []
        bound t (c < 0) (if c < 0 then -c else c)
      sumFalse (all.flatMap (fun (w, line, _) => times w line) ++
        times (all.foldl (· + ·.1) 0) known ++ (← part a x) ++ (← part b y))
    let one (v : Bool) := corner v (v == upper)
    let both (weights : Rat × Rat → Rat × Rat → Rat × Rat) : M Nat := do
      let (first, m, k) ← corner false (!upper)
      let (second, m', k') ← corner true upper
      let (v, w) := weights (m, k) (m', k')
      let (v, w) := if v < 0 || w < 0 then (-v, -w) else (v, w)
      if v < 0 || w < 0 then failure
      try_ [(v, first, m, k), (w, second, m', k')]
    firstOf [do let c ← one false; try_ [(1, c)], do let c ← one true; try_ [(1, c)],
      both fun (m, _) (m', _) => (m', -m), both fun (_, k) (_, k') => (k', -k)]
  refuting f fun start => supposing f.opposite start (contradict true <|> contradict false)

/-- Take a line as known until the end of this step. -/
def assume (f : Fact) (line : Nat) : M Unit :=
  modify fun s => { s with assumed := s.assumed.insert f.term ((f, line) :: s.assumed.getD f.term []) }

/-- Say a fact about term `i` or an argument of it by what `explain` knows of another term `j`. For that, `move` says
a fact about one of these if there is a line for the same fact about the other one. -/
def through (i j : Nat) (f : Fact) (move : Fact → Nat → M Nat) (explain : Fact → M Nat) : M Nat := do
  if f.term == i then return ← move f (← explain (f.on j))
  let before := (← get).assumed
  for (g, line) in (← factsAt i).reverse do assume (g.on j) (← move (g.on j) line)
  let line ← explain f
  modify fun s => { s with assumed := before }
  return line

/-- A bound that follows from others by the meaning of an operator on numbers. -/
partial def explainArithmetic (i : Nat) (n₀ : Node) (f : Fact) : M Nat := do
  let t := f.term
  let isUpper := f matches .most .. | .below ..
  match n₀ with
  | ⟨.le, [a, b]⟩ | ⟨.realLe, [a, b]⟩ | ⟨.wordLt, [a, b]⟩ =>
    match f with
    | .holds _ true => linear f ((← bound a true) ++ (← bound b false))
    | .holds _ false => linear f ((← bound a false) ++ (← bound b true))
    | _ =>
      let options := [(a, b, true), (b, a, false)].map fun (x, y, upper) => do
        if t != x || isUpper != upper then failure
        linear f ((← compared i true) ++ (← bound y upper))
      let others := [(a, b, false), (b, a, true)].map fun (x, y, upper) => do
        if t != x || isUpper != upper then failure
        linear f ((← compared i false) ++ (← bound y upper))
      firstOf (options ++ others)
  | ⟨.add, [a, b]⟩ | ⟨.realAdd, [a, b]⟩ =>
    if t == i then linear f ((← bound a isUpper) ++ (← bound b isUpper))
    else firstOf <| [(a, b), (b, a)].map fun (x, y) => do
      if t != x then failure
      linear f ((← bound i isUpper) ++ (← bound y !isUpper))
  | ⟨.mul, [a, b]⟩ | ⟨.realMul, [a, b]⟩ =>
    let square : M Nat := do
      if t != i then failure
      unless (← sumOf a) == (← sumOf b) do failure
      let low ← zero
      unless low.implies f do failure
      say "weaken" f [← say "square_low" low [] [.term a, .term b]] [.fact f]
    let byNumber (x y : Nat) (first : Bool) : M Nat := do
      let (n, _) ← pinned x
      let k : Rat ← match ← node n with
        | some ⟨.int k, _⟩ => pure (k : Rat)
        | some ⟨.real q, _⟩ => pure q
        | _ => failure
      let size := if k < 0 then -k else k
      let equation ← multiple i n₀.op a b n first
      let sign : Rat := if isUpper then -1 else 1
      if t == i then
        -- An equation of the product and `k * y` counts as the second minus the first.
        let rest ← if k == 0 then pure [] else bound y (isUpper == (0 < k)) size
        linear f (rest ++ (equation.map (·, -sign)).toList)
      else
        if t != y || k == 0 then failure
        linear f ((← bound i (isUpper == (0 < k))) ++ (equation.map (·, if k < 0 then -sign else sign)).toList)
    firstOf [byNumber a b true, byNumber b a false, boundProduct i a b f, square]
  | ⟨.div k, [a]⟩ =>
    if k == 0 then failure
    let line (upper : Bool) : M Weights := do
      return [(← divided i a k upper, ← scaleOf (subtract (← sumOf a) ((← sumOf i).scale k)))]
    let size : Rat := k.natAbs
    if t == i then linear f ((← line (isUpper != (0 < k))) ++ (← bound a (isUpper == (0 < k))))
    else linear f ((← line isUpper) ++ (← bound i (isUpper == (0 < k)) size))
  | ⟨.toReal, [a]⟩ => linear f (← bound (if t == i then a else i) isUpper)
  | ⟨.floor, [a]⟩ =>
    if t == i then linear f ((← rounded i a isUpper) ++ (← bound a isUpper))
    else linear f ((← rounded i a !isUpper) ++ (← bound i isUpper))
  | ⟨.realDiv, [a, b]⟩ =>
    let (n, _) ← pinned b
    let (_, _, line) ← quotient i a b n
    let some k := (← sumOf n).const? | failure
    let size := if k < 0 then -k else k
    if t == i then
      linear f ((line, if isUpper then -1 / k else 1 / k) :: (← bound a (isUpper == (0 < k)) (1 / size)))
    else linear f ((line, if isUpper then 1 else -1) :: (← bound i (isUpper == (0 < k)) size))
  | ⟨.mod k, [a]⟩ =>
    -- Nothing is known about a division by zero.
    if t != i || k == 0 then failure
    let d ← mkNode (.div k) [a]
    let same ← say "mod_div" (.holds (← mkEq i (← remainder a d k)) true) [] [.term i]
    let equation : Weights := [(same, if isUpper then 1 else -1)]
    let line (upper : Bool) : M Weights := do
      return [(← divided d a k upper, ← scaleOf (subtract (← sumOf a) ((← sumOf d).scale k)))]
    -- Either it is about the remainder alone, or all numbers of the domain have the same quotient.
    let known : M Nat := do
      let upper := isUpper == (0 < k)
      let q := (← endOf a !isUpper).1.floor / k
      let quotient ← linear (if upper then .least d q else .most d q)
        ((← line (upper == (0 < k))) ++ (← bound a !isUpper))
      linear f (equation ++ (← bound a isUpper) ++ [(quotient, (k.natAbs : Rat))])
    firstOf [do linear f (equation ++ (← line isUpper)), known]
  | ⟨.quotient, [a, b]⟩ => byLiteral a b .div <|> do
    let q ← if t == i then valueOf f else failure
    let (m, n, positive) ← divisor b
    if isUpper then
      let h := (← endOf a true).1.floor
      unless 0 ≤ h && h / m ≤ q do failure
      say "quotient_most" f [positive, ← need (.most a h)] [.fact f]
    else
      let l := (← endOf a false).1.floor
      unless 0 ≤ l do failure
      let least ← need (.least a l)
      if q ≤ 0 then return ← say "quotient_least" f [positive, least] [.fact f]
      let n ← n
      unless q ≤ l / n do failure
      say "quotient_between" f [positive, ← need (.most b n), least] [.fact f]
  | ⟨.remainder, [a, b]⟩ => byLiteral a b .mod <|> do
    unless t == i && isUpper do failure
    let (_, _, positive) ← divisor b
    let (l, h) := ((← endOf a false).1.floor, (← endOf a true).1.floor)
    unless 0 ≤ l && h ≤ (← valueOf f) do failure
    say "remainder_most" f [positive, ← need (.least a l), ← need (.most a h)] [.fact f]
  | _ => failure
where
  valueOf : Fact → M Int
    | .least _ q | .most _ q => return q
    | _ => failure
  /-- The bounds of a positive divisor, and a line that says that it is one. -/
  divisor (b : Nat) : M (Int × M Int × Nat) := do
    let m := (← endOf b false).1.floor
    unless 0 < m do failure
    return (m, return (← endOf b true).1.floor, ← need (.least b m))
  /-- The term is not negative. -/
  zero : M Fact := do
    return if (← sortOf i) == some .real then .above i ⟨0, false⟩ else .least i 0
  /-- What is known of the operator for dividing by a literal, if the divisor is known. -/
  byLiteral (a b : Nat) (op : Int → Op) : M Nat := do
    let (n, edges) ← pinned b
    let some ⟨.int k, _⟩ ← node n | failure
    let j ← mkNode (op k) [a]
    let e ← mkEq i j
    -- The rule takes one equation for the divisor, and there can be a path of several.
    let premises ← if edges.isEmpty then pure [] else (do return [← connect edges b n])
    let same ← say (if edges.isEmpty then "chain" else "cong") (.holds e true) premises [.fact (.holds e true)]
    through i j f (transferLine same) (explainArithmetic j ⟨op k, [a]⟩)
  rounded (i a : Nat) (upper : Bool) : M Weights := do
    let line ← floorBound i a upper
    return [(line, 1)]
  remainder (a d : Nat) (k : Int) : M Nat := do
    mkNode .add [a, ← mkNode .mul [← mkNode (.int (-k)) [], d]]

/-- For a fact about the number of a bit-vector: a line that says that the number is `terms` plus a constant, and
the terms, each with its coefficient. The rule compares both modulo `2 ^ w`, and needs bounds. -/
def wordNumber (t w : Nat) (const : Int) (terms : List (Nat × Int)) (f : Fact) : M Nat := do
  let words := (← get).words
  let flat := terms.foldl (init := ({ const } : Linear)) fun x (a, k) => x.add ((words.getD a (.term a)).scale k)
  unless (← wordModulo ((words.getD t (.term t)).sub flat) w) == {} do failure
  -- The ends of the sum, as an integer.
  let mut ends : Rat × Rat := (const, const)
  for (a, k) in terms do
    let (low, high) := ((← endOf a false).1, (← endOf a true).1)
    ends := if 0 ≤ k then (ends.1 + low * k, ends.2 + high * k) else (ends.1 + high * k, ends.2 + low * k)
  let size : Int := (2 ^ w : Nat)
  let period := ends.1.floor / size
  unless ends.2.floor / size == period do failure
  let mut sum : Linear := { const := const - period * size }
  for (a, k) in terms do
    match ← node a with
    | some ⟨.word _ n, _⟩ => sum := { sum with const := sum.const + n * k }
    | _ => sum := sum.add ((Linear.term a).scale k)
  if sum.terms.isEmpty then failure
  let e ← ofLinear sum
  let side (upper : Bool) : M Weights := terms.flatMapM fun (a, k) => bound a (upper == (0 ≤ k)) k.natAbs
  let premises := [← linear (.least e 0) (← side false), ← linear (.most e (size - 1)) (← side true)]
  let equation := Fact.holds (← mkEq (← mkNode .wordToInt [t]) e) true
  let same ← say "word_number" equation premises [.fact equation]
  let isUpper := f matches .most ..
  linear f ((same, if isUpper then 1 else -1) :: (← side isUpper))

/-- The number of an operator on bit-vectors as a term about the numbers of its arguments, if it is a quotient or a
remainder of one, or a sum. This is what the program `$number_sum` of the signature says. -/
def numberOf (n : Node) : M Nat := do
  let number (a : Nat) : M Nat := mkNode .wordToInt [a]
  let literal (b : Nat) : M Nat := do
    let some ⟨.word _ k, _⟩ ← node b | failure
    return k
  let divided (a k : Nat) : M Nat := do
    if k == 0 then number a else mkNode (.div (2 ^ k : Nat)) [← number a]
  match n with
  | ⟨.concat w, [a, b]⟩ => mkNode .add [← mkNode .mul [← mkNode (.int (2 ^ w : Nat)) [], ← number a], ← number b]
  | ⟨.extract h l, [a]⟩ =>
    let some (.word w) ← sortOf a | failure
    if h + 1 == w then divided a l else mkNode (.mod (2 ^ (h + 1 - l) : Nat)) [← divided a l]
  | ⟨.zeroExtend _, [a]⟩ => number a
  | ⟨.intToWord w, [a]⟩ => mkNode (.mod (2 ^ w : Nat)) [a]
  | ⟨.wordBinary .lshr w, [a, b]⟩ =>
    let k ← literal b
    if w ≤ k then mkNode (.int 0) [] else divided a k
  | ⟨.wordBinary .udiv _, [a, b]⟩ =>
    let k ← literal b
    if k == 0 then failure
    mkNode (.div k) [← number a]
  | ⟨.wordBinary .urem _, [a, b]⟩ =>
    let k ← literal b
    if k == 0 then failure
    mkNode (.mod k) [← number a]
  | _ => failure

/-- Say a fact about the number of a bit-vector, because of what an operator does with numbers. -/
partial def explainNumber (i : Nat) (n : Node) (f : Fact) : M Nat := do
  let t := f.term
  let isUpper := f matches .most ..
  unless f matches .least .. | .most .. do failure
  let some (.word w) ← sortOf t | failure
  let number (a : Nat) : M (Option Int) := return match ← node a with
    | some ⟨.word _ k, _⟩ => some (k : Int)
    | _ => none
  -- A side of a comparison that holds whatever the terms are.
  let atMost (a b : Nat) : M Nat := do
    unless t == (if isUpper then a else b) do failure
    let le := Fact.holds (← mkNode .le [← mkNode .wordToInt [a], ← mkNode .wordToInt [b]]) true
    linear f ((← say "word_order" le [] [.fact le], 1) :: (← bound (if isUpper then b else a) isUpper))
  let multiple (a : Nat) (k : Nat) : M Nat := do
    if t == i then wordNumber t w 0 [(a, k)] f
    else
      let v := inverse w k
      unless t == a && k * v % 2 ^ w == 1 % 2 ^ w do failure
      wordNumber t w 0 [(i, v)] f
  let sums : M Nat := match n with
    | ⟨.wordUnary .not _, [a]⟩ => wordNumber t w (-1) [(if t == i then a else i, -1)] f
    | ⟨.wordUnary .neg _, [a]⟩ => wordNumber t w 0 [(if t == i then a else i, -1)] f
    | ⟨.wordBinary .add _, [a, b]⟩ =>
      if t == i then wordNumber t w 0 [(a, 1), (b, 1)] f
      else wordNumber t w 0 [(i, 1), (if t == a then b else a, -1)] f
    | ⟨.wordBinary .mul _, [a, b]⟩ => do
      match ← number a, ← number b with
      | some k, _ => multiple b k.toNat
      | _, some k => multiple a k.toNat
      | _, _ => failure
    | ⟨.wordBinary .shl _, [a, b]⟩ => do
      let some k ← number b | failure
      if w ≤ k.toNat then failure
      multiple a (2 ^ k.toNat)
    | _ => failure
  let orders : M Nat := match n with
    | ⟨.wordBinary .and _, [a, b]⟩ => firstOf [atMost i a, atMost i b]
    | ⟨.wordBinary .or _, [a, b]⟩ => firstOf [atMost a i, atMost b i]
    | ⟨.wordBinary .urem _, [a, _]⟩ | ⟨.wordBinary .lshr _, [a, _]⟩ => atMost i a
    | _ => failure
  -- Nothing is left of the arguments, as after a shift by the width.
  let constant : M Nat := do
    let sum ← wordModulo ((← get).words.getD i (.term i)) w
    unless t == i && sum.terms.isEmpty do failure
    let k ← mkNode (.word w (sum.const % (2 ^ w : Nat)).toNat) []
    let equation := Fact.holds (← mkEq i k) true
    transfer (← say "same_word" equation [] [.fact equation]) f k
  let byNumber : M Nat := do
    let j ← numberOf n
    let equation := Fact.holds (← mkEq (← mkNode .wordToInt [i]) j) true
    let same ← say "operator_number" equation [] [.fact equation]
    let sign : Rat := if (t == i) == isUpper then 1 else -1
    if ← isLiteral j then return ← linear f [(same, sign)]
    match n.op, n.args with
    | .zeroExtend _, [a] => linear f ((same, sign) :: (← bound (if t == i then a else i) isUpper))
    | .concat k, [a, b] =>
      let size : Rat := (2 ^ k : Nat)
      if t == i then linear f ((same, sign) :: (← bound a isUpper size) ++ (← bound b isUpper))
      else if t == a then linear f ((same, sign) :: (← bound i isUpper) ++ (← bound b !isUpper))
      else linear f ((same, sign) :: (← bound i isUpper) ++ (← bound a (!isUpper) size))
    | _, _ =>
      let some m ← node j | failure
      if let ⟨.wordToInt, [a]⟩ := m then
        return ← linear f ((same, sign) :: (← bound (if t == i then a else i) isUpper))
      -- What is known of a quotient of which this is the remainder.
      if let ⟨.mod _, [d]⟩ := m then
        if let some ⟨.div k, [a]⟩ ← node d then
          for upper in [false, true] do
            let q := (← endOf a upper).1.floor / k
            let g := if upper then Fact.most d q else .least d q
            assume g (← explainArithmetic d ⟨.div k, [a]⟩ g)
      through i j f (fun g line => linear g [(same, 1), (line, 1)] <|> linear g [(same, -1), (line, 1)])
        (explainArithmetic j m)
  -- A quotient or a remainder, if the divisor is not zero.
  let byQuotient : M Nat := do
    let (op, a, b) ← match n with
      | ⟨.wordBinary .udiv _, [a, b]⟩ => pure (Op.quotient, a, b)
      | ⟨.wordBinary .urem _, [a, b]⟩ => pure (Op.remainder, a, b)
      | _ => failure
    let k := (← endOf b false).1.floor
    unless 0 < k do failure
    let args := [← mkNode .wordToInt [a], ← mkNode .wordToInt [b]]
    let j ← mkNode op args
    let equation := Fact.holds (← mkEq (← mkNode .wordToInt [i]) j) true
    let same ← say "number_of_quotient" equation [← need (.least b k)] [.fact equation]
    through i j f (fun g line => linear g [(same, 1), (line, 1)] <|> linear g [(same, -1), (line, 1)])
      (explainArithmetic j ⟨op, args⟩)
  -- A product that is less than two to the power of the width.
  let byProduct : M Nat := do
    let ⟨.wordBinary .mul _, [a, b]⟩ := n | failure
    let (h, k) := ((← endOf a true).1.floor, (← endOf b true).1.floor)
    unless h * k < (2 ^ w : Nat) do failure
    let args := [← mkNode .wordToInt [a], ← mkNode .wordToInt [b]]
    let j ← mkNode .mul args
    let equation := Fact.holds (← mkEq (← mkNode .wordToInt [i]) j) true
    let same ← say "number_of_product" equation [← need (.most a h), ← need (.most b k)] [.fact equation]
    through i j f (fun g line => linear g [(same, 1), (line, 1)] <|> linear g [(same, -1), (line, 1)])
      (explainArithmetic j ⟨.mul, args⟩)
  firstOf [constant, sums, orders, byNumber, byQuotient, byProduct]

/-! ### Bits -/

/-- What is known of a bit, and the lines that say so. -/
abbrev KnownBit := Option Bool × List Nat

namespace KnownBit

def not (x : KnownBit) : KnownBit := (x.1.map (!·), x.2)

def and : KnownBit → KnownBit → KnownBit
  | (some false, l), _ | _, (some false, l) => (some false, l)
  | (some true, l), (some true, m) => (some true, l ++ m)
  | _, _ => (none, [])

def xor : KnownBit → KnownBit → KnownBit
  | (some x, l), (some y, m) => (some (x != y), l ++ m)
  | _, _ => (none, [])

/-- The value that two of three have. -/
def most (x y z : KnownBit) : KnownBit :=
  let both (x y : KnownBit) : Option KnownBit := if x.1.isSome && x.1 == y.1 then some (x.1, x.2 ++ y.2) else none
  (both x y <|> both x z <|> both y z).getD (none, [])

end KnownBit

def bitOf (t k : Nat) : M KnownBit := do
  if let some ⟨.word _ n, _⟩ ← node t then return (some (n.testBit k), [])
  let known (b : Bool) : M KnownBit := attempt do return (some b, [← need (.bit t k b)])
  let ofConstant : M KnownBit := attempt do
    let (c, edges) ← constant t
    let some ⟨.word _ n, _⟩ ← node c | failure
    return (some (n.testBit k), [← transferBit (← connect edges t c) t c k (n.testBit k)])
  known true <|> known false <|> ofConstant <|> return (none, [])
where
  transferBit (equation t c k : Nat) (b : Bool) : M Nat := do
    let source ← need (.bit c k b)
    say "move" (.bit t k b) [equation, source] [.fact (.bit t k b)]

/-- What the rule `bit_of_product` says of a bit of a product. -/
def productBit (a b k : Nat) : M (Bool × List Nat) := do
  let low (t : Nat) : M (Nat × Nat × List Nat) := do
    let mut (count, number, lines) := (0, 0, [])
    for j in List.range (k + 1) do
      if count == j then
        let (v, more) ← bitOf t j
        if let some v := v then
          count := j + 1
          number := number + if v then 2 ^ j else 0
          lines := lines ++ more
    return (count, number, lines)
  let ((i, x, first), (j, y, second)) := (← low a, ← low b)
  unless k < i + Bits.trailing j y && k < j + Bits.trailing i x do failure
  return ((x * y).testBit k, first ++ second)

/-- What the program `$operator_bit` of the signature says of a bit of an operator. -/
def operatorBit (n : Node) (k : Nat) : M KnownBit := do
  let no : KnownBit := (some false, [])
  let shift (b : Nat) : M Nat := do
    let some ⟨.word _ s, _⟩ ← node b | failure
    return s
  match n with
  | ⟨.wordUnary .not _, [a]⟩ => return (← bitOf a k).not
  | ⟨.wordUnary .neg _, [a]⟩ =>
    let mut carry : KnownBit := (some true, [])
    for j in List.range k do carry := (← bitOf a j).not.and carry
    return (← bitOf a k).not.xor carry
  | ⟨.wordBinary .and _, [a, b]⟩ => return (← bitOf a k).and (← bitOf b k)
  | ⟨.wordBinary .or _, [a, b]⟩ => return ((← bitOf a k).not.and (← bitOf b k).not).not
  | ⟨.wordBinary .xor _, [a, b]⟩ => return (← bitOf a k).xor (← bitOf b k)
  | ⟨.wordBinary .add _, [a, b]⟩ =>
    let mut carry := no
    for j in List.range k do carry := (← bitOf a j).most (← bitOf b j) carry
    return ((← bitOf a k).xor (← bitOf b k)).xor carry
  | ⟨.concat w, [a, b]⟩ => if k < w then bitOf b k else bitOf a (k - w)
  | ⟨.extract _ l, [a]⟩ => bitOf a (k + l)
  | ⟨.zeroExtend _, [a]⟩ =>
    let some (.word w) ← sortOf a | failure
    if k < w then bitOf a k else return no
  | ⟨.signExtend w _, [a]⟩ => bitOf a (min k (w - 1))
  | ⟨.wordBinary .shl _, [a, b]⟩ =>
    let s ← shift b
    if k < s then return no else bitOf a (k - s)
  | ⟨.wordBinary .lshr w, [a, b]⟩ =>
    let s ← shift b
    if k + s < w then bitOf a (k + s) else return no
  | ⟨.wordBinary .udiv w, [a, b]⟩ =>
    let some s := exponent? (← shift b) | failure
    if k + s < w then bitOf a (k + s) else return no
  | ⟨.wordBinary .urem _, [a, b]⟩ =>
    let some s := exponent? (← shift b) | failure
    if k < s then bitOf a k else return no
  | _ => failure

/-- The bits of an operator that can say something about bit `k` of an argument. -/
def bitsAbove (n : Node) (t k : Nat) : M (List Nat) := do
  let shift (b : Nat) : M Nat := do
    let some ⟨.word _ s, _⟩ ← node b | failure
    return s
  match n with
  | ⟨.concat w, [a, b]⟩ => return (if t == a then [k + w] else []) ++ (if t == b then [k] else [])
  | ⟨.extract h l, _⟩ => return if l ≤ k && k ≤ h then [k - l] else []
  | ⟨.signExtend w more, _⟩ => return if k + 1 == w then (List.range (more + 1)).map (k + ·) else [k]
  | ⟨.wordBinary .shl w, [_, b]⟩ =>
    let s ← shift b
    return if k + s < w then [k + s] else []
  | ⟨.wordBinary .lshr _, [_, b]⟩ =>
    let s ← shift b
    return if s ≤ k then [k - s] else []
  | ⟨.wordBinary .udiv _, [_, b]⟩ =>
    let some s := exponent? (← shift b) | failure
    return if s ≤ k then [k - s] else []
  | _ => return [k]

/-- Say what bit `k` of `x` is because of bits of `y` and of the sum `i` of both: `x` is `~(~i + y)`. -/
def differenceBit (i x y w k : Nat) (b : Bool) : M Nat := attempt do
  let before := (← get).assumed
  let inverse ← mkNode (.wordUnary .not w) [i]
  let sum := Node.mk (.wordBinary .add w) [inverse, y]
  let s ← mkNode sum.op sum.args
  let result ← mkNode (.wordUnary .not w) [s]
  let same ← sameWord x result
  for j in List.range (k + 1) do
    if let (some v, lines) ← bitOf i j then
      let g := Fact.bit inverse j !v
      assume g (← say "bit" g lines [.fact g])
  let (some v, lines) ← operatorBit sum k | failure
  unless v != b do failure
  let (g, h) := (Fact.bit s k v, Fact.bit result k b)
  let line ← say "bit" h [← say "bit" g lines.eraseDups [.fact g]] [.fact h]
  modify fun s => { s with assumed := before }
  transferLine same (.bit x k b) line

/-- Say a fact because of the lowest or highest number that a bit-vector can be: a bit has a value if all numbers
with the other one are too large or too small, and so on for the lower bits. -/
def byOrder (f : Fact) : M Nat := attempt do
  let some (.word w) ← sortOf f.term | failure
  let t := f.term
  let before := (← get).assumed
  let known (b : Bool) (k : Nat) : M Bool := return (← (some <$> attempt (need (.bit t k b))) <|> return none).isSome
  let bounds := (← factsAt t).map (·.1)
  let low : Int := (bounds.findSome? fun | .least _ n => some n | _ => none).getD 0
  let high : Int := (bounds.findSome? fun | .most _ n => some n | _ => none).getD (2 ^ w - 1 : Nat)
  let mut goes := true
  for k in (List.range w).reverse do
    if goes then
      unless (← known true k) || (← known false k) do
        let decide (b : Bool) : M Nat := refuting (.bit t k b) fun start => supposing (.bit t k !b) start do
          if b then sayFalse "clash" [← need (.most t (low - 1)), ← need (.least t low)]
          else sayFalse "clash" [← need (.least t (high + 1)), ← need (.most t high)]
        let one (b : Bool) : M (Option (Bool × Nat)) := attempt (return some (b, ← decide b))
        let found ← one true <|> one false <|> return none
        match found with
        | some (b, line) => assume (.bit t k b) line
        | none => goes := false
  let line ← need f
  modify fun s => { s with assumed := before }
  return line

/-- Whether a number from `low` to `high` has some bits: those of `least` are one, those of `open_` can be either, and
the others are zero. The bits of `open_` are in descending order. -/
partial def isPossible (low high : Int) (least : Int) (open_ : List Nat) : Bool :=
  let most := open_.foldl (fun (sum : Int) k => sum + (2 ^ k : Nat)) least
  if most < low || high < least then false
  else if low ≤ least then true
  else match open_ with
    | [] => false
    | k :: rest => isPossible low high (least + (2 ^ k : Nat)) rest || isPossible low high least rest

/-- Say a contradiction because no number between the bounds of bit-vector `t` has its known bits. The highest bit
that is not known is tried with both values. -/
partial def noNumber (t w : Nat) : M Nat := do
  let known := (← factsAt t).map (·.1)
  let low : Int := (known.findSome? fun | .least _ n => some n | _ => none).getD 0
  let high : Int := (known.findSome? fun | .most _ n => some n | _ => none).getD (2 ^ w - 1 : Nat)
  let mut (least, open_) := ((0 : Int), [])
  for k in List.range w do
    match ← bitOf t k with
    | (some v, lines) =>
      if let [line] := lines then assume (.bit t k v) line
      if v then least := least + (2 ^ k : Nat)
    | _ => open_ := k :: open_
  if isPossible low high least open_ then failure
  firstOf [
    do sayFalse "clash" [← need (.most t (low - 1)), ← need (.least t low)],
    do sayFalse "clash" [← need (.least t (high + 1)), ← need (.most t high)],
    do
      let k :: _ := open_ | failure
      assume (.bit t k true) (← refuting (.bit t k true) fun start => supposing (.bit t k false) start (noNumber t w))
      noNumber t w]

/-- Say a fact about a bit-vector because no other number has the bits that are known, or that follow from node `i`,
and is between the bounds. -/
def byRange (i : Nat) (n : Node) (f : Fact) : M Nat := attempt do
  let t := f.term
  let some (.word w) ← sortOf t | failure
  let before := (← get).assumed
  if t == i then
    for k in List.range w do
      if (← bitOf t k).1.isNone then
        if let (some v, lines) ← operatorBit n k <|> return (none, []) then
          let g := Fact.bit t k v
          assume g (← say "bit" g lines.eraseDups [.fact g])
  let line ← refuting f fun start => supposing f.opposite start (noNumber t w)
  modify fun s => { s with assumed := before }
  return line

/-- Say a fact about a bit-vector that is the same sum as a literal. -/
def ofConstant (f : Fact) : M Nat := attempt do
  let (k, edges) ← constant f.term
  transferLine (← connect edges f.term k) f (← need (f.on k))

/-- Say what a bit is, or a bound of the number that follows from bits. -/
partial def explainBits (i : Nat) (n : Node) (f : Fact) : M Nat := do
  match f with
  | .bit t k b =>
    if t == i then
      if let ⟨.wordBinary .mul _, [x, y]⟩ := n then
        let ofLowest : M Nat := attempt do
          let (v, lines) ← productBit x y k
          unless v == b do failure
          say "bit_of_product" f lines.eraseDups [.fact f]
        return ← ofLowest <|> asShift n
      let ofArguments : M Nat := do
        let (some v, lines) ← operatorBit n k | failure
        unless v == b do failure
        say "bit" f lines.eraseDups [.fact f]
      ofArguments <|> do
        -- Many bits of the result are the same bit of the argument.
        let ⟨.signExtend w _, [a]⟩ := n | failure
        if ← isLiteral a then failure
        let g := Fact.bit a (min k (w - 1)) b
        say "bit" f [← explainBits i n g] [.fact f]
    else
      if let ⟨.wordBinary .mul w, [x, y]⟩ := n then
        -- An odd factor can be undone.
        let undone : M Nat := attempt do
          let some ⟨.word _ c, _⟩ ← node (if t == x then y else x) | failure
          let d ← mkNode (.word w (inverse w c)) []
          let m := Node.mk (.wordBinary .mul w) [i, d]
          let j ← mkNode m.op m.args
          transferLine (← sameWord t j) f (← explainBits j m (f.on j))
        return ← asShift n <|> undone
      let ofResult : M Nat := attempt <| refuting f fun start => supposing f.opposite start do
        firstOf <| (← bitsAbove n t k).map fun j => do
          let (some v, lines) ← operatorBit n j | failure
          let g := Fact.bit i j v
          let other ← need g.opposite
          sayFalse "clash" [← say "bit" g lines.eraseDups [.fact g], other]
      ofResult <|> do
        let ⟨.wordBinary .add w, [x, y]⟩ := n | failure
        differenceBit i t (if t == x then y else x) w k b
  | .least t _ | .most t _ =>
    let some (.word w) ← sortOf t | failure
    let one := f matches .least ..
    let bound : Int := match f with
      | .least _ m => m
      | .most _ m => (2 ^ w - 1 : Nat) - m
      | _ => 0
    let mut (sum, lines) := ((0 : Int), [])
    for k in (List.range w).reverse do
      if sum < bound then
        let g := Fact.bit t k one
        if let some line ← (some <$> attempt (need g <|> explainBits i n g)) <|> return none then
          sum := sum + (2 ^ k : Nat)
          lines := line :: lines
    unless bound ≤ sum do failure
    say "number_of_bits" f lines.reverse [.fact f]
  | _ => failure
where
  /-- A product with a power of two moves all bits. -/
  asShift (n : Node) : M Nat := attempt do
    let ⟨.wordBinary .mul w, [x, y]⟩ := n | failure
    let shifted (a b : Nat) : M Nat := attempt do
      let some ⟨.word _ c, _⟩ ← node b | failure
      let some s := exponent? c | failure
      let m := Node.mk (.wordBinary .shl w) [a, ← mkNode (.word w s) []]
      let j ← mkNode m.op m.args
      let same ← sameWord i j
      through i j f (transferLine same) (explainBits j m)
    shifted x y <|> shifted y x

/-- Say something about an operator on bit-vectors, or about its arguments. -/
partial def explainWord (i : Nat) (n : Node) (f : Fact) : M Nat := do
  -- An argument that is known is as good as a literal.
  let known : M Nat := do
    let ⟨.wordBinary op w, [a, b]⟩ := n | failure
    let replaced (first : Bool) : M Nat := do
      let (k, edges) ← pinned (if first then a else b)
      if edges.isEmpty then failure
      let m : Node := ⟨.wordBinary op w, if first then [k, b] else [a, k]⟩
      let j ← mkNode m.op m.args
      let same ← congruence edges i j
      through i j f (transferLine same) (explainWord j m)
    firstOf (replaced false :: if op matches .mul then [replaced true] else [])
  -- Nothing is left after shifting by the width.
  let inside : M Nat := do
    let (⟨.wordBinary op w, [_, b]⟩, .most t m) := (n, f) | failure
    unless t == b && w - 1 ≤ m && (op matches .shl | .lshr) do failure
    let line ← say "shift_inside" (.most b (w - 1 : Nat)) [← need (.least i 1)]
    if m == (w - 1 : Nat) then return line else say "weaken" f [line] [.fact f]
  -- Dividing by zero gives the greatest number.
  let divisor : M Nat := do
    let (⟨.wordBinary .udiv w, [_, b]⟩, .least t 1) := (n, f) | failure
    let h := (← endOf i true).1.floor
    unless t == b && h < (2 ^ w - 1 : Nat) do failure
    say "divisor" f [← need (.most i h)]
  firstOf [explainNumber i n f, explainBits i n f, inside, divisor, known]

/-- Say what the operators for the lowest and the highest bit that is one always say about their result. -/
def explainEnd (i : Nat) (n : Node) (f : Fact) : M Nat := do
  let (op, w, a) ← match n with
    | ⟨.wordUnary .lowest w, [a]⟩ => pure ("lowest", w, a)
    | ⟨.wordUnary .highest w, [a]⟩ => pure ("highest", w, a)
    | _ => failure
  unless f.term == i do failure
  let bound (k : Nat) (rule : String) (premises : List Nat) (args : List Arg) : M Nat := do
    if let .most _ m := f then
      let line ← say rule (.most i k) premises args
      if m == k then return line
      if (k : Int) < m then return ← say "weaken" f [line] [.fact f]
    failure
  let value : M Nat := do
    let (k, edges) ← pinned a
    let some ⟨.word _ x, _⟩ ← node k | failure
    let j ← mkNode n.op [k]
    let position := if op == "lowest" then lowestFrom x 0 w else x.log2
    let v ← mkNode (.word w position) []
    let e := Fact.holds (← mkEq j v) true
    let line ← say (op ++ "_value") e [] [.term k]
    let mut same : Edges := [(j, v, line)]
    if i != j then same := (i, j, ← congruence edges i j) :: same
    transfer (← connect same i v) f v
  let inside : M Nat := do
    if op == "highest" then bound (w - 1) "highest_inside" [] [.term a]
    else bound (w - 1) "lowest_inside" [← need (.least a 1)] []
  firstOf [value, inside, if op == "lowest" then bound w "lowest_high" [] [.term a] else failure]

/-- The literal for a value. -/
def literalOf : Val → Option Op
  | .bool b => some (.bool b)
  | .int n => some (.int n)
  | .real q => some (.real q)
  | .word w x => some (.word w x.toNat)
  | .text s => some (.text (.literal s))
  | _ => none

/-- Say something about a term because all arguments of its operator are known. -/
def evaluated (i : Nat) (n : Node) (f : Fact) : M Nat := do
  if f.term != i || !isEvaluated n.op then failure
  let mut edges := []
  let mut arguments := []
  let mut values := []
  for a in n.args do
    let (k, more) ← pinned a
    edges := edges ++ more
    arguments := arguments ++ [k]
    let value ← match ← node k with
      | some ⟨.word w x, _⟩ => pure (Val.word w (BitVec.ofNat w x))
      | some ⟨.int x, _⟩ => pure (.int x)
      | some ⟨.text (.literal s), _⟩ => pure (.text s)
      | _ => failure
    values := values ++ [value]
  let some value := n.op.eval {} values | failure
  let j ← mkNode n.op arguments
  let mut same : Edges := []
  if i != j then same := [(i, j, ← congruence edges i j)]
  match value with
  | .bool b =>
    let g := Fact.holds j b
    let line ← say "evaluate" g [] [.fact g]
    if f != .holds i b then failure
    match same with
    | [(_, _, equation)] => transferLine equation f line
    | _ => return line
  | value =>
    let some op := literalOf value | failure
    let k ← mkNode op []
    let e := Fact.holds (← mkEq j k) true
    transfer (← connect (same ++ [(j, k, ← say "evaluate" e [] [.fact e])]) i k) f k
where
  /-- The operators that the program `$result` of the signature knows. -/
  isEvaluated : Op → Bool
    | .wordUnary .not _ | .wordUnary .neg _ | .wordBinary .. | .concat _ | .extract .. | .zeroExtend _
    | .signExtend .. | .wordToInt | .intToWord _ | .wordLt => true
    | .text op => !(op matches .indexIn _ | .replaceIn _ | .replaceAllIn _ | .same .. | .difference)
    | _ => false

/-- Why a fact follows from the meaning of node `i`. -/
def explainNode (i : Nat) (n : Node) (f : Fact) : M Nat := do
  match n with
  | ⟨.and, [a, b]⟩ => explainJunction true i a b f
  | ⟨.or, [a, b]⟩ => explainJunction false i a b f
  | ⟨.eq, [a, b]⟩ => explainEquation i a b f
  | ⟨.ite, [c, a, b]⟩ => explainChoice i c a b f
  | n => firstOf [need f, explainArithmetic i n f, evaluated i n f, explainEnd i n f, explainWord i n f]

/-- Why some terms cannot have the values that they are known to have: something that is known of one of them is
wrong because of the others. -/
def contradiction (terms : List Nat) (explain : Fact → M Nat) : M Nat := do
  let known ← terms.eraseDups.flatMapM factsAt
  firstOf <| known.map fun (f, line) => attempt do sayFalse "clash" [line, ← explain f.opposite]

/-- Say a fact by the meaning of a node. If it is wrong for a literal, then this is a contradiction in what is known of
the node. -/
def explainAny (i : Nat) (n : Node) (f : Fact) : M Nat := do
  if ← isLiteral f.term then
    need f <|> refuting f fun _ => contradiction (i :: n.args) (explainNode i n)
  else explainNode i n f

/-! ## Reasons -/

/-- What an operator or a reason is called where a rule is missing. -/
def nameOf (nodes : Array Node) : Reason → String
  | .node i => 
    let text := (toString (repr (nodes.getD i default).op)).map fun c => if c.isWhitespace then ' ' else c
    ((text.splitOn " ").headD "").replace "Eremos." ""
  | .cover _ => "cover"
  | .linear _ => "linear"
  | .real _ => "real"
  | .product _ => "product"
  | .equal .. => "equal"

/-- Why a goal about equal terms implies a fact. -/
def explainGoal (edges : Edges) (goal : Goal) (f : Fact) : M Nat := do
  match goal with
  | .same a b =>
    let other := if f.term == a then b else a
    if a == b then return ← need f
    transfer (← connect edges a b) f other
  | .equation e =>
    let some ⟨.eq, [a, b]⟩ ← node e | failure
    if a == b then say "chain" f [] [.fact f] else connect edges a b
  | .clash d i j =>
    let some ⟨.distinct, args⟩ ← node d | failure
    let (some x, some y) := (args[i]?, args[j]?) | failure
    let line ← if x == y then
        let e := Fact.holds (← mkEq x y) true
        say "chain" e [] [.fact e]
      else connect edges x y
    let oriented ← say "chain" (.holds (← mkEq x y) true) [line] [.fact (.holds (← mkEq x y) true)]
    say "not_distinct" f [oriented] [.fact (.holds d true), .number i, .number j]
  | .apart e d i j =>
    let some ⟨.eq, [a, b]⟩ ← node e | failure
    let some ⟨.distinct, args⟩ ← node d | failure
    let (some x, some y) := (args[i]?, args[j]?) | failure
    let no ← say "distinct_pair" (.holds (← mkEq x y) false) [← need (.holds d true)] [.number i, .number j]
    if a == x && b == y then return no
    refuting f fun start => do
      sayFalse "clash" [← connect ((a, b, start) :: edges) x y, no]
  | .cycle _ => failure

/-- What a sum with weights says. -/
def explainLinear (p : Problem) (t : Tables) (get : Nat → Dom) (weights : List (Nat × Source)) (f : Option Fact) :
    M Nat := do
  let mut premises : Weights := []
  for (w, s) in weights do
    if w != 0 then premises := premises ++ (← source p t get w s)
  match f with
  | none => sumFalse premises
  | some f => linear f premises

def explainReal (p : Problem) (t : Tables) (get : Nat → Dom) (weights : List (Nat × RealSource)) : M Nat := do
  let mut premises : Weights := []
  for (w, s) in weights do
    if w != 0 then premises := premises ++ (← realSource p t get w s)
  sumFalse premises

/-- The line that says a cover, and its members there. -/
def memberLine (j : Nat) : M (Nat × List Fact) := do
  let some known := (← get).known[j]? | failure
  return known

/-- Why a reason implies a fact, or a contradiction. -/
def explain (p : Problem) (t : Tables) (get : Nat → Dom) (r : Reason) (f : Option Fact) : M Nat := do
  match r, f with
  | .node i, some f =>
    let some n := p.nodes[i]? | failure
    explainAny i n f <|> byOrder f <|> ofConstant f <|> byRange i n f
  | .node i, none =>
    let some n := p.nodes[i]? | failure
    firstOf [contradiction (i :: n.args) (explainNode i n), notInteger n i, notMultiple n i]
  | .linear weights, f => explainLinear p t get weights f
  | .real weights, none => explainReal p t get weights
  | .product weights, none => explainProducts p t get weights
  | .equal ls goal, some f => explainGoal (← edgesOf ls) goal f
  | .equal ls (.cycle terms), none => descent (← edgesOf ls) terms
  | .equal ls goal, none =>
    let edges ← edgesOf ls
    let terms ← match goal with
      | .same a b => pure [a, b]
      | .equation e | .apart e .. => pure [e]
      | .clash d .. => pure [d]
      | _ => failure
    contradiction terms (explainGoal edges goal)
  -- What a cover says has been learned already, but maybe not in this form.
  | .cover j, some f => need f <|> do
    -- There can be more than one member left, if all of them are about the same term.
    let (line, members) ← memberLine j
    refuting f fun start => supposing f.opposite start do
      sayFalse "exclude" (line :: (← members.mapM against))
  | _, _ => failure
where
  /-- Each term is built from the next one, and the last one from the first. -/
  descent (edges : Edges) (terms : List (Nat × Nat)) : M Nat := do
    let next := (terms.drop 1 ++ terms.take 1).map (·.1)
    let mut lines := []
    for ((k, j), t) in terms.zip next do
      let some ⟨.construct .., args⟩ ← node k | failure
      let some a := args[j]? | failure
      let e := Fact.holds (← mkEq a t) true
      lines := (← if a == t then say "chain" e [] [.fact e] else connect edges a t) :: lines
    sayFalse "no_cycle" lines.reverse
  /-- No integer is between the bounds of a number that is one. -/
  notInteger (n : Node) (i : Nat) : M Nat := do
    let ⟨.toReal, [a]⟩ := n | failure
    let ((low, isAbove), (high, isBelow)) := (← endOf i false, ← endOf i true)
    let first := if isAbove then low.floor + 1 else low.ceil
    let last := if isBelow then high.ceil - 1 else high.floor
    unless last < first do failure
    sayFalse "clash" [← linear (.least a first) (← bound i false), ← linear (.most a (first - 1)) (← bound i true)]

  /-- No multiple of a number is between the bounds of a product. -/
  notMultiple (n : Node) (i : Nat) : M Nat := do
    let ⟨.mul, [a, b]⟩ := n | failure
    let without (x y : Nat) : M Nat := attempt do
      let (c, _) ← pinned x
      let some ⟨.int k, _⟩ ← node c | failure
      if k == 0 then failure
      let (low, high) := ((← endOf i false).1 / (k : Rat), (← endOf i true).1 / (k : Rat))
      let (first, last) := if 0 < k then (low.ceil, high.floor) else (high.ceil, low.floor)
      unless last < first do failure
      sayFalse "clash" [← explainNode i n (.least y first), ← explainNode i n (.most y (first - 1))]
    without a b <|> without b a

/-- End the refutation if a fact about a literal, or about a sum of literals, is wrong. No fact says what these are. -/
def clashWithValue (f : Fact) : M Unit := attempt do
  let t := f.term
  let value : M Nat ← if ← isLiteral t then pure (need f.opposite) else
    match ← sortOf t with
    | some (.word _) => pure (ofConstant f.opposite)
    | some .int | some .real =>
      if (← sumOf t).const?.isNone then failure
      pure (linear f.opposite [])
    | _ => failure
  let known ← factsAt t
  let some (_, line) := known.find? (·.1 == f) | failure
  refute (← sayFalse "clash" [line, ← value])

/-- Apply a cover: leave out the members that cannot hold. -/
def applyCover (j : Nat) : M Unit := do
  let some (line, members) := (← get).known[j]? | failure
  let mut premises := []
  let mut rest := []
  for f in members do
    let s ← get
    match (against f).run s with
    | (some i, s) =>
      set s
      premises := i :: premises
    | (none, _) => rest := f :: rest
  match rest with
  | [] =>
    let isFact := (((← get).lines[line]?).bind Line.fact?).isSome
    refute (← sayFalse (if isFact then "clash" else "exclude") (line :: premises.reverse))
  | [f] =>
    let isFact := (((← get).lines[line]?).bind Line.fact?).isSome
    learn f (← if isFact then pure line else selecting f line premises.reverse)
    meet f.term f.dom
  | _ => return

/-- The domain of each term now. It must not hold the state, or adding lines would copy them. -/
def domains : M (Nat → Dom) := do
  match (← get).cell with
  | some c => return c.get
  | none =>
    let root := (← get).root
    return root.get

/-- Whether some domain is empty. -/
def isEmpty : M Bool := do
  match (← get).cell with
  | some c => return c.empty
  | none => return (← get).root.empty

/-- Do what the checker does for a reason, and say why. -/
def shrink (p : Problem) (t : Tables) (r : Reason) : M Unit := do
  if ← isRefuted then return
  let doms ← domains
  let results := deduce p t (← get).covers doms r
  let why := nameOf (← get).nodes r
  if let .cover j := r then applyCover j <|> pure ()
  for (i, d) in results do
    if ← isRefuted then return
    if d.isEmpty then
      refute (← explain p t doms r none <|> missing (.cover []) why)
    else
      for f in Fact.ofDom (← sortOf i) i d do
        let g ← canonical f
        unless (← factsAt g.term).any (·.1.implies g) do
          learn f (← explain p t doms r (some f) <|> missing (.fact (← canonical f)) why)
        if !(← isRefuted) then clashWithValue g <|> pure ()
        if ← isRefuted then return
      meet i d
  -- Two facts can exclude each other in a way that only the domains show.
  if (← isEmpty) && !(← isRefuted) then refute (← missing (.cover []) why)

/-! ## Covers -/

/-- The facts of which one holds, if a cover does. -/
def membersOf (c : Cover) : M (List Fact) := do
  let mut all := []
  for (t, d) in c do
    let some fs := Fact.ofMember (← sortOf t) t d | failure
    for f in fs do all := (← canonical f) :: all
  return all.reverse

/-- An equation of two bit-vectors that differ by a number, or its opposite. -/
def bySums (e : Nat) (v : Bool) : M Nat := do
  let some ⟨.eq, [a, b]⟩ ← node e | failure
  let (difference, _) ← wordDifference a b
  unless difference.terms.isEmpty && v == (difference.const == 0) do failure
  let f := Fact.holds e v
  say (if v then "same_word" else "different_words") f [] [.fact f]

/-- Say an equation of two bit-vectors, or its opposite, because of others. Each line has the number that it is
multiplied with. -/
def combination (e : Nat) (v : Bool) (premises : List (Nat × Int)) : M Nat := do
  let difference (e : Nat) : M (Linear × Nat) := do
    let some ⟨.eq, [a, b]⟩ ← node e | failure
    wordDifference a b
  let (goal, w) ← difference e
  let mut sum := goal
  for (line, k) in premises do
    let .holds i true ← factOf line | failure
    let (x, v) ← difference i
    if v != w then failure
    sum := sum.sub (x.scale k)
  let rest ← wordModulo sum w
  unless rest.terms.isEmpty && v == (rest.const == 0) do failure
  say "word_combination" (.holds e v) (premises.map (·.1)) [.fact (.holds e v), .numbers (premises.map fun (_, k) => (k : Rat))]

/-- Say the bits of a bit-vector that its operators and the literals below them determine, from the lowest one on. -/
partial def structuralBit (t k : Nat) : M KnownBit := do
  if let (some v, lines) ← bitOf t k then return (some v, lines)
  let some n ← node t | failure
  let shift (b : Nat) : M Nat := do
    let some ⟨.word _ s, _⟩ ← node b | failure
    return s
  let below : List (Nat × Nat) ← match n with
    | ⟨.wordUnary .not _, [a]⟩ => pure [(a, k)]
    | ⟨.wordBinary .and _, [a, b]⟩ | ⟨.wordBinary .or _, [a, b]⟩ | ⟨.wordBinary .xor _, [a, b]⟩ => pure [(a, k), (b, k)]
    | ⟨.concat w, [a, b]⟩ => pure [if k < w then (b, k) else (a, k - w)]
    | ⟨.extract _ l, [a]⟩ => pure [(a, k + l)]
    | ⟨.zeroExtend _, [a]⟩ =>
      let some (.word w) ← sortOf a | failure
      pure (if k < w then [(a, k)] else [])
    | ⟨.wordBinary .shl _, [a, b]⟩ => do
      let s ← shift b
      pure (if k < s then [] else [(a, k - s)])
    | ⟨.wordBinary .lshr w, [a, b]⟩ => do
      let s ← shift b
      pure (if k + s < w then [(a, k + s)] else [])
    | _ => failure
  for (a, j) in below do
    let _ ← (some <$> structuralBit a j) <|> return none
  let (some v, lines) ← operatorBit n k | return (none, [])
  let f := Fact.bit t k v
  let line ← say "bit" f lines.eraseDups [.fact f]
  assume f line
  return (some v, [line])

/-- Compute again which sum a bit-vector is, with all conjunctions that the signature has in it. -/
partial def refreshWord (t : Nat) : M Unit := do
  let some n ← node t | return
  unless n.op matches .wordUnary .. | .wordBinary .. | .concat .. | .extract .. do return
  for a in n.args do refreshWord a
  if let ⟨.wordBinary op w, [a, b]⟩ := n then
    if a != b && (op matches .or | .xor) then let _ ← mkNode (.wordBinary .and w) [a, b]
  modify fun s =>
    let word := wordOfNode s.index (s.nodes[·]?) (s.sorts.getD · none) (fun a => s.sums.getD a (.term a))
      (fun a => s.words.getD a (.term a)) t n
    { s with words := s.words.setIfInBounds t word }

/-- Say an equation of two sums of bit-vectors where a disjunction adds, because no bit is one on both sides. -/
def disjointSums (e : Nat) : M Nat := attempt do
  let some ⟨.eq, [a, b]⟩ ← node e | failure
  let some (.word w) ← sortOf a | failure
  refreshWord a
  refreshWord b
  let before := (← get).assumed
  let mut premises := []
  for (t, k) in (← wordDifference a b).1.terms do
    let some ⟨.wordBinary .and _, _⟩ ← node t | failure
    let mut lines := []
    for j in List.range w do
      let (some false, more) ← structuralBit t j | failure
      lines := more ++ lines
    let zero := Fact.most t 0
    assume zero (← say "number_of_bits" zero lines [.fact zero])
    let (_, [(_, _, line)]) ← pinned t | failure
    premises := (line, k) :: premises
  modify fun s => { s with assumed := before }
  combination e true premises

/-- Why a cover about the bit of an operator holds: a rule, with the cover and more arguments. The fact about this
bit comes first in it. -/
def explainPosition (p : Problem) (c : Cover) (members : List Fact) (b : Position) : M (Nat × List Fact) := do
  let whole (rule : String) (members : List Fact) (args : List Arg) : M (Nat × List Fact) :=
    return (← push (.step rule (.cover members) [] args), members)
  match b with
  | .bit n parts =>
    let some (w, u, _) := bitAt p n | failure
    let some f := members.find? (·.term == n) | failure
    let members := f :: members.filter (· != f)
    let say (rule : String) (terms : List Nat) := whole rule members (.says (.cover members) :: terms.map .term)
    let words := (← get).words
    let sum (a : Nat) : Linear := words.getD a (.term a)
    let isSum (x : Linear) : M Bool := return (← wordModulo ((sum u).sub x) w) == {}
    let argument (x : Nat) : M Nat := do
      let some (_, a, _) := bitAt p x | failure
      return a
    let isWord (k : Nat) : Bool := p.nodes[k]?.any fun n => n.op matches .word ..
    if parts.isEmpty && (← wordModulo (sum u) w).terms.isEmpty then return ← say "bit_at" []
    match p.nodes[u]?, parts with
    | some ⟨.wordBinary .and _, _⟩, [_, _] | some ⟨.wordBinary .or _, _⟩, [_, _]
    | some ⟨.wordBinary .xor _, _⟩, [_, _] | some ⟨.ite, _⟩, [_, _] => say "bit_at" []
    | some ⟨.wordBinary .shl _, [a, o]⟩, [_, _] => say "bit_moved_up" [a, o]
    | some ⟨.wordBinary .lshr _, [a, o]⟩, [_, _] => say "bit_moved_down" [a, o]
    | some ⟨.wordBinary .urem _, _⟩, [_, _, k] => if isWord k then say "bit_of_remainder" [k] else failure
    | some ⟨.wordBinary .udiv _, [a, _]⟩, [_, _, k] => if isWord k then say "bit_moved_down" [a, k] else failure
    | _, [x] =>
      let a ← argument x
      if ← isSum (({ const := -1 } : Linear).sub (sum a)) then say "bit_of_inverse" [a] else failure
    | _, [x, _, k] =>
      let a ← argument x
      let some ⟨.word _ m, _⟩ := p.nodes[k]? | failure
      if m < w && (← isSum ((sum a).scale (2 ^ m : Nat))) then say "bit_moved_up" [a, k] else failure
    | _, [x, _, _, _] =>
      let a ← argument x
      if ← isSum ((sum a).sub { const := 1 }) then say "bit_of_predecessor" [a]
      else if ← isSum ((sum a).scale (-1)) then say "bit_of_negative" [a]
      else failure
    | _, _ => failure
  | .below n .. | .above n .. =>
    let some (_, u, j) := bitAt p n | failure
    whole (if b matches .below .. then "bit_below" else "bit_above") members [.term u, .term j]
  | .order _ n m =>
    let (some (_, a, _), some (_, b, _)) := (bitAt p n, bitAt p m) | failure
    whole "bit_order" members [.says (.cover members), .term a, .term b]
  | .agree n m e =>
    let some ⟨.eq, [a, b]⟩ := p.nodes[e]? | failure
    sayCover c members do
      let same ← congruence [(a, b, ← need (.holds e true))] n m
      let some f := members.find? (·.term == n) | failure
      refute (← sayFalse "clash" [← transfer same f m, ← need f.opposite])

/-- Say why an axiom holds. -/
def explainAxiom (p : Problem) (t : Tables) (c : Cover) (a : Axiom) (members : List Fact) : M (Nat × List Fact) := do
  let whole (rule : String) (args : List Arg) : M (Nat × List Fact) :=
    return (← push (.step rule (.cover members) [] args), members)
  let single (line : M Nat) : M (Nat × List Fact) := return (← line, members)
  match a, c with
  | .instance i, [(q, _), _] =>
    match members with
    | [.holds _ false, _] => whole "instance" [.fact (.holds q true), .terms i.terms]
    | _ => whole "witness" [.fact (.holds q true)]
  | .element (.written q), _ => single (say "read_written" (.holds q true) [] [.fact (.holds q true)])
  | .element (.kept o), _ =>
    let some ⟨.or, [q, e]⟩ := p.nodes[o]? | failure
    single (say "read_kept" (.holds o true) [] [.fact (.holds q true), .fact (.holds e true)])
  | .element (.difference e q), _ =>
    let some ⟨.eq, [r, _]⟩ := p.nodes[q]? | failure
    match p.nodes[r]? with
    | some ⟨.read, _⟩ => whole "arrays_differ" [.fact (.holds e true)]
    | some ⟨.member, _⟩ => whole "sets_differ" [.fact (.holds e true)]
    | _ => failure
  | .element (.member m parts), _ =>
    let some ⟨.member, [u, _]⟩ := p.nodes[m]? | failure
    match p.nodes[u]?, parts with
    | some ⟨.emptySet _, _⟩, _ => single (say "member_empty" (.holds m false) [] [.fact (.holds m true)])
    | some ⟨.singleton, [y]⟩, [] => single (say "member_itself" (.holds m true) [] [.term y])
    | some ⟨.singleton, _⟩, [e] =>
      equivalent c members m e (say "member_singleton" · [] [.fact (.holds m true), .fact (.holds e true)])
    | some ⟨.setOp op, _⟩, [x, y] =>
      let (n, args) ← match op with
        | .union => pure (Op.or, [x, y])
        | .inter => pure (Op.and, [x, y])
        | .minus => pure (Op.and, [x, ← mkNode .not [y]])
      let j ← mkNode n args
      let e ← mkEq m j
      sayCover c members do
        let line ← say "member" (.holds e true) [] [.fact (.holds m true)]
        let v := !(members.contains (.holds m true))
        let moved ← transfer line (.holds j v) m
        refute (← sayFalse "clash" [moved, ← explainNode j ⟨n, args⟩ (.holds j !v)])
    | _, _ => failure
  | .element (.single i e), _ =>
    let some ⟨.eq, [_, u]⟩ := p.nodes[e]? | failure
    let some ⟨.singleton, [d]⟩ := p.nodes[u]? | failure
    let some ⟨.difference, [_, z]⟩ := p.nodes[d]? | failure
    equivalent c members i e (say "is_singleton" · [] [.fact (.holds i true), .term z])
  | .text a _, _ => sayCover c members do explainText (t.text p) a members
  | .node i, _ =>
    let some n := p.nodes[i]? | failure
    match n, members with
    | ⟨.mod _, _⟩, [f] => single (say "mod_div" f [] [.term i])
    -- A term that divides by a literal has another node, which is printed in the same way.
    | ⟨.quotient, _⟩, [f] | ⟨.remainder, _⟩, [f] => single (say "chain" f [] [.fact f])
    | ⟨.quotient, _⟩, [f, _] => whole "div_mod_any" [.term i, .fact f]
    | ⟨.realDiv, _⟩, [f, _] => whole "divided_any" [.term i, .fact f]
    | ⟨.remainder, _⟩, [f, .least _ 0] => whole "mod_low_any" [.term i, .fact f]
    | ⟨.remainder, _⟩, [.most .., _] => whole "mod_high_positive" [.term i]
    | ⟨.remainder, _⟩, [.least .., _] => whole "mod_high_negative" [.term i]
    | ⟨.distinct, args⟩, d :: _ => sayCover c members do
      let mut premises := []
      for (a, k) in args.zipIdx do
        for b in args.drop (k + 1) do
          let e ← mkEq a b
          premises := (← need (.holds e false) <|> do
            let flipped ← mkEq b a
            let line ← say "flip" (.holds (← mkEq e flipped) true) [] [.fact (.holds (← mkEq e flipped) true)]
            transfer line (.holds e false) flipped) :: premises
      let line ← say "all_distinct" d premises.reverse [.fact d]
      refute (← sayFalse "clash" [line, ← need d.opposite])
    | ⟨.eq, [a, b]⟩, _ => firstOf [words c i a b members, order c i a b, constants i a b, rebuilt c i a b,
        polynomials i a b members, wordSums i members, modulo i a b members, disjoint i members]
    | ⟨.le, _⟩, [f] | ⟨.realLe, _⟩, [f] => single (linear f [])
    | ⟨.wordLt, _⟩, [f] => single (linear f [] <|> explainNode i n f)
    | ⟨.wordBinary _ _, _⟩, [.holds e true] => firstOf [wordSums e members, field n members]
    | ⟨.extract .., _⟩, _ => field n members
    | ⟨.wordUnary .lowest _, [a]⟩, _ => whole "bit_lowest" [.term a]
    | ⟨.wordUnary .highest _, [a]⟩, _ => whole "bit_highest" [.term a]
    | ⟨.wordBinary .add _, _⟩, [.holds test false, .holds e true] => sayCover c members do
      let line ← need (.holds test true)
      let direct := [1, -1].map fun k => combination e true [(line, k)]
      -- The bits that only one of the two has.
      let split : M Nat := do
        let some ⟨.eq, [i, _]⟩ := p.nodes[e]? | failure
        let some ⟨.wordBinary .add w, [a, m]⟩ := p.nodes[i]? | failure
        let some ⟨.wordUnary .neg _, [c]⟩ := p.nodes[m]? | failure
        let only (a c : Nat) : M Nat := do mkNode (.wordBinary .and w) [a, ← mkNode (.wordUnary .not w) [c]]
        let rest ← mkNode (.wordBinary .add w) [← only a c, ← mkNode (.wordUnary .neg w) [← only c a]]
        let both ← say "difference_of_bits" (.holds (← mkEq i rest) true) [] [.term a, .term c]
        combination e true [(both, 1), (line, -1)]
      refute (← sayFalse "clash" [← firstOf (direct ++ [split]), ← need (.holds e false)])
    | _, _ => failure
  | .position b, _ => explainPosition p c members b
  | .combine _ e others, _ => sayCover c members do
    let v := members.contains (.holds e true)
    let premises ← others.mapM fun (i, k) => return (← need (.holds i true), k)
    refute (← sayFalse "clash" [← combination e v premises, ← need (.holds e !v)])
  | _, _ => failure
where
  /-- Consecutive bits as a quotient and a remainder. -/
  field (n : Node) (members : List Fact) : M (Nat × List Fact) := do
    let [f] := members | failure
    if (fieldOf (← get).words n).isNone then failure
    return (← say "field" f [] [.fact f], members)
  /-- The number of a bit-vector as a remainder. -/
  modulo (i a b : Nat) (members : List Fact) : M (Nat × List Fact) := do
    unless members == [.holds i true] do failure
    let (some ⟨.wordToInt, [x]⟩, some ⟨.mod _, [s]⟩) := (← node a, ← node b) | failure
    let some (.word w) ← sortOf x | failure
    let sum ← sumOf s
    for (y, _) in sum.sum.terms do
      if (← sortOf y) == some .int then let _ ← mkNode (.intToWord w) [y]
    let { nodes, sorts, index, words, .. } ← get
    let other (y : Nat) : Option Linear := (index[(⟨.intToWord w, [y]⟩ : Node)]?).map .term
    let some flat := numberAsWord (nodes[·]?) (sorts.getD · none) (fun y => words.getD y (.term y)) other sum w | failure
    unless (← wordModulo ((words.getD x (.term x)).sub flat) w) == {} do failure
    return (← say "number_modulo" (.holds i true) [] [.fact (.holds i true)], members)
  /-- Two formulas that a rule says are equal. -/
  equivalent (c : Cover) (members : List Fact) (i j : Nat) (rule : Fact → M Nat) : M (Nat × List Fact) := do
    let line ← rule (.holds (← mkEq i j) true)
    sayCover c members do
      let v := !(members.contains (.holds i true))
      refute (← sayFalse "clash" [← transfer line (.holds j v) i, ← need (.holds j !v)])
  words (c : Cover) (i a b : Nat) (members : List Fact) : M (Nat × List Fact) := match members with
    | [.holds e true, .least x 1] => do
      let some ⟨.wordBinary .xor _, [y, z]⟩ ← node x | failure
      unless e == i && y == a && z == b do failure
      return (← push (.step "words_differ" (.cover [.holds e true, .least x 1]) [] [.fact (.holds i true)]), [.holds e true, .least x 1])
    | [.holds e false, .most x 0] => do
      let some ⟨.wordBinary .xor w, [y, z]⟩ ← node x | failure
      unless e == i && y == a && z == b do failure
      sayCover c members do
        let e ← need (.holds i true)
        -- The same operator with `b` for both arguments, which is zero.
        let n : Node := ⟨.wordBinary .xor w, [b, b]⟩
        let j ← mkNode n.op n.args
        let zero := Fact.holds (← mkEq j (← mkNode (.word w 0) [])) true
        let same ← congruence [(a, b, e)] x j
        let line ← transfer same (.most x 0) j <|> do
          let known ← transfer (← say "same_word" zero [] [.fact zero]) (.most j 0) (← mkNode (.word w 0) [])
          say "move" (.most x 0) [same, known] [.fact (.most x 0)]
        refute (← sayFalse "clash" [line, ← need (.least x 1)])
    | _ => failure
  /-- An equation, and two comparisons. -/
  order (c : Cover) (i a b : Nat) : M (Nat × List Fact) := do
    let real := (← sortOf a) == some .real
    let isWord := (← sortOf a) matches some (.word _)
    unless real || isWord || (← sortOf a) == some .int do failure
    let op : Op := if isWord then .wordLt else if real then .realLe else .le
    let (j, k) := (← mkNode op [a, b], ← mkNode op [b, a])
    let isAbout (t : Nat) : Bool := t == j || t == k
    unless members.length ≥ 2 && members.all fun f => f matches .holds .. && (f.term == i || isAbout f.term) do failure
    let scale ← scaleOf (subtract (← sumOf a) (← sumOf b))
    sayCover c members do
      if members.contains (.holds i true) then
        let e ← say (if isWord then "pin_order" else "pin") (.holds i true) [← need (.holds j !isWord), ← need (.holds k !isWord)]
        refute (← sayFalse "clash" [e, ← need (.holds i false)])
      else
        let isFirst := members.any (·.term == j)
        let e ← numbers (← need (.holds i true))
        let line ← need (.holds (if isFirst then j else k) isWord)
        refute (← sumFalse [(line, scale), (e, if isFirst != isWord then 1 else -1)])
  /-- An equation of two sums that have the same terms. -/
  constants (i a b : Nat) : M (Nat × List Fact) := do
    let [f] := members | failure
    let real := (← sortOf a) == some .real
    unless real || (← sortOf a) == some .int do failure
    if f == .holds i true then
      let op : Op := if real then .realLe else .le
      let (j, k) := (← mkNode op [a, b], ← mkNode op [b, a])
      return (← say "pin" f [← linear (.holds j true) [], ← linear (.holds k true) []], members)
    else
      let line ← refuting f fun start => sumFalse [(start, 1)] <|> sumFalse [(start, -1)]
      return (line, members)
  /-- A term, and what a constructor builds from its fields. -/
  rebuilt (c : Cover) (i a b : Nat) : M (Nat × List Fact) := do
    let some ⟨.construct d k, _⟩ ← node b | failure
    sayCover c members do
      let e ← say "rebuilt" (.holds i true) [← need (.built a d k true)] [.fact (.holds i true)]
      refute (← sayFalse "clash" [e, ← need (.holds i false)])
  /-- An equation of two sums of products. -/
  polynomials (i a b : Nat) (members : List Fact) : M (Nat × List Fact) := do
    unless members == [.holds i true] && (← sortOf a) == some .int do failure
    unless t.polynomials.getD a (.term a) == t.polynomials.getD b (.term b) do failure
    return (← say "same_polynomial" (.holds i true) [] [.fact (.holds i true)], members)

  /-- An equation of two bit-vectors that differ by a number. -/
  disjoint (i : Nat) (members : List Fact) : M (Nat × List Fact) := do
    unless members == [.holds i true] do failure
    return (← disjointSums i, members)
  wordSums (i : Nat) (members : List Fact) : M (Nat × List Fact) := do
    let [.holds e v] := members | failure
    if e != i then failure
    return (← bySums i v, members)

/-- Do a step of the refutation. -/
def step (p : Problem) (t : Tables) : Step → M Unit
  | .shrink r => shrink p t r
  | .learn c hints => do
    if ← isRefuted then return
    let members ← membersOf c
    let (line, kept) ← sayCover c members do
      for r in hints do shrink p t r
      unless ← isRefuted do refute (← missing (.cover []) "learn")
    if kept.isEmpty then refute line
    modify fun s => { s with covers := s.covers.push c, known := s.known.push (line, kept) }
  | .assume c a => do
    if ← isRefuted then return
    let members ← membersOf c
    let why : String := match a with
      | .node i => nameOf p.nodes (.node i)
      | .instance _ => "instance"
      | .position _ | .combine .. => "word"
      | .element _ => "element"
      | .text .. => "text"
      | _ => "model"
    let known ← explainAxiom p t c a members <|>
      (return (← missing (.cover members) why, members))
    modify fun s => { s with covers := s.covers.push c, known := s.known.push known }

/-- What is there before any step: the nodes, and what the assertions say. -/
def start (p : Problem) (t : Tables) : State := Id.run do
  let root := { doms := p.sorts.map domOfSort : Root }
  let index := p.nodes.size.fold (init := {}) fun i _ index => index.insertIfNew p.nodes[i] i
  let sums := p.nodes.size.fold (init := Array.mkEmpty p.nodes.size) fun i _ (sums : Array Quotient) =>
    sums.push (sumOfNode index (p.nodes[·]?) (fun a => sums.getD a (.term a)) i p.nodes[i])
  let words := p.nodes.size.fold (init := Array.mkEmpty p.nodes.size) fun i _ (words : Array Linear) =>
    words.push (wordOfNode index (p.nodes[·]?) (t.sorts.getD · none) (fun a => sums.getD a (.term a))
      (fun a => words.getD a (.term a)) i p.nodes[i])
  let mut s : State := { nodes := p.nodes, sorts := t.sorts, index, sums, words, root }
  for (a, k) in p.asserts.zipIdx do
    let (_, next) := (do
      let f ← canonical (.holds a true)
      let line ← push (.assertion k f)
      learn f line
      meet a (.bool true) : M Unit).run s
    s := next
  return s

/-- The lines that are needed, with new numbers. -/
def trimmed (lines : Array Line) (needed : Array Bool) : Array Line := Id.run do
  let mut number := Array.replicate lines.size 0
  let mut kept := #[]
  for h : i in [0:lines.size] do
    if needed.getD i false then
      number := number.setIfInBounds i kept.size
      let to (j : Nat) : Nat := number.getD j 0
      kept := kept.push (match lines[i] with
        | .step rule says ps args => .step rule says (ps.map to) args
        | .close start last f says => .close (to start) (to last) f says
        | l => l)
  return kept

/-- The proof that ends with a line, or that says that there is no contradiction. -/
def finish (p : Problem) (s : State) (why : String) : Proof :=
  match s.refuted with
  | none => .todo p why
  | some last => { nodes := s.nodes, sorts := s.sorts, lines := trimmed s.lines (Line.needed s.lines last) }

/-- The proof that a refutation is. -/
def proof (p : Problem) (steps : Array Step) : Proof := Id.run do
  let t := p.tables
  let mut s := start p t
  for st in steps do
    if s.refuted.isNone then
      let (done, next) := (step p t st).run s
      s := next
      if done.isNone then return .todo p "a cover that is not a list of facts"
  return finish p s "cover"

end Eremos.Cover.Explain
