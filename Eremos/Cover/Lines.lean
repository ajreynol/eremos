import Eremos.Cover.Check
import Eremos.LinearReal
import Eremos.Proof

/-!
# Lines of a proof

This has the state from which `Eremos/Cover/Explain.lean` writes a proof, and what all theories use there:
facts and the lines that say them, equations, linear arithmetic, products and covers. A function either adds lines
that say what it was asked for, or fails. So another one can be tried then.

All functions here are only about what is printed: the answer does not depend on them, and nothing is proven
about them.
-/

namespace Eremos.Cover.Explain

open Proof (Fact Says Arg Line)

/-- Facts by the index of their term, each with the line that says it. -/
abbrev Store := Std.HashMap Nat (List (Fact × Nat))

structure State where
  /-- The nodes of the problem, and those that only lines are about. -/
  nodes : Array Node
  sorts : Array (Option Srt)
  index : Std.HashMap Node Nat
  /-- The nodes as the sums that the rules for sums make of them. -/
  sums : Array Quotient
  /-- The bit-vectors as the sums that the program `$word_sum` makes of them. -/
  words : Array Linear
  lines : Array Line := #[]
  root : Root
  facts : Store := {}
  /-- What a cover that is being learned adds to these two. -/
  cell : Option Cell := none
  assumed : Store := {}
  /-- The assumptions that are open. -/
  opened : List Nat := []
  /-- The line that says a contradiction, once there is one. -/
  refuted : Option Nat := none
  covers : Array Cover := #[]
  /-- For each cover, the line that says it, and its members there. -/
  known : Array (Nat × List Fact) := #[]

/-- What can fail, and then something else is tried. Lines that are not needed in the end are left out. -/
abbrev M := OptionT (StateM State)

/-- Forget what was assumed if this fails. Lines and nodes stay, and nothing uses them. -/
def attempt (x : M α) : M α := fun s =>
  let { cell, assumed, refuted, opened, .. } := s
  match x s with
  | (none, s) => (none, { s with cell, assumed, refuted, opened })
  | done => done

/-! ## Facts and lines -/

def node (i : Nat) : M (Option Node) := return (← get).nodes[i]?

def sortOf (i : Nat) : M (Option Srt) := return (← get).sorts.getD i none

/-- The other node that is printed in the same way: there are operators for dividing by a literal. -/
def twin (index : Std.HashMap Node Nat) (nodes : Nat → Option Node) (n : Node) : Option Nat :=
  let byLiteral (op : Op) (k : Int) (a : Nat) : Option Nat := do
    index[(⟨op, [a, ← index[(⟨.int k, []⟩ : Node)]?]⟩ : Node)]?
  let literal (b : Nat) : Option Int := match nodes b with
    | some ⟨.int k, _⟩ => some k
    | _ => none
  match n.op, n.args with
  | .div k, [a] => byLiteral .quotient k a
  | .mod k, [a] => byLiteral .remainder k a
  | .quotient, [a, b] => (literal b).bind fun k => index[(⟨.div k, [a]⟩ : Node)]?
  | .remainder, [a, b] => (literal b).bind fun k => index[(⟨.mod k, [a]⟩ : Node)]?
  | _, _ => none

/-- A node as a sum, as the rules for sums have it. Bit-vectors stand for their numbers here, and strings for their
lengths. -/
def sumOfNode (index : Std.HashMap Node Nat) (nodes : Nat → Option Node) (get : Nat → Quotient) (i : Nat)
    (n : Node) : Quotient :=
  match n.op, n.args with
  | .div _, _ | .mod _, _ | .quotient, _ | .remainder, _ => .term (min i ((twin index nodes n).getD i))
  | .int k, _ => .const k
  | .real q, _ => .const q
  | .word _ k, _ => .const (k : Int)
  | .add, [a, b] | .realAdd, [a, b] => ((get a).add (get b)).orTerm i
  | .mul, [a, b] | .realMul, [a, b] => match (get a).const?, (get b).const? with
    | some q, _ => (get b).scale q
    | _, some q => (get a).scale q
    | _, _ => .term i
  | .toReal, [a] => get a
  | .wordToInt, [a] => match nodes a with
    | some ⟨.word _ k, _⟩ => .const (k : Int)
    | _ => .term a
  | .text (.literal s), _ => .const (s.length : Int)
  | .text .append, [a, b] => ((get a).add (get b)).orTerm i
  | .text .length, [a] => get a
  | _, _ => .term i

/-- A bit-vector as a sum that equals its number, as the program `$exact_sum` of the signature makes it. -/
partial def exactWord (nodes : Nat → Option Node) (i : Nat) : Linear := match nodes i with
  | some ⟨.word _ k, _⟩ => { const := k }
  | some ⟨.zeroExtend _, [a]⟩ => exactWord nodes a
  | some ⟨.concat w, [a, b]⟩ => (((exactWord nodes a).scale (2 ^ w : Nat)).add (exactWord nodes b)).orTerm i
  | _ => .term i

/-- A sum of integers as one of bit-vectors modulo `2 ^ w`, as the program `$number_as_word_sum` of the signature makes
it. For terms that are not numbers of bit-vectors, `other` says what they are as bit-vectors. -/
def numberAsWord (nodes : Nat → Option Node) (sorts : Nat → Option Srt) (get : Nat → Linear)
    (other : Nat → Option Linear) (sum : Quotient) (w : Nat) : Option Linear := do
  guard (sum.den == 1)
  let mut flat : Linear := { const := sum.sum.const }
  for (y, k) in sum.sum.terms do
    let part ← match sorts y with
      | some (.word v) => some (if v == w then get y else exactWord nodes y)
      | some .int => other y
      | _ => none
    flat := flat.add (part.scale k)
  return flat

/-- A bit-vector as a sum modulo a power of two, as the program `$word_sum` of the signature makes it. Two of these
are only compared, so a term can stay as it is where the program goes on. -/
def wordOfNode (index : Std.HashMap Node Nat) (nodes : Nat → Option Node) (sorts : Nat → Option Srt)
    (sums : Nat → Quotient) (get : Nat → Linear) (i : Nat) (n : Node) : Linear :=
  -- `a + b` without some multiple of the bits that both have.
  let both (a b : Nat) : Option Nat := match nodes a, nodes b with
    | some ⟨.word _ k, _⟩, some ⟨.word _ l, _⟩ => some (k &&& l)
    | _, _ => none
  let without (w a b : Nat) (k : Int) : Linear :=
    if a == b then ((get a).scale 2).add ((get a).scale k)
    else if let some c := both a b then ((get a).add (get b)).add { const := k * c }
    else match index[(⟨.wordBinary .and w, [a, b]⟩ : Node)]? with
      | some c => (((get a).add (get b)).add ({ terms := [(c, k)] })).orTerm i
      | none => .term i
  match n.op, n.args with
  | .word _ k, _ => { const := k }
  | .wordUnary .not _, [a] => ({ const := -1 } : Linear).sub (get a)
  | .wordUnary .neg _, [a] => (get a).scale (-1)
  | .wordBinary .add _, [a, b] => ((get a).add (get b)).orTerm i
  | .wordBinary .and _, [a, b] => if a == b then get a else match both a b with
    | some c => { const := c }
    | none => .term i
  | .wordBinary .or w, [a, b] => without w a b (-1)
  | .wordBinary .xor w, [a, b] => without w a b (-2)
  | .wordBinary .mul _, [a, b] =>
    let (x, y) := (get a, get b)
    if x.terms.isEmpty then y.scale x.const else if y.terms.isEmpty then x.scale y.const else .term i
  | .wordBinary .shl w, [a, b] => match (get b).wrap w with
    | ⟨k, []⟩ =>
      let k := (k % (2 ^ w : Nat)).toNat
      if k < w then (get a).scale (2 ^ k : Nat) else {}
    | _ => .term i
  | .concat w, [a, b] => (((get a).scale (2 ^ w : Nat)).add (exactWord nodes b)).orTerm i
  | .extract _ 0, [a] => get a
  | .intToWord w, [a] =>
    (numberAsWord nodes sorts get (fun y => (index[(⟨.intToWord w, [y]⟩ : Node)]?).map .term) (sums a) w).getD (.term i)
  | _, _ => exactWord nodes i

/-- The index of a node, which is added if there is none. -/
def mkNode (op : Op) (args : List Nat) : M Nat := do
  let s ← get
  if let some i := s.index[(⟨op, args⟩ : Node)]? then return i
  let srt := (args.mapM fun a => s.sorts.getD a none).bind op.sort
  let i := s.nodes.size
  let sum := sumOfNode s.index (s.nodes[·]?) (fun a => s.sums.getD a (.term a)) i ⟨op, args⟩
  let word := wordOfNode s.index (s.nodes[·]?) (s.sorts.getD · none) (fun a => s.sums.getD a (.term a))
    (fun a => s.words.getD a (.term a)) i ⟨op, args⟩
  modify fun s => { s with
    nodes := s.nodes.push ⟨op, args⟩, sorts := s.sorts.push srt, sums := s.sums.push sum, words := s.words.push word
    index := s.index.insert ⟨op, args⟩ i }
  return i

def mkEq (a b : Nat) : M Nat := mkNode .eq [a, b]

def canonical (f : Fact) : M Fact := do
  let nodes := (← get).nodes
  return f.canonical (nodes[·]?)

/-- Add a line, and return its number. -/
def push (l : Line) : M Nat :=
  modifyGet fun s => (s.lines.size, { s with lines := s.lines.push l })

/-- Say a fact by a rule. -/
def say (rule : String) (f : Fact) (premises : List Nat) (args : List Arg := []) : M Nat := do
  push (.step rule (.fact (← canonical f)) premises args)

/-- Say a contradiction by a rule. -/
def sayFalse (rule : String) (premises : List Nat) (args : List Arg := []) : M Nat :=
  push (.step rule (.cover []) premises args)

/-- Say something for which there is no rule. It depends on all assumptions that are open, for all we know. -/
def missing (says : Says) (why : String) : M Nat := do
  push (.step "todo" says (← get).opened.reverse [.text why])

/-- What is known of a term, under the assumptions that are open. -/
def factsAt (t : Nat) : M (List (Fact × Nat)) := do
  let s ← get
  return s.assumed.getD t [] ++ s.facts.getD t []

def isLiteral (t : Nat) : M Bool := do
  return match ← node t with
    | some ⟨.int _, _⟩ | some ⟨.real _, _⟩ | some ⟨.bool _, _⟩ | some ⟨.word .., _⟩ | some ⟨.text (.literal _), _⟩ => true
    | _ => false

/-- The domain that the checker has for a term. -/
def domOf (t : Nat) : M Dom := do
  let s ← get
  return match s.cell with
    | some c => c.get t
    | none => s.root.get t

/-- The fact that a line says. -/
def factOf (line : Nat) : M Fact := do
  match ((← get).lines[line]?).bind Line.fact? with
  | some f => return f
  | none => failure

/-- An inequality that compares a term with a number as a bound of this term. Other facts stay the same. -/
def asBound (f : Fact) : M Fact := do
  let f ← canonical f
  let .holds i v := f | return f
  let numeral (t : Nat) : M (Option Rat) := return match ← node t with
    | some ⟨.int n, _⟩ => some n
    | some ⟨.real q, _⟩ => some q
    | _ => none
  match ← node i with
  | some ⟨.le, [a, b]⟩ => match ← numeral a, ← numeral b with
    | some n, none => return if v then .least b n.floor else .most b (n.floor - 1)
    | none, some n => return if v then .most a n.floor else .least a (n.floor + 1)
    | _, _ => return f
  | some ⟨.realLe, [a, b]⟩ => match ← numeral a, ← numeral b with
    | some q, none => return if v then .above b ⟨q, false⟩ else .below b ⟨q, true⟩
    | none, some q => return if v then .below a ⟨q, false⟩ else .above a ⟨q, true⟩
    | _, _ => return f
  | _ => return f

/-- Say a member of a cover because the others are excluded. -/
def selecting (f : Fact) (cover : Nat) (others : List Nat) : M Nat := do
  let f ← canonical f
  -- The rule `exclude` leaves out every member that a premise excludes. If a comparison of two numbers is taken
  -- as a bound, then it can be one of either number.
  let bound ← asBound f
  let isNumeral (t : Nat) : M Bool := return (← node t).any (·.op matches .int _ | .real _)
  let isAmbiguous (f : Fact) : M Bool := do
    let some ⟨op, [a, b]⟩ ← node f.term | return false
    return (op matches .le | .realLe) && (← isNumeral a) && (← isNumeral b)
  if ← others.anyM fun i => return (← isAmbiguous (← factOf i)) || (← asBound (← factOf i)).excludes bound then
    say "select" f (cover :: others) [.fact f]
  else say "exclude" f (cover :: others)

/-- A line that says a fact, if it is known, or follows from one other fact or from the constructors. -/
partial def need (f : Fact) : M Nat := do
  let f ← canonical f
  let known ← factsAt f.term
  if let some (_, i) := known.find? (·.1 == f) then return i
  if let some (_, i) := known.find? (·.1.implies f) then return ← say "weaken" f [i] [.fact f]
  match f, ← node f.term with
  | .holds _ b, some ⟨.bool c, _⟩ => if b == c then say "truth" f [] [.fact f] else failure
  | .bit _ k b, some ⟨.word _ n, _⟩ => if n.testBit k == b then say "evaluate" f [] [.fact f] else failure
  | .text _ s b, some ⟨.text (.literal r), _⟩ => if (s == r) == b then say "evaluate" f [] [.fact f] else failure
  | f, some ⟨.int n, _⟩ => ofLiteral f n
  | f, some ⟨.real q, _⟩ => ofLiteral f q
  | f, some ⟨.word _ n, _⟩ => ofLiteral f (n : Int)
  | .least _ n, some ⟨.text op, _⟩ => if op.range.lo.any (n ≤ ·) then say "text_range" f [] [.fact f] else failure
  | .most _ n, some ⟨.text op, _⟩ => if op.range.hi.any (· ≤ n) then say "text_range" f [] [.fact f] else failure
  | .least t n, _ =>
    let some (.word _) ← sortOf t | failure
    if n == 0 then say "word_low" f [] [.term (← mkNode .wordToInt [t])]
    else if n < 0 then say "weaken" f [← say "word_low" (.least t 0) [] [.term (← mkNode .wordToInt [t])]] [.fact f]
    else byBits known f n true
  | .most t n, _ =>
    let some (.word w) ← sortOf t | failure
    let top : Int := (2 ^ w - 1 : Nat)
    if n == top then say "word_high" f [] [.term (← mkNode .wordToInt [t])]
    else if top < n then
      say "weaken" f [← say "word_high" (.most t top) [] [.term (← mkNode .wordToInt [t])]] [.fact f]
    else byBits known f (top - n) false
  | .bit t k b, _ =>
    let some (.word w) ← sortOf t | failure
    let low := (known.findSome? fun (g, _) => if let .least _ n := g then some n else none).getD 0
    let high := (known.findSome? fun (g, _) => if let .most _ n := g then some n else none).getD (2 ^ w - 1 : Nat)
    let size : Int := (2 ^ k : Nat)
    unless low / size == high / size && (low / size % 2 == 1) == b do failure
    say "bit_of_number" f [← need (.least t low), ← need (.most t high)] [.fact f]
  | .built t d c true, n =>
    if let some ⟨.construct _ k, _⟩ := n then
      if c == k then return ← say "built" f [] [.fact f]
    -- All other constructors are ruled out.
    let mut others := []
    for k in List.range d.size do
      if k != c then
        let some (_, i) := known.find? (·.1 == .built t d k false) | failure
        others := i :: others
    let split ← push (.step "split" (.cover ((List.range d.size).map (.built t d · true))) [] [.term t])
    selecting f split others.reverse
  | _, _ => failure
where
  /-- A bound of a number for which the powers of two of some bits have to make up `least`. -/
  byBits (known : List (Fact × Nat)) (f : Fact) (least : Int) (one : Bool) : M Nat := do
    let bits := known.filterMap fun (g, line) => match g with
      | .bit _ k b => if b == one then some (k, line) else none
      | _ => none
    let bits := (bits.mergeSort fun x y => y.1 ≤ x.1).eraseDupsBy (·.1 == ·.1)
    unless least ≤ bits.foldl (fun sum (k, _) => sum + (2 ^ k : Nat)) (0 : Int) do failure
    say "number_of_bits" f (bits.map (·.2)) [.fact f]
  /-- A bound of a literal, if it is one. -/
  ofLiteral (f : Fact) (q : Rat) : M Nat := do
    let holds : Bool := match f with
      | .least _ n => n ≤ q
      | .most _ n => q ≤ n
      | .above _ l => if l.strict then l.value < q else l.value ≤ q
      | .below _ l => if l.strict then q < l.value else q ≤ l.value
      | _ => false
    unless holds do failure
    say "linear_goal" f [] [.fact f, .number 1, .numbers []]

/-- A line that says something that a fact excludes. -/
def against (f : Fact) : M Nat := do
  let f ← canonical f
  let known ← factsAt f.term
  match known.find? (·.1.excludes f) with
  | some (_, i) => return i
  | none => need f.opposite

/-- Add a fact to what is known. If it contradicts something, then that ends the refutation. -/
def learn (f : Fact) (line : Nat) : M Unit := do
  let f ← canonical f
  let known ← factsAt f.term
  if known.any (·.1.implies f) then return
  if let some (_, i) := known.find? (·.1.excludes f) then
    let r ← sayFalse "clash" [i, line]
    modify fun s => { s with refuted := s.refuted <|> some r }
  let insert (all : Store) : Store :=
    all.insert f.term ((f, line) :: (all.getD f.term []).filter fun (g, _) => !f.implies g)
  modify fun s => match s.cell with
    | some _ => { s with assumed := insert s.assumed }
    | none => { s with facts := insert s.facts }

/-- Intersect the domain of a term. -/
def meet (t : Nat) (d : Dom) : M Unit :=
  modify fun s => match s.cell with
    | some c => { s with cell := some (c.meet t d) }
    | none => { s with root := s.root.meet t d }

/-- A line that says a bound of a literal, if it is one. No assumption about it should be made, since `0 <= 0`
is a bound on both sides. -/
def obvious (f : Fact) : M (Option Nat) := do
  let f ← canonical f
  unless (← isLiteral f.term) && f matches .least .. | .most .. | .above .. | .below .. do return none
  some <$> attempt (need f) <|> return none

/-- Say a fact because its opposite, which `body` can use, leads to a contradiction. -/
def refuting (f : Fact) (body : Nat → M Nat) : M Nat := do
  let f ← canonical f
  if let some line ← obvious f then return line
  let start ← push (.assume f.opposite)
  let last ← body start
  let line ← push (.close start last f (.cover [f]))
  say "exclude" f [line]

/-- Do something while a fact is assumed that a line says. -/
def supposing (f : Fact) (line : Nat) (body : M Nat) : M Nat := attempt do
  let before := (← get).assumed
  let f ← canonical f
  modify fun s => { s with assumed := s.assumed.insert f.term ((f, line) :: s.assumed.getD f.term []) }
  let last ← body
  modify fun s => { s with assumed := before }
  return last

/-- The first of some computations that works. -/
def firstOf (options : List (M α)) : M α := options.foldr (· <|> ·) failure

/-! ## Equations -/

/-- Equations between terms, each with the line that says it. -/
abbrev Edges := List (Nat × Nat × Nat)

/-- The lines for the equations on a path between two terms. -/
partial def path (edges : Edges) (a b : Nat) : Option (List Nat) :=
  let rec go (front : List (Nat × List Nat)) (seen : Std.HashSet Nat) : Option (List Nat) :=
    if front.isEmpty then none
    else match front.find? (·.1 == b) with
      | some (_, lines) => some lines.reverse
      | none =>
        let (next, seen) := front.foldl (init := ([], seen)) fun (next, seen) (x, lines) =>
          edges.foldl (init := (next, seen)) fun (next, seen) (p, q, line) =>
            let (from_, to) := if p == x then (p, q) else (q, p)
            if from_ == x && !seen.contains to then ((to, line :: lines) :: next, seen.insert to) else (next, seen)
        go next seen
  go [(a, [])] {a}

/-- A line that says that two different terms are equal, and the equation. -/
def connect (edges : Edges) (a b : Nat) : M Nat := do
  let some lines := path edges a b | failure
  let e ← mkEq a b
  match lines with
  | [line] => if edges.contains (a, b, line) then return line
  | _ => pure ()
  say "chain" (.holds e true) lines [.fact (.holds e true)]

/-- Say that two terms with the same operator are equal, because their arguments are. -/
def congruence (edges : Edges) (a b : Nat) : M Nat := do
  let (some m, some n) := (← node a, ← node b) | failure
  let mut premises := []
  -- What says whether something is in a set is printed with the arguments in the other order.
  let pairs := m.args.zip n.args
  for (x, y) in if m.op == .member then pairs.reverse else pairs do
    -- The same pair is only needed once in a row, because the rule looks for it where terms differ.
    if x != y then premises := (← connect edges x y) :: premises
  -- These two are not operators of SMT-LIB. They are printed as terms that are too large for the rule.
  let own : Option String := match m.op with
    | .wordUnary .lowest _ => some "same_lowest"
    | .wordUnary .highest _ => some "same_highest"
    | _ => none
  if let some rule := own then return ← say rule (.holds (← mkEq a b) true) premises
  say "cong" (.holds (← mkEq a b) true) premises [.fact (.holds (← mkEq a b) true)]

/-- Say that a term is a literal, because it is at most and at least that. -/
def pin (t k : Nat) (premises : List Nat) : M Nat := do
  let value : Rat ← match ← node k with
    | some ⟨.int n, _⟩ => pure (n : Rat)
    | some ⟨.word _ n, _⟩ => pure (n : Rat)
    | some ⟨.real q, _⟩ => pure q
    | _ => failure
  -- The premises have to be bounds with just this value.
  for i in premises do
    let isEnd : Bool := match ← asBound (← factOf i) with
      | .least _ n | .most _ n => (n : Rat) == value
      | .above _ l | .below _ l => l == ⟨value, false⟩
      | _ => false
    unless isEnd do failure
  let e := Fact.holds (← mkEq t k) true
  match ← sortOf t with
  | some (.word _) => say "pin_word" e premises [.fact e]
  | _ => say "pin" e premises

/-- A sum of bit-vectors modulo `2 ^ w`, as `$word_modulo` of the signature makes it. If the factor of a smaller
bit-vector allows it, then the sum has what that is modulo a power of two. -/
def wordModulo (x : Linear) (w : Nat) : M Linear := do
  let { sorts, words, .. } ← get
  let x := x.wrap w
  let split := fun (t, (k : Int)) => match sorts.getD t none with
    | some (.word v) => v != w && k * (2 ^ v : Nat) % (2 ^ w : Nat) == 0
    | _ => false
  unless x.terms.any split do return x
  let start : Linear := { const := x.const }
  return (x.terms.foldl (init := start) fun sum (t, k) =>
    sum.add (if split (t, k) then (words.getD t (.term t)).scale k else { terms := [(t, k)] })).wrap w

/-- The difference of two bit-vectors as a sum, and their width. -/
def wordDifference (a b : Nat) : M (Linear × Nat) := do
  let some (.word w) ← sortOf a | failure
  let words := (← get).words
  return (← wordModulo ((words.getD a (.term a)).sub (words.getD b (.term b))) w, w)

/-- Say that two bit-vectors are equal because they are the same sum. -/
def sameWord (a b : Nat) : M Nat := do
  unless (← wordDifference a b).1 == {} do failure
  let e := Fact.holds (← mkEq a b) true
  say "same_word" e [] [.fact e]

/-- The literal that a bit-vector is because it is the same sum. -/
def constant (t : Nat) : M (Nat × Edges) := do
  let some (.word w) ← sortOf t | failure
  let sum ← wordModulo ((← get).words.getD t (.term t)) w
  unless sum.terms.isEmpty do failure
  let k ← mkNode (.word w (sum.const % (2 ^ w : Nat)).toNat) []
  let e ← mkEq t k
  return (k, [(t, k, ← say "same_word" (.holds e true) [] [.fact (.holds e true)])])

/-- The literal that a term is known to be, and an equation with that, unless the term is one. -/
partial def pinned (t : Nat) : M (Nat × Edges) := do
  if ← isLiteral t then return (t, [])
  if let some found ← (some <$> constant t) <|> return none then return found
  if let some ⟨.wordToInt, [a]⟩ ← node t then
    let (w, edges) ← pinned a
    let some ⟨.word _ n, _⟩ ← node w | failure
    let (known, value) := (← mkNode .wordToInt [w], ← mkNode (.int n) [])
    let e := Fact.holds (← mkEq known value) true
    let line ← say "evaluate" e [] [.fact e]
    if a == w then return (value, [(t, value, line)])
    return (value, [(t, known, ← congruence edges t known), (known, value, line)])
  let known := (← factsAt t).map (·.1)
  let equal (op : Op) (rule : String) (premises : List Nat) (args : Nat → List Arg) : M (Nat × Edges) := do
    let k ← mkNode op []
    let e ← mkEq t k
    return (k, [(t, k, ← say rule (.holds e true) premises (args e))])
  match ← sortOf t with
  | some .bool =>
    let option (b : Bool) : M (Nat × Edges) := do
      equal (.bool b) (if b then "pin_true" else "pin_false") [← need (.holds t b)] fun e => [.fact (.holds e true)]
    option true <|> option false
  | some .int | some (.word _) =>
    let ends (f : Fact) : Option Int := match f with
      | .least _ n => if known.any (· == .most t n) then some n else none
      | _ => none
    -- The sort of a bit-vector bounds its number too, and all of its bits can be known.
    let ofWord : Option Int := match ← sortOf t with
      | some (.word w) =>
        let top : Int := (2 ^ w - 1 : Nat)
        let bits (b : Bool) := (known.filterMap fun f => match f with
          | .bit _ k c => if c == b then some k else none
          | _ => none).eraseDups
        if known.any (match · with | .most _ n => n ≤ 0 | _ => false) then some 0
        else if known.any (match · with | .least _ n => top ≤ n | _ => false) then some top
        else if (bits true).length + (bits false).length == w then
          some ((bits true).foldl (fun n k => n + (2 ^ k : Nat)) 0)
        else none
      | _ => none
    let some n := known.findSome? ends <|> ofWord | failure
    let k ← match ← sortOf t with
      | some (.word w) => mkNode (.word w n.toNat) []
      | _ => mkNode (.int n) []
    return (k, [(t, k, ← pin t k [← need (.most t n), ← need (.least t n)])])
  | some .real =>
    let ends (f : Fact) : Option Rat := match f with
      | .above _ ⟨q, false⟩ => if known.any (· == .below t ⟨q, false⟩) then some q else none
      | _ => none
    let some q := known.findSome? ends | failure
    let k ← mkNode (.real q) []
    return (k, [(t, k, ← pin t k [← need (.below t ⟨q, false⟩), ← need (.above t ⟨q, false⟩)])])
  | some .string =>
    let value (known : Fact × Nat) : Option (Text × Nat) := match known with
      | (.text _ s true, i) => some (s, i)
      | _ => none
    let some (s, i) := (← factsAt t).findSome? value | failure
    let k ← mkNode (.text (.literal s)) []
    return (k, [(t, k, i)])
  | _ => failure

/-- Say that a choice equals one of its branches. -/
def branch (i : Nat) (value : Bool) : M (Nat × Nat) := do
  let some ⟨.ite, [c, a, b]⟩ ← node i | failure
  let x := if value then a else b
  let e ← mkEq i x
  let line ← say (if value then "branch_true" else "branch_false") (.holds e true) [← need (.holds c value)]
    [.fact (.holds e true)]
  return (x, line)

/-- The two terms that a link says are equal, and a line for that, if it holds. -/
def link (edges : Edges) : Link → M (Option (Nat × Nat × Nat))
  | .equation e => do
    let some ⟨.eq, [a, b]⟩ ← node e | failure
    return some (a, b, ← need (.holds e true))
  | .branch i => do
    let some ⟨.ite, [c, _, _]⟩ ← node i | failure
    let (x, line) ← branch i ((← domOf c).itv.isTrue)
    return some (i, x, line)
  | .value a b => do
    let (_, first) ← pinned a
    let (_, second) ← pinned b
    if a == b then return none
    return some (a, b, ← connect (first ++ second) a b)
  | .congruence a b => do
    if a == b then return none
    return some (a, b, ← congruence edges a b)
  | .swapped a b => do
    match ← node a, ← node b with
    | some ⟨.eq, [x, y]⟩, some ⟨.eq, [_, _]⟩ =>
      let c ← mkEq y x
      let e ← mkEq a c
      let flip ← say "flip" (.holds e true) [] [.fact (.holds e true)]
      if c == b then return some (a, b, flip)
      let rest ← congruence edges c b
      return some (a, b, ← connect [(a, c, flip), (c, b, rest)] a b)
    | some ⟨.mul, [x, y]⟩, some ⟨.mul, [_, _]⟩ =>
      let c ← mkNode .mul [y, x]
      let e ← mkEq a c
      let same ← say "same_polynomial" (.holds e true) [] [.fact (.holds e true)]
      if c == b then return some (a, b, same)
      let rest ← congruence edges c b
      return some (a, b, ← connect [(a, c, same), (c, b, rest)] a b)
    | _, _ => failure
  | .field i k => do
    let some ⟨.select d c j, [x]⟩ ← node i | failure
    let some ⟨.construct _ _, args⟩ ← node k | failure
    let some y := args[j]? | failure
    let direct ← mkNode (.select d c j) [k]
    let e ← mkEq direct y
    let line ← say "select_built" (.holds e true) [] [.fact (.holds e true)]
    if x == k then return some (i, y, line)
    let first ← congruence edges i direct
    return some (i, y, ← connect [(i, direct, first), (direct, y, line)] i y)
  | .argument a b j => do
    let some ⟨.construct .., xs⟩ ← node a | failure
    let some ⟨.construct .., ys⟩ ← node b | failure
    let (some x, some y) := (xs[j]?, ys[j]?) | failure
    if x == y || a == b then return none
    return some (x, y, ← say "same_field" (.holds (← mkEq x y) true) [← connect edges a b] [.number j])

/-- Lines for all links. -/
def edgesOf (links : List Link) : M Edges := do
  let mut edges := []
  for l in links do
    if let some e ← link edges l then edges := e :: edges
  return edges

/-- All that is known of a term, as facts about itself. -/
def factsOf (t : Nat) : M (List Fact) := do
  let known := (← factsAt t).map (·.1)
  let known := known.filter (·.term == t)
  match ← sortOf t with
  | some .bool => return known ++ [.holds t true, .holds t false]
  | srt => return known ++ Fact.ofDom srt t (← domOf t)

/-- Say that an equation is false, because something is known of one side that the other one cannot be. -/
def apart (e a b : Nat) : M Nat := do
  let left ← factsOf a
  let right ← factsOf b
  let options := left.flatMap fun f => (right.filter (f.on b).excludes).map fun g => do
    say "apart" (.holds e false) [← need f, ← need g] [.fact (.holds e true)]
  firstOf options

/-- Say why one of the two sides of an equation cannot be the number at the end of its interval. -/
def notEqual (e a b : Nat) (f : Fact) : M Nat := do
  let other := if f.term == a then b else a
  refuting f fun start => do
    -- The opposite of the fact is the one end, and the other one is known.
    let (k, edges) ← pinned other
    let rest ← match f.opposite with
      | .least t n => pin t k [← need (.most t n), start]
      | .most t n => pin t k [start, ← need (.least t n)]
      | .above t l => pin t k [← need (.below t l), start]
      | .below t l => pin t k [start, ← need (.above t l)]
      | .text .. => pure start
      | _ => failure
    let line ← connect ((f.term, k, rest) :: edges) a b
    sayFalse "clash" [line, ← need (.holds e false)]

/-! ## Linear arithmetic

The rules for sums make an inequality of each premise. If all of its terms are integers, they divide it by the
greatest common divisor of the coefficients and round its number. This computes the same, so that a step is
only printed if it is right, and to find out which weight a line has here if the checker has another multiple of
the same inequality. -/

/-- `sum ≥ 0`, or `sum > 0` if `strict`. -/
structure Inequality where
  sum : Quotient := {}
  strict : Bool := false

def sumOf (t : Nat) : M Quotient := return (← get).sums.getD t (.term t)

def subtract (x y : Quotient) : Quotient := x.add (y.scale (-1))

/-- All terms of an expression stand for integers. A string stands for its length. -/
def _root_.Eremos.Linear.isWhole (sorts : Array (Option Srt)) (x : Linear) : Bool :=
  x.terms.all fun (i, _) => (sorts.getD i none).any fun s => s.isNumber || s == .string

/-- By what the rules divide a sum. -/
def scaleOf (x : Quotient) : M Rat := do
  if x.sum.terms.isEmpty || !x.sum.isWhole (← get).sorts then return 1
  return mkRat x.sum.divisor x.den

/-- What the rules make of an inequality. -/
def Inequality.round (x : Inequality) : M Inequality := do
  if x.sum.sum.terms.isEmpty || !x.sum.sum.isWhole (← get).sorts then return x
  let y := x.sum.scale (1 / (← scaleOf x.sum))
  let c := mkRat y.sum.const y.den
  let c := if x.strict then -(-c).floor - 1 else c.floor
  return { sum := (Quotient.mk { y.sum with const := 0 } y.den).add (.const c) }

/-- A fact as an inequality, or as an equation, for which this is not negative and not positive. -/
def inequalityOf (f : Fact) : M (Inequality × Bool) := do
  let compare (a b : Quotient) (strict : Bool) : M (Inequality × Bool) := return ({ sum := subtract b a, strict }, false)
  match ← canonical f with
  | .least t n => compare (.const n) (← sumOf t) false
  | .most t n => compare (← sumOf t) (.const n) false
  | .above t l => compare (.const l.value) (← sumOf t) l.strict
  | .below t l => compare (← sumOf t) (.const l.value) l.strict
  | .holds i b => match ← node i, b with
    | some ⟨.le, [a, c]⟩, true | some ⟨.realLe, [a, c]⟩, true => compare (← sumOf a) (← sumOf c) false
    | some ⟨.le, [a, c]⟩, false | some ⟨.realLe, [a, c]⟩, false => compare (← sumOf c) (← sumOf a) true
    | some ⟨.wordLt, [a, c]⟩, true => compare (← sumOf a) (← sumOf c) true
    | some ⟨.wordLt, [a, c]⟩, false => compare (← sumOf c) (← sumOf a) false
    | some ⟨.eq, [a, c]⟩, true =>
      -- The sum of a bit-vector is its number, and that of a string its length.
      if (← sortOf a) matches some (.word _) | some .string then failure
      return ({ sum := subtract (← sumOf c) (← sumOf a) }, true)
    | _, _ => failure
  | _ => failure

/-- Premises of the rules for sums, each with its weight. -/
abbrev Weights := List (Nat × Rat)

/-- The sum of some lines with weights. -/
def total (premises : Weights) : M Inequality := do
  let mut all : Inequality := {}
  for (line, w) in premises do
    let (x, isEquation) ← inequalityOf (← factOf line)
    if !isEquation && w < 0 then failure
    let x ← if isEquation then pure x else x.round
    all := { sum := all.sum.add (x.sum.scale w), strict := all.strict || (x.strict && w != 0) }
  return all

def Inequality.isFalse (x : Inequality) : Bool := match x.sum.const? with
  | some c => c < 0 || (x.strict && c == 0)
  | none => false

/-- The premises that can matter: not those that compare two numbers, unless they are false. -/
def relevant (premises : Weights) : M Weights := do
  (premises.filter (·.2 != 0)).filterM fun (line, _) => do
    let (x, isEquation) ← inequalityOf (← factOf line)
    return !x.sum.sum.terms.isEmpty || x.isFalse || (isEquation && x.sum.sum.const != 0)

/-- Say that lines contradict each other. -/
def sumFalse (premises : Weights) : M Nat := do
  let premises ← relevant premises
  unless (← total premises).isFalse do failure
  sayFalse "linear" (premises.map (·.1)) [.numbers (premises.map (·.2))]

/-- Say a fact because lines contradict its opposite. -/
def linear (f : Fact) (premises : Weights) : M Nat := do
  let f ← canonical f
  let premises ← relevant premises
  let sum ← total premises
  let (x, isEquation) ← inequalityOf f.opposite
  if isEquation then failure
  let x ← x.round
  if x.sum.sum.terms.isEmpty then
    -- The fact is true or false whatever the terms are. The checker does not round it.
    if sum.isFalse then return (← say "linear_goal" f (premises.map (·.1)) [.fact f, .number 0, .numbers (premises.map (·.2))])
    unless x.isFalse do failure
    return (← say "linear_goal" f [] [.fact f, .number 1, .numbers []])
  -- The weight for which the terms cancel.
  let weight : Rat ← match x.sum.sum.terms with
    | [] => failure
    | (i, a) :: _ => match sum.sum.sum.terms.find? (·.1 == i) with
      | some (_, b) => pure (-(mkRat b sum.sum.den) / mkRat a x.sum.den)
      | none => failure
  if weight < 0 then failure
  let all : Inequality :=
    { sum := sum.sum.add (x.sum.scale weight), strict := sum.strict || (x.strict && weight != 0) }
  unless all.isFalse do failure
  say "linear_goal" f (premises.map (·.1)) [.fact f, .number weight, .numbers (premises.map (·.2))]

/-- For a line that says that two words are equal, one that says it of their numbers. -/
def numbers (line : Nat) : M Nat := do
  let .holds e true ← factOf line | return line
  let some ⟨.eq, [a, b]⟩ ← node e | return line
  let some (.word _) ← sortOf a | return line
  let e := Fact.holds (← mkEq (← mkNode .wordToInt [a]) (← mkNode .wordToInt [b])) true
  say "cong" e [line] [.fact e]

/-- Put the numbers of the arguments for those of operators on bit-vectors that the checker sees as sums. Each
equation comes with the number that it is multiplied with. -/
partial def unfolded (y : Quotient) (added : Weights := []) : M (Quotient × Weights) := do
  if added.length > 100 then return (y, added)
  for (t, c) in y.sum.terms do
    if let some n ← node t then
      let more : Option Nat ← (do
        let e ← match n with
          | ⟨.zeroExtend _, [a]⟩ => mkNode .wordToInt [a]
          | ⟨.wordUnary .not w, [a]⟩ =>
            mkNode .add [← mkNode (.int (2 ^ w - 1 : Nat)) [],
              ← mkNode .mul [← mkNode (.int (-1)) [], ← mkNode .wordToInt [a]]]
          | ⟨.concat w, [a, b]⟩ =>
            mkNode .add [← mkNode .mul [← mkNode (.int (2 ^ w : Nat)) [], ← mkNode .wordToInt [a]], ← mkNode .wordToInt [b]]
          | _ => failure
        let same := Fact.holds (← mkEq (← mkNode .wordToInt [t]) e) true
        return some (← say "operator_number" same [] [.fact same])) <|> return none
      if let some line := more then
        let (x, _) ← inequalityOf (← factOf line)
        let c : Rat := mkRat c y.den
        return ← unfolded (y.add (x.sum.scale c)) ((line, c) :: added)
  return (y, added)

/-- A term for an expression. -/
def ofLinear (x : Linear) : M Nat := do
  let mut sum ← mkNode (.int x.const) []
  for (t, a) in x.terms do
    let t ← match ← sortOf t with
      | some (.word _) => mkNode .wordToInt [t]
      | _ => pure t
    sum ← mkNode .add [sum, ← mkNode .mul [← mkNode (.int a) [], t]]
  return sum

/-- What a line has to be multiplied with to be `w` times an inequality of the checker. -/
def weigh (line : Nat) (checked : Linear) (w : Rat) : M Weights := do
  let line ← numbers line
  let (x, isEquation) ← inequalityOf (← factOf line)
  let y ← if isEquation then pure x else x.round
  let (z, added) ← unfolded y.sum
  let y := { y with sum := z }
  -- Terms can be the same here that are different for the checker.
  let mut sum : Quotient := .const checked.const
  for (i, a) in checked.terms do sum := sum.add ((← sumOf i).scale a)
  let number (x : Quotient) : Rat := mkRat x.sum.const x.den
  if sum.sum.terms.isEmpty && 0 ≤ sum.sum.const then return []
  let ratio (x : Quotient) : M Rat := do
    match sum.sum.terms with
    | [] => if x.sum.terms.isEmpty && x.sum.const != 0 then return number sum / number x else failure
    | (i, a) :: _ =>
      let some (_, b) := x.sum.terms.find? (·.1 == i) | failure
      return mkRat a sum.den / mkRat b x.den
  let r ← ratio y.sum
  -- An equation is not rounded. If that matters, it has to be made an inequality first.
  if !isEquation || number y.sum * r == number sum then
    return (line, w * r) :: added.map fun (i, c) => (i, w * r * c)
  if !added.isEmpty then
    let f := Fact.least (← ofLinear checked) 0
    return [(← linear f ((line, r) :: added.map fun (i, c) => (i, r * c)), w)]
  let .holds e _ ← factOf line | failure
  let some ⟨.eq, [a, b]⟩ ← node e | failure
  let op := if (← sortOf a) == some .real then .realLe else .le
  let le ← mkNode op (if 0 < r then [a, b] else [b, a])
  let line ← linear (.holds le true) [(line, if 0 < r then 1 else -1)]
  let (x, _) ← inequalityOf (← factOf line)
  return [(line, w * (← ratio (← x.round).sum))]

/-- The bit-vector whose number a term is, and its width. -/
def wordOf (t : Nat) : M (Option (Nat × Nat)) := do
  let x := (← canonical (.least t 0)).term
  return match ← sortOf x with
    | some (.word w) => some (x, w)
    | _ => none

/-- What is known of a term on one side, unless it is a literal, and then the rules know it. The weight is for
`k` times this. -/
def bound (t : Nat) (upper : Bool) (k : Rat := 1) : M Weights := do
  if ← isLiteral t then return []
  let found := (← factsAt (← canonical (.least t 0)).term).find? fun (f, _) => match f with
    | .least .. | .above .. => !upper
    | .most .. | .below .. => upper
    | _ => false
  match found, ← wordOf t with
  | some (_, i), _ => return [(i, k * (← scaleOf (← sumOf t)))]
  | none, some (x, w) => return [(← need (if upper then .most x (2 ^ w - 1 : Nat) else .least x 0), k)]
  | none, none => failure

/-- A fact about a comparison as a premise. -/
def compared (i : Nat) (b : Bool) : M Weights := do
  let line ← need (.holds i b)
  match ← node i with
  | some ⟨.le, [x, y]⟩ | some ⟨.realLe, [x, y]⟩ | some ⟨.wordLt, [x, y]⟩ =>
    return [(line, ← scaleOf (subtract (← sumOf x) (← sumOf y)))]
  | _ => failure

/-- An equation of a product with a number as one of its arguments, and the same product with a literal. This is
nothing if they are the same. -/
def multiple (i : Nat) (op : Op) (a b : Nat) (n : Nat) (first : Bool) : M (Option Nat) := do
  let x := if first then a else b
  if x == n then return none
  let (m, edges) ← pinned x
  if m != n then failure
  let j ← mkNode op (if a == b then [n, n] else if first then [n, b] else [a, n])
  return some (← congruence edges i j)

/-- A quotient by a number, and what its rules say. -/
def divided (i a : Nat) (k : Int) (upper : Bool) : M Nat := do
  let product ← mkNode .mul [← mkNode (.int k) [], i]
  if upper then
    let sum ← mkNode .add [product, ← mkNode (.int (k.natAbs - 1)) []]
    say "div_high" (.holds (← mkNode .le [a, sum]) true) [] [.term i]
  else say "div_low" (.holds (← mkNode .le [product, a]) true) [] [.term i]

/-- What `to_int` says about its argument. -/
def floorBound (i a : Nat) (upper : Bool) : M Nat := do
  let r ← mkNode .toReal [i]
  if upper then say "floor_low" (.holds (← mkNode .realLe [r, a]) true) [] [.term i]
  else
    -- `a < r + 1` is the opposite of `r + 1 ≤ a`.
    let sum ← mkNode .realAdd [r, ← mkNode (.real 1) []]
    say "floor_high" (.holds (← mkNode .realLe [sum, a]) false) [] [.term i]

/-- The equation of `a` and `n * (a / b)`, where `b` is known to be the literal `n`. -/
def quotient (i a b n : Nat) : M (Nat × Nat × Nat) := do
  let j ← mkNode .realDiv [a, n]
  let product ← mkNode .realMul [n, j]
  let line ← say "divided" (.holds (← mkEq a product) true) [] [.term j]
  match ← multiple i .realDiv a b n false with
  | none => return (a, product, line)
  | some same =>
    let c ← mkNode .realMul [n, i]
    let all := [(c, product, ← congruence [(i, j, same)] c product), (a, product, line)]
    return (a, c, ← connect all a c)

/-- Lines that imply together `w` times the inequality of a source, after it is rounded. -/
partial def source (p : Problem) (t : Tables) (get : Nat → Dom) (w : Rat) (s : Source) : M Weights := do
  let some x := inequality p t.sorts t.linears get s | return []
  let x := x.tighten
  if x.terms.isEmpty && 0 ≤ x.const then return []
  match s with
  | .bound i k upper => weigh (← need (if upper then .most i k else .least i k)) x w
  | .relation i upper => do
    match ← node i with
    | some ⟨.le, _⟩ => weigh (← need (.holds i ((get i).itv.isTrue))) x w
    | some ⟨.eq, _⟩ => weigh (← need (.holds i true)) x w
    | some ⟨.ite, [c, _, _]⟩ => weigh (← branch i ((get c).itv.isTrue)).2 x w
    | some ⟨.div k, [a]⟩ => weigh (← divided i a k upper) x w
    | some ⟨.wordLt, _⟩ => weigh (← need (.holds i ((get i).itv.isTrue))) x w
    | some ⟨.wordBinary .and _, [a, b]⟩ => weigh (← ordered i (if upper then a else b)) x w
    | some ⟨.wordBinary .or _, [a, b]⟩ => weigh (← ordered (if upper then a else b) i) x w
    | some ⟨.wordBinary .urem _, [a, _]⟩ | some ⟨.wordBinary .lshr _, [a, _]⟩ => weigh (← ordered i a) x w
    | _ => failure
  | .multiple i k first _ => do
    let some ⟨.mul, [a, b]⟩ ← node i | failure
    match ← multiple i .mul a b (← mkNode (.int k) []) first with
    | none => return []
    | some line => weigh line x w
  | .corner i k m upper₁ upper₂ => do
    let some ⟨.mul, [a, b]⟩ ← node i | failure
    let first ← need (if upper₁ then .most a k else .least a k)
    let second ← need (if upper₂ then .most b m else .least b m)
    let product (c : Int) (t : Nat) : M Nat := do mkNode .mul [← mkNode (.int c) [], t]
    let sum ← mkNode .add [← product m a, ← product k b]
    let sum ← mkNode .add [sum, ← mkNode (.int (-(k * m))) []]
    let le ← mkNode .le (if upper₁ == upper₂ then [sum, i] else [i, sum])
    weigh (← say "corner" (.holds le true) [first, second] [.term a, .term b]) x w
  | .square i k => do
    let some ⟨.mul, [a, _]⟩ ← node i | failure
    let sum ← mkNode .add
      [← mkNode .mul [← mkNode (.int (2 * k + 1)) [], a], ← mkNode (.int (-(k * (k + 1)))) []]
    weigh (← say "square" (.holds (← mkNode .le [sum, i]) true) [] [.term i, .number k]) x w
  | .equal ls a b => do weigh (← connect (← edgesOf ls) a b) x w
  | .add v y z => do
    -- A sum that is rounded is an inequality of its own.
    let some rest := inequality p t.sorts t.linears get z | failure
    let premises := (← source p t get v y) ++ (← source p t get (if rest.divisor == 0 then 1 else rest.divisor) z)
    return [(← linear (.least (← ofLinear x) 0) premises, w)]
  | .times y z _ => do
    -- The product before it is rounded.
    let some x := inequality p t.sorts t.linears get s | failure
    let sum ← ofLinear x
    let line ← say "multiply" (.least sum 0) [← single y, ← single z] [.fact (.least sum 0)]
    weigh line x.tighten w
  | .zero => return []
where
  /-- The number of a bit-vector is at most that of another one because of the operator. -/
  ordered (a b : Nat) : M Nat := do
    let le := Fact.holds (← mkNode .le [← mkNode .wordToInt [a], ← mkNode .wordToInt [b]]) true
    say "word_order" le [] [.fact le]
  /-- A line that says the inequality of a source, and not that of an equation. -/
  single (s : Source) : M Nat := do
    let some x := inequality p t.sorts t.linears get s | failure
    match ← source p t get 1 s with
    | [(line, _)] =>
      let (y, isEquation) ← inequalityOf (← factOf line)
      if !isEquation && y.sum == { sum := x } then return line
      linear (.least (← ofLinear x) 0) [(line, 1)] <|> linear (.least (← ofLinear x) 0) [(line, -1)]
    | [] => linear (.least (← ofLinear x) 0) []
    | _ => failure

/-- The same for real numbers. -/
def realSource (p : Problem) (t : Tables) (get : Nat → Dom) (w : Rat) (s : RealSource) : M Weights := do
  let some x := realInequality p t.sorts t.linears t.quotients get s | return []
  let x := x.round t.sorts
  if x.sum.terms.isEmpty && 0 ≤ x.sum.const && !x.strict then return []
  match s with
  | .integer s => source p t get w s
  | .bound i l upper => weigh (← need (if upper then .below i l else .above i l)) x.sum w
  | .relation i upper => do
    match ← node i with
    | some ⟨.realLe, _⟩ => weigh (← need (.holds i ((get i).itv.isTrue))) x.sum w
    | some ⟨.eq, _⟩ => weigh (← need (.holds i true)) x.sum w
    | some ⟨.ite, [c, _, _]⟩ => weigh (← branch i ((get c).itv.isTrue)).2 x.sum w
    | some ⟨.floor, [a]⟩ => weigh (← floorBound i a upper) x.sum w
    | _ => failure
  | .multiple i k first _ => do
    let n ← mkNode (.real k) []
    match ← node i with
    | some ⟨.realMul, [a, b]⟩ =>
      match ← multiple i .realMul a b n first with
      | none => return []
      | some line => weigh line x.sum w
    | some ⟨.realDiv, [a, b]⟩ => weigh (← quotient i a b n).2.2 x.sum w
    | _ => failure
  | .equal ls a b => do weigh (← connect (← edgesOf ls) a b) x.sum w
  | _ => failure

/-! ### Products -/

/-- A term as a sum of products, as the program `$expand` of the signature makes it. -/
partial def expanded (nodes : Array Node) (i : Nat) : Fraction :=
  let get := expanded nodes
  match nodes[i]? with
  | some ⟨.int k, _⟩ => .const k
  | some ⟨.real q, _⟩ => .const q
  | some ⟨.add, [a, b]⟩ | some ⟨.realAdd, [a, b]⟩ => (get a).add (get b)
  | some ⟨.mul, [a, b]⟩ | some ⟨.realMul, [a, b]⟩ => (get a).mul (get b)
  | some ⟨.toReal, [a]⟩ => get a
  | some ⟨.wordToInt, [a]⟩ => .term a
  | _ => .term i

def expandedSum (x : Quotient) : M Fraction := do
  let nodes := (← get).nodes
  let sum := x.sum.substitute (expanded nodes)
  return sum.mul (.const (mkRat 1 x.den))

/-- What the rules for products make of an inequality: it is not rounded, but `a > b` is `a - b - 1 ≥ 0` for
integers. Also says whether the numbers are integers. -/
def positiveOf (line : Nat) : M (Inequality × Bool) := do
  let f ← factOf line
  let (x, isEquation) ← inequalityOf f
  if isEquation then failure
  let compared ← match ← canonical f with
    | .holds i _ => match ← node i with
      | some ⟨_, a :: _⟩ => sortOf a
      | _ => failure
    | f => sortOf f.term
  let isInteger := compared != some .real
  return (if isInteger && x.strict then { sum := x.sum.add (.const (-1)) } else { x with strict := x.strict && !isInteger }, isInteger)

/-- A term for a sum. -/
def ofSum (x : Quotient) (isInteger : Bool) : M Nat := do
  if isInteger && x.den == 1 then return ← ofLinear x.sum
  let number (a : Int) : M Nat := mkNode (.real (mkRat a x.den)) []
  let mut sum ← number x.sum.const
  for (t, a) in x.sum.terms do
    let t ← match ← sortOf t with
      | some .int => mkNode .toReal [t]
      | some .real => pure t
      | _ => failure
    sum ← mkNode .realAdd [sum, ← mkNode .realMul [← number a, t]]
  return sum

/-- The fact that a term is not negative, or that it is positive. -/
def signFact (t : Nat) (strict : Bool := false) : M Fact := do
  if (← sortOf t) == some .real then
    if strict then return .holds (← mkNode .realLe [t, ← mkNode (.real 0) []]) false
    return .above t ⟨0, false⟩
  return .least t 0

/-- The product of two terms. If one of them is real, then so is this. -/
def mulTerms (a b : Nat) : M Nat := do
  let real (t : Nat) : M Nat := do if (← sortOf t) == some .real then return t else mkNode .toReal [t]
  if (← sortOf a) == some .real || (← sortOf b) == some .real then mkNode .realMul [← real a, ← real b]
  else mkNode .mul [a, b]

/-- A line for a source, which can be about products. -/
partial def productLine (p : Problem) (t : Tables) (get : Nat → Dom) (s : RealSource) : M Nat := do
  match s with
  | .times x y =>
    let (first, second) := (← productLine p t get x, ← productLine p t get y)
    let ((u, m), (v, n)) := (← positiveOf first, ← positiveOf second)
    let strict := u.strict && v.strict
    let f ← signFact (← mulTerms (← ofSum u.sum m) (← ofSum v.sum n)) strict
    say (if strict then "multiply_strict" else "multiply") f [first, second] [.fact f]
  | .square x =>
    let isInteger ← x.terms.allM fun (t, _) => return (← sortOf t) != some .real
    let a ← ofSum (.mk x 1) isInteger
    say "square_low" (← signFact (← mulTerms a a)) [] [.term a, .term a]
  | .cancel x y z =>
    let (first, second) := (← productLine p t get x, ← productLine p t get y)
    let (u, m) ← positiveOf first
    let isInteger ← z.terms.allM fun (t, _) => return (← sortOf t) != some .real
    let b ← ofSum (.mk z 1) isInteger
    let f ← signFact (← mulTerms (← ofSum u.sum m) b)
    say "multiply_zero" f [first, second] [.term b, .fact f]
  | s =>
    let some x := realInequality p t.sorts t.linears t.quotients get s | failure
    let x := x.round t.sorts
    let [(line, w)] ← realSource p t get 1 s | failure
    let (_, isEquation) ← inequalityOf (← factOf line)
    if !isEquation then
      let mut sum : Quotient := .const x.sum.const
      for (i, a) in x.sum.terms do sum := sum.add ((← sumOf i).scale a)
      let (y, _) ← positiveOf line
      if y.strict == x.strict && (y.sum.scale w).add (sum.scale (-1)) == {} then return line
    -- The checker rounds an inequality before it multiplies.
    let isInteger ← x.sum.terms.allM fun (t, _) => return (← sortOf t) != some .real
    linear (← signFact (← ofSum (.mk x.sum 1) isInteger) x.strict) [(line, w)]

/-- Why a sum of products of inequalities with weights is false. -/
def explainProducts (p : Problem) (t : Tables) (get : Nat → Dom) (weights : List (Nat × RealSource)) : M Nat := do
  let inequality := realInequality p t.sorts t.linears t.quotients get
  let fraction (a : Nat) : Fraction := t.fractions.get.getD a (.term a)
  let mut premises : Weights := []
  let mut sum : Fraction := {}
  let mut strict := false
  for (w, s) in weights do
    if w != 0 then
      let some checked := signOf t.sorts fraction inequality s | failure
      -- It does not matter if it holds for all numbers.
      let isTrivial : Bool := match checked.sum with
        | [] => !checked.strict
        | [([], a)] => 0 ≤ a
        | _ => false
      unless isTrivial do
        let line ← productLine p t get s
        let (x, _) ← inequalityOf (← factOf line)
        let x ← x.round
        let said ← expandedSum x.sum
        -- By what the line has to be multiplied to say the same as the source.
        let ratio : Rat ← match checked.sum.find? fun (m, _) => !m.isEmpty with
          | none => pure 1
          | some (m, a) => match said.sum.find? (·.1 == m) with
            | some (_, b) => pure ((a : Rat) / mkRat b said.den)
            | none => failure
        if ratio < 0 then failure
        premises := premises ++ [(line, w * ratio)]
        sum := sum.add (said.mul (.const (w * ratio)))
        strict := strict || x.strict
  let isFalse : Bool := match sum.sum with
    | [] => strict
    | [([], a)] => a < 0
    | _ => false
  unless isFalse do failure
  sayFalse "products" (premises.map (·.1)) [.numbers (premises.map (·.2))]

/-- Say a fact about one term because of a line that says it about another one that is equal to it. -/
def transferLine (equation : Nat) (f : Fact) (source : Nat) : M Nat := do
  if let some line ← obvious f then return line
  -- It would not be clear on which side of a comparison of two numbers the term is.
  if (← isLiteral f.term) && f matches .least .. | .most .. | .above .. | .below .. then
    return ← linear f [(equation, 1), (source, 1)] <|> linear f [(equation, -1), (source, 1)]
  say "move" f [equation, source] [.fact f]

/-- Say about one term what is known of another one that is equal to it. -/
def transfer (equation : Nat) (f : Fact) (other : Nat) : M Nat := do
  -- A bound that is a literal follows from the equation alone.
  let isNumber := match ← sortOf f.term with
    | some .int | some .real => true
    | _ => false
  if isNumber && (← isLiteral other) && f matches .least .. | .most .. | .above .. | .below .. then
    return ← linear f [(equation, 1)] <|> linear f [(equation, -1)]
  let source ← need (f.on other)
  if isNumber && (← isLiteral f.term) then return ← transferLine equation f source
  if (← canonical f) == (← canonical (f.on other)) then return source
  say "move" f [equation, source] [.fact f]

/-! ## Covers -/

/-- Whether there is a contradiction in what is known now. -/
def isRefuted : M Bool := return (← get).refuted.isSome

def refute (line : Nat) : M Unit := modify fun s => { s with refuted := s.refuted <|> some line }

/-- Say a cover: assume the opposite of each member, and let `body` find a contradiction. Members that it
does not need are left out. -/
def sayCover (c : Cover) (members : List Fact) (body : M Unit) : M (Nat × List Fact) := attempt do
  for f in members do
    if let some line ← obvious f then return (line, [f])
  let s ← get
  let start := s.lines.size
  let outer := (s.cell, s.assumed, s.refuted, s.opened)
  modify fun s =>
    let inner := s.cell.getD { root := s.root, empty := s.root.empty }
    { s with
      cell := some (c.foldl (fun cell (t, d) => cell.meet t ((cell.get t).complement d)) inner), refuted := none }
  let mut opened := []
  for f in members do
    unless ← isRefuted do
      let line ← push (.assume f.opposite)
      opened := (f, line) :: opened
      modify fun s => { s with opened := line :: s.opened }
      learn f.opposite line
  unless ← isRefuted do body
  let some last := (← get).refuted | failure
  modify fun s => { s with cell := outer.1, assumed := outer.2.1, refuted := outer.2.2.1, opened := outer.2.2.2 }
  let needed := Line.needed (← get).lines last start
  let mut line := last
  let mut kept := []
  for (f, i) in opened do
    if needed.getD (i - start) false then
      kept := f :: kept
      line ← push (.close i line f (.cover kept))
  return (line, kept)

end Eremos.Cover.Explain
