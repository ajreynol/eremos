import Eremos.Cover.Check
import Eremos.LinearReal
import Eremos.Proof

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

/-- A node as a sum, as the rules for sums have it. Words stand for their numbers. -/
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
  | _, _ => .term i

/-- A bit-vector as a sum that equals its number, as the program `$exact_sum` of the signature makes it. -/
partial def exactWord (nodes : Nat → Option Node) (i : Nat) : Linear := match nodes i with
  | some ⟨.word _ k, _⟩ => { const := k }
  | some ⟨.zeroExtend _, [a]⟩ => exactWord nodes a
  | some ⟨.concat w, [a, b]⟩ => (((exactWord nodes a).scale (2 ^ w : Nat)).add (exactWord nodes b)).orTerm i
  | _ => .term i

/-- A bit-vector as a sum modulo a power of two, as the program `$word_sum` of the signature makes it. Two of these
are only compared, so a term can stay as it is where the program goes on. -/
def wordOfNode (index : Std.HashMap Node Nat) (nodes : Nat → Option Node) (get : Nat → Linear) (i : Nat) (n : Node) :
    Linear :=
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
  | .intToWord _, [a] => match nodes a with
    | some ⟨.int k, _⟩ => { const := k }
    | _ => .term i
  | _, _ => exactWord nodes i

/-- The index of a node, which is added if there is none. -/
def mkNode (op : Op) (args : List Nat) : M Nat := do
  let s ← get
  if let some i := s.index[(⟨op, args⟩ : Node)]? then return i
  let srt := (args.mapM fun a => s.sorts.getD a none).bind op.sort
  let i := s.nodes.size
  let sum := sumOfNode s.index (s.nodes[·]?) (fun a => s.sums.getD a (.term a)) i ⟨op, args⟩
  let word := wordOfNode s.index (s.nodes[·]?) (fun a => s.words.getD a (.term a)) i ⟨op, args⟩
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
    | some ⟨.int _, _⟩ | some ⟨.real _, _⟩ | some ⟨.bool _, _⟩ | some ⟨.word .., _⟩ => true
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
  -- The rule `exclude` leaves out every member that a premise excludes.
  let bound ← asBound f
  if ← others.anyM fun i => return (← asBound (← factOf i)).excludes bound then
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

/-- Say that two bit-vectors are equal because they are the same sum. -/
def sameWord (a b : Nat) : M Nat := do
  let some (.word w) ← sortOf a | failure
  let words := (← get).words
  unless ((words.getD a (.term a)).sub (words.getD b (.term b))).wrap w == {} do failure
  let e := Fact.holds (← mkEq a b) true
  say "same_word" e [] [.fact e]

/-- The literal that a bit-vector is because it is the same sum. -/
def constant (t : Nat) : M (Nat × Edges) := do
  let some (.word w) ← sortOf t | failure
  let sum := ((← get).words.getD t (.term t)).wrap w
  unless sum.terms.isEmpty do failure
  let k ← mkNode (.word w (sum.const % (2 ^ w : Nat)).toNat) []
  let e ← mkEq t k
  return (k, [(t, k, ← say "same_word" (.holds e true) [] [.fact (.holds e true)])])

/-- The literal that a term is known to be, and an equation with that, unless the term is one. -/
def pinned (t : Nat) : M (Nat × Edges) := do
  if ← isLiteral t then return (t, [])
  if let some found ← (some <$> constant t) <|> return none then return found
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

/-- By what the rules divide a sum. -/
def scaleOf (x : Quotient) : M Rat := do
  if x.sum.terms.isEmpty || !x.sum.isInteger (← get).sorts then return 1
  return mkRat x.sum.divisor x.den

/-- What the rules make of an inequality. -/
def Inequality.round (x : Inequality) : M Inequality := do
  if x.sum.sum.terms.isEmpty || !x.sum.sum.isInteger (← get).sorts then return x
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
      if let some (.word _) ← sortOf a then failure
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
  let .holds e _ ← factOf line | failure
  let some ⟨.eq, [a, b]⟩ ← node e | failure
  let op := if (← sortOf a) == some .real then .realLe else .le
  let le ← mkNode op (if 0 < r then [a, b] else [b, a])
  let line ← linear (.holds le true) [(line, if 0 < r then 1 else -1)]
  let (x, _) ← inequalityOf (← factOf line)
  return [(line, w * (← ratio (← x.round).sum))]

/-- A term for an expression. -/
def ofLinear (x : Linear) : M Nat := do
  let mut sum ← mkNode (.int x.const) []
  for (t, a) in x.terms do
    let t ← match ← sortOf t with
      | some (.word _) => mkNode .wordToInt [t]
      | _ => pure t
    sum ← mkNode .add [sum, ← mkNode .mul [← mkNode (.int a) [], t]]
  return sum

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
  | ⟨.quotient, [a, b]⟩ => byLiteral a b .div
  | ⟨.remainder, [a, b]⟩ => byLiteral a b .mod
  | _ => failure
where
  /-- The term is not negative. -/
  zero : M Fact := do
    return if (← sortOf i) == some .real then .above i ⟨0, false⟩ else .least i 0
  /-- What is known of the operator for dividing by a literal, if the divisor is known. -/
  byLiteral (a b : Nat) (op : Int → Op) : M Nat := do
    let (n, edges) ← pinned b
    let some ⟨.int k, _⟩ ← node n | failure
    let j ← mkNode (op k) [a]
    let e ← mkEq i j
    let same ← say (if edges.isEmpty then "chain" else "cong") (.holds e true) (edges.map (·.2.2)) [.fact (.holds e true)]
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
  unless ((words.getD t (.term t)).sub flat).wrap w == {} do failure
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
    let sum := ((← get).words.getD i (.term i)).wrap w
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
      -- What is known of a quotient of which this is the remainder.
      if let ⟨.mod _, [d]⟩ := m then
        if let some ⟨.div k, [a]⟩ ← node d then
          for upper in [false, true] do
            let q := (← endOf a upper).1.floor / k
            let g := if upper then Fact.most d q else .least d q
            assume g (← explainArithmetic d ⟨.div k, [a]⟩ g)
      through i j f (fun g line => linear g [(same, 1), (line, 1)] <|> linear g [(same, -1), (line, 1)])
        (explainArithmetic j m)
  firstOf [constant, sums, orders, byNumber]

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
  firstOf [explainNumber i n f, explainBits i n f, inside, known]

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
    explainAny i n f <|> byOrder f <|> ofConstant f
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

/-- Whether there is a contradiction in what is known now. -/
def isRefuted : M Bool := return (← get).refuted.isSome

def refute (line : Nat) : M Unit := modify fun s => { s with refuted := s.refuted <|> some line }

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

/-- An equation of two bit-vectors that differ by a number, or its opposite. -/
def bySums (e : Nat) (v : Bool) : M Nat := do
  let some ⟨.eq, [a, b]⟩ ← node e | failure
  let some (.word w) ← sortOf a | failure
  let words := (← get).words
  let difference := ((words.getD a (.term a)).sub (words.getD b (.term b))).wrap w
  unless difference.terms.isEmpty && v == (difference.const == 0) do failure
  let f := Fact.holds e v
  say (if v then "same_word" else "different_words") f [] [.fact f]

/-- Say an equation of two bit-vectors, or its opposite, because of others. Each line has the number that it is
multiplied with. -/
def combination (e : Nat) (v : Bool) (premises : List (Nat × Int)) : M Nat := do
  let difference (e : Nat) : M (Linear × Nat) := do
    let some ⟨.eq, [a, b]⟩ ← node e | failure
    let some (.word w) ← sortOf a | failure
    let words := (← get).words
    return ((words.getD a (.term a)).sub (words.getD b (.term b)), w)
  let (goal, w) ← difference e
  let mut sum := goal
  for (line, k) in premises do
    let .holds i true ← factOf line | failure
    let (x, v) ← difference i
    if v != w then failure
    sum := sum.sub (x.scale k)
  let rest := sum.wrap w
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
    let word := wordOfNode s.index (s.nodes[·]?) (fun a => s.words.getD a (.term a)) t n
    { s with words := s.words.setIfInBounds t word }

/-- Say an equation of two sums of bit-vectors where a disjunction adds, because no bit is one on both sides. -/
def disjointSums (e : Nat) : M Nat := attempt do
  let some ⟨.eq, [a, b]⟩ ← node e | failure
  let some (.word w) ← sortOf a | failure
  refreshWord a
  refreshWord b
  let words := (← get).words
  let before := (← get).assumed
  let mut premises := []
  for (t, k) in (((words.getD a (.term a)).sub (words.getD b (.term b))).wrap w).terms do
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
    let isSum (x : Linear) : Bool := ((sum u).sub x).wrap w == {}
    let argument (x : Nat) : M Nat := do
      let some (_, a, _) := bitAt p x | failure
      return a
    let isWord (k : Nat) : Bool := p.nodes[k]?.any fun n => n.op matches .word ..
    if ((sum u).wrap w).terms.isEmpty && parts.isEmpty then return ← say "bit_at" []
    match p.nodes[u]?, parts with
    | some ⟨.wordBinary .and _, _⟩, [_, _] | some ⟨.wordBinary .or _, _⟩, [_, _]
    | some ⟨.wordBinary .xor _, _⟩, [_, _] | some ⟨.ite, _⟩, [_, _] => say "bit_at" []
    | some ⟨.wordBinary .shl _, [a, o]⟩, [_, _] => say "bit_moved_up" [a, o]
    | some ⟨.wordBinary .lshr _, [a, o]⟩, [_, _] => say "bit_moved_down" [a, o]
    | some ⟨.wordBinary .urem _, _⟩, [_, _, k] => if isWord k then say "bit_of_remainder" [k] else failure
    | some ⟨.wordBinary .udiv _, [a, _]⟩, [_, _, k] => if isWord k then say "bit_moved_down" [a, k] else failure
    | _, [x] =>
      let a ← argument x
      if isSum (({ const := -1 } : Linear).sub (sum a)) then say "bit_of_inverse" [a] else failure
    | _, [x, _, k] =>
      let a ← argument x
      let some ⟨.word _ m, _⟩ := p.nodes[k]? | failure
      if m < w && isSum ((sum a).scale (2 ^ m : Nat)) then say "bit_moved_up" [a, k] else failure
    | _, [x, _, _, _] =>
      let a ← argument x
      if isSum ((sum a).sub { const := 1 }) then say "bit_of_predecessor" [a]
      else if isSum ((sum a).scale (-1)) then say "bit_of_negative" [a]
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
    unless sum.den == 1 do failure
    let { nodes, words, .. } ← get
    let mut flat : Linear := { const := sum.sum.const }
    for (y, k) in sum.sum.terms do
      let some (.word v) ← sortOf y | failure
      flat := flat.add ((if v == w then words.getD y (.term y) else exactWord (nodes[·]?) y).scale k)
    unless ((words.getD x (.term x)).sub flat).wrap w == {} do failure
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
    words.push (wordOfNode index (p.nodes[·]?) (fun a => words.getD a (.term a)) i p.nodes[i])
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
