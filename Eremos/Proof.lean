import Eremos.Dom
import Eremos.Problem

/-!
# Proofs

A proof in Skepe, the calculus in [`proofs/eo/`](../proofs/eo). An engine that has refuted a problem can
say how, as a `Proof`. It is a list of lines, each of which follows from earlier ones by a rule.
`Eremos/ProofPrinter.lean` prints them.

Nothing here is trusted or proven: Ethos checks what is printed. A step that has no rule yet uses the
rule `todo`, and then Ethos says that the proof is incomplete.
-/

namespace Eremos.Proof

/-- A fact about the term with index `t`. For a bit-vector, a bound is one for its value without a
sign. -/
inductive Fact where
  /-- The formula has this truth value. -/
  | holds (t : Nat) (b : Bool)
  | least (t : Nat) (n : Int)
  | most (t : Nat) (n : Int)
  /-- Lower and upper bounds of real numbers. -/
  | above (t : Nat) (l : Limit)
  | below (t : Nat) (l : Limit)
  /-- Whether the constructor with index `c` builds it. -/
  | built (t : Nat) (d : Datatype) (c : Nat) (b : Bool)
  /-- Whether it is this string. -/
  | text (t : Nat) (s : Text) (b : Bool)
  /-- Bit `k` is `b`. -/
  | bit (t : Nat) (k : Nat) (b : Bool)
deriving DecidableEq, Repr, Inhabited

namespace Fact

def term : Fact → Nat
  | holds t _ | least t _ | most t _ | above t _ | below t _ | built t .. | text t .. | bit t .. => t

/-- The same fact about another term. -/
def on (f : Fact) (u : Nat) : Fact := match f with
  | holds _ b => holds u b
  | least _ n => least u n
  | most _ n => most u n
  | above _ l => above u l
  | below _ l => below u l
  | built _ d c b => built u d c b
  | text _ s b => text u s b
  | bit _ k b => bit u k b

/-- What holds if the fact does not. -/
def opposite : Fact → Fact
  | holds t b => holds t !b
  | least t n => most t (n - 1)
  | most t n => least t (n + 1)
  | above t l => below t l.opposite
  | below t l => above t l.opposite
  | built t d c b => built t d c !b
  | text t s b => text t s !b
  | bit t k b => bit t k !b

/-- Whether the first fact implies the second one, which is about the same term. -/
def implies : Fact → Fact → Bool
  | least _ m, least _ n => n ≤ m
  | most _ m, most _ n => m ≤ n
  | above _ l, above _ k => k.below l
  | below _ l, below _ k => k.above l
  | built _ d c true, built _ e k false => d == e && c != k
  | text _ s true, text _ r false => s != r
  | f, g => f == g

/-- Whether two facts about the same term cannot both hold. -/
def excludes (f g : Fact) : Bool := f.implies g.opposite || g.implies f.opposite

def dom : Fact → Dom
  | holds _ b => .bool b
  | least _ n => .num (.atLeast n)
  | most _ n => .num (.atMost n)
  | above _ l => .real ⟨some l, none⟩
  | below _ l => .real ⟨none, some l⟩
  | built _ d c true => .oneOf d.size (2 ^ c)
  | built _ d c false => .oneOf d.size (Bits.diff (Bits.mask d.size) (2 ^ c))
  | text _ s true => .text (.only s)
  | text _ s false => .text (.except [s])
  | bit _ k b => .num .top (if b then ⟨2 ^ k, 0⟩ else ⟨0, 2 ^ k⟩)

/-- The facts that say together what a domain says of a term, without those that hold for all terms of the
sort. -/
def ofDom (srt : Option Srt) (t : Nat) (d : Dom) : List Fact :=
  match srt, d with
  | some .bool, .num I _ =>
    (if I.lo.any (1 ≤ ·) then [holds t true] else []) ++ (if I.hi.any (· ≤ 0) then [holds t false] else [])
  | some (.word w), .num I b =>
    (I.lo.toList.filter (0 < ·)).map (least t) ++ (I.hi.toList.filter fun (h : Int) => h < (2 ^ w - 1 : Nat)).map (most t) ++
      ((List.range w).filter b.ones.testBit).map (bit t · true) ++
      ((List.range w).filter b.zeros.testBit).map (bit t · false)
  | _, .num I _ => I.lo.toList.map (least t) ++ I.hi.toList.map (most t)
  | some (.datatype d), .oneOf n s =>
    if s != 0 && s == 2 ^ s.log2 then [built t d s.log2 true]
    else ((List.range n).filter (!s.testBit ·)).map (built t d · false)
  | _, .real S => S.lo.toList.map (above t) ++ S.hi.toList.map (below t)
  | _, .text (.only s) => [text t s true]
  | _, .text (.except S) => S.map (text t · false)
  | _, _ => []

/-- The facts of which one says that a term has a value in a domain, if there are such facts. -/
def ofMember (srt : Option Srt) (t : Nat) (d : Dom) : Option (List Fact) :=
  match srt, d with
  | some (.datatype e), .oneOf n s =>
    match (List.range n).filter (!s.testBit ·) with
    | [c] => some [built t e c false]
    | _ => some (((List.range n).filter s.testBit).map (built t e · true))
  | _, _ => match ofDom srt t d with
    | [f] => some [f]
    | _ => none

/-- The same fact in the only way that it is written. A fact about a negation is one about the formula in
it, for example. -/
partial def canonical (node : Nat → Option Node) (f : Fact) : Fact :=
  match f, node f.term with
  | holds _ b, some ⟨.not, [a]⟩ => canonical node (holds a !b)
  | holds _ b, some ⟨.test d c, [a]⟩ => built a d c b
  | least _ n, some ⟨.wordToInt, [a]⟩ => least a n
  | most _ n, some ⟨.wordToInt, [a]⟩ => most a n
  | _, _ => f

end Fact

/-! ## Circuits

A wire is a number: `2 * g` is the gate with index `g`, and `2 * g + 1` its opposite. The gate `0` is false. -/

inductive Gate where
  | false
  /-- The formula `t`. -/
  | input (t : Nat)
  /-- Bit `k` of `t` is one. -/
  | bit (t k : Nat)
  /-- Both of these wires are true. -/
  | both (a b : Nat)
deriving Inhabited

/-- The wires of a term. In a word and in a number, which is one in two's complement, the lowest bit comes
first. -/
inductive Wires where
  | formula (w : Nat)
  | word (ws : List Nat)
  | number (ws : List Nat)
deriving Inhabited

def Wires.all : Wires → List Nat
  | formula w => [w]
  | word ws | number ws => ws

/-! ## Lines -/

/-- What a line says. The cover without facts is the contradiction. -/
inductive Says where
  | fact (f : Fact)
  | cover (fs : List Fact)
  /-- One of some facts holds, or one of some wires is true. -/
  | clause (fs : List Fact) (ws : List Nat)
  /-- These are the wires of the term `t`. -/
  | wires (t : Nat) (w : Wires)
deriving Inhabited

/-- An argument of a rule. -/
inductive Arg where
  | fact (f : Fact)
  | term (t : Nat)
  | terms (ts : List Nat)
  | number (q : Rat)
  | numbers (qs : List Rat)
  | text (s : String)
  | says (s : Says)
  | bool (b : Bool)

inductive Line where
  /-- The assertion with this number holds. -/
  | assertion (k : Nat) (f : Fact)
  /-- From here on, assume a fact. -/
  | assume (f : Fact)
  | step (rule : String) (says : Says) (premises : List Nat) (args : List Arg)
  /-- The end of what follows from the assumption in line `start`. If line `last` says `C`, then this says `f`,
  the opposite of the assumption, or `C`. -/
  | close (start last : Nat) (f : Fact) (says : Says)
deriving Inhabited

/-- What a line says, if that is a fact. -/
def Line.fact? : Line → Option Fact
  | .assertion _ f | .assume f | .step _ (.fact f) .. | .close _ _ _ (.fact f) => some f
  | _ => none

/-- The lines before that a line needs. -/
def Line.premises : Line → List Nat
  | assertion .. | assume _ => []
  | step _ _ ps _ => ps
  | close start last .. => [start, last]

/-- Which lines the given one needs, down to the line `start`. -/
def Line.needed (lines : Array Line) (last : Nat) (start : Nat := 0) : Array Bool :=
  let count := last + 1 - start
  count.fold (init := (Array.replicate count false).setIfInBounds (last - start) true) fun k _ used =>
    let i := last - k
    if used.getD (i - start) false then
      (lines.getD i default).premises.foldl (init := used) fun used j =>
        if start ≤ j then used.setIfInBounds (j - start) true else used
    else used

end Eremos.Proof

namespace Eremos

/-- Why a problem has no model: lines that each follow from others, and the last one says `false`. -/
structure Proof where
  /-- The nodes that the facts are about. The problem has the first ones. -/
  nodes : Array Node
  sorts : Array (Option Srt)
  lines : Array Proof.Line
  /-- The gates that the wires are about. A gate only needs those before it. -/
  gates : Array Proof.Gate := #[]
deriving Inhabited

/-- A proof that only says that something has no rule yet. -/
def Proof.todo (p : Problem) (why : String) : Proof :=
  { nodes := p.nodes, sorts := p.sorts, lines := #[.step "todo" (.cover []) [] [.text why]] }

end Eremos
