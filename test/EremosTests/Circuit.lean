import Eremos.Solve

/-!
# Tests of the engine for circuits

The proofs say that its refutations are right. These tests are about what they leave open: that it
finds models and refutations, and that the checker accepts them.
-/

namespace EremosTests.Circuit

open Eremos Eremos.Circuit

def answer (nodes : List Node) (asserts : List Nat) (steps : Nat := 1000000) : Result :=
  solve { nodes := nodes.toArray, asserts := asserts.toArray } { steps, engine := some "circuit" }

def isSat (nodes : List Node) (asserts : List Nat) : Bool := answer nodes asserts matches .sat _
def isUnsat (nodes : List Node) (asserts : List Nat) : Bool := answer nodes asserts matches .unsat

def p : Node := ⟨.const "p" .bool, []⟩
def q : Node := ⟨.const "q" .bool, []⟩
def x (w : Nat) : Node := ⟨.const "x" (.word w), []⟩
def y (w : Nat) : Node := ⟨.const "y" (.word w), []⟩
def word (w n : Nat) : Node := ⟨.word w n, []⟩
def binary (f : WordBinary) (w a b : Nat) : Node := ⟨.wordBinary f w, [a, b]⟩

/-! ## Every operator, with the value that it has and another one -/

/-- Whether `x = m` and `y = n` make the operator equal to `r` and to nothing else. -/
def computes (op : Op) (args : List Nat) (w v m n r : Nat) : Bool :=
  let nodes := [x w, y w, word w m, word w n, ⟨.eq, [0, 2]⟩, ⟨.eq, [1, 3]⟩, ⟨op, args⟩, word v r,
    ⟨.eq, [6, 7]⟩, ⟨.not, [8]⟩]
  isSat nodes [4, 5, 8] && isUnsat nodes [4, 5, 9]

#guard computes (.wordBinary .and 8) [0, 1] 8 8 0b11001010 0b10011100 0b10001000
#guard computes (.wordBinary .or 8) [0, 1] 8 8 0b11001010 0b10011100 0b11011110
#guard computes (.wordBinary .xor 8) [0, 1] 8 8 0b11001010 0b10011100 0b01010110
#guard computes (.wordBinary .add 8) [0, 1] 8 8 200 100 44
#guard computes (.wordBinary .mul 8) [0, 1] 8 8 20 13 4
#guard computes (.wordBinary .udiv 8) [0, 1] 8 8 200 7 28
#guard computes (.wordBinary .udiv 8) [0, 1] 8 8 200 0 255
#guard computes (.wordBinary .urem 8) [0, 1] 8 8 200 7 4
#guard computes (.wordBinary .urem 8) [0, 1] 8 8 200 0 200
#guard computes (.wordBinary .shl 8) [0, 1] 8 8 200 3 64
#guard computes (.wordBinary .shl 8) [0, 1] 8 8 200 8 0
#guard computes (.wordBinary .lshr 8) [0, 1] 8 8 200 3 25
#guard computes (.wordBinary .lshr 8) [0, 1] 8 8 200 255 0
#guard computes (.wordUnary .not 8) [0] 8 8 200 0 55
#guard computes (.wordUnary .neg 8) [0] 8 8 200 0 56
#guard computes (.concat 8) [0, 1] 8 16 2 1 513
#guard computes (.extract 6 3) [0] 8 4 200 0 9
#guard computes (.zeroExtend 4) [0] 8 12 200 0 200
#guard computes (.signExtend 8 4) [0] 8 12 200 0 4040
#guard computes (.signExtend 8 4) [0] 8 12 100 0 100
#guard isUnsat [x 8, word 8 200, ⟨.wordLt, [0, 1]⟩, word 8 199, ⟨.wordLt, [3, 0]⟩] [2, 4]
#guard isSat [x 8, word 8 200, ⟨.wordLt, [0, 1]⟩, word 8 198, ⟨.wordLt, [3, 0]⟩] [2, 4]
#guard isUnsat [p, x 8, y 8, ⟨.ite, [0, 1, 2]⟩, ⟨.eq, [3, 1]⟩, ⟨.not, [4]⟩] [0, 5]
#guard isUnsat [p, q, ⟨.ite, [0, 1, 0]⟩, ⟨.and, [0, 1]⟩, ⟨.eq, [2, 3]⟩, ⟨.not, [4]⟩] [5]

-- A shift by a constant only moves wires, and does the same as one that moves them step by step.
#guard isUnsat [x 8, word 8 3, binary .shl 8 0 1, y 8, binary .shl 8 0 3, ⟨.eq, [3, 1]⟩,
  ⟨.eq, [2, 4]⟩, ⟨.not, [6]⟩] [5, 7]
#guard isUnsat [x 8, word 8 9, binary .lshr 8 0 1, word 8 0, ⟨.eq, [2, 3]⟩, ⟨.not, [4]⟩] [5]

/-! ## Problems that need a search -/

-- x + y = y + x, and x * y = y * x.
#guard isUnsat [x 8, y 8, binary .add 8 0 1, binary .add 8 1 0, ⟨.eq, [2, 3]⟩, ⟨.not, [4]⟩] [5]
#guard isUnsat [x 4, y 4, binary .mul 4 0 1, binary .mul 4 1 0, ⟨.eq, [2, 3]⟩, ⟨.not, [4]⟩] [5]
-- 143 = 11 * 13, and 139 has no factors whose product does not overflow.
def product (n : Nat) : List Node :=
  [x 8, y 8, binary .mul 8 0 1, word 8 n, ⟨.eq, [2, 3]⟩, word 8 1, ⟨.wordLt, [5, 0]⟩,
    ⟨.wordLt, [5, 1]⟩, word 8 16, ⟨.wordLt, [0, 8]⟩, ⟨.wordLt, [1, 8]⟩]
#guard isSat (product 143) [4, 6, 7, 9, 10]
#guard isUnsat (product 139) [4, 6, 7, 9, 10]

/-! ## Constants that equations replace -/

-- x = y + 1 and y = x + 1 replace each other, so one must stay a variable.
#guard isUnsat [x 8, y 8, word 8 1, binary .add 8 1 2, binary .add 8 0 2, ⟨.eq, [0, 3]⟩,
  ⟨.eq, [1, 4]⟩] [5, 6]
-- p = (p ∧ q) and q = ¬p, through nodes that wait for each other.
#guard isSat [p, q, ⟨.and, [0, 1]⟩, ⟨.eq, [0, 2]⟩, ⟨.not, [0]⟩, ⟨.eq, [1, 4]⟩] [3, 5]
#guard isUnsat [p, q, ⟨.and, [0, 1]⟩, ⟨.eq, [0, 2]⟩, ⟨.not, [0]⟩, ⟨.eq, [1, 4]⟩, ⟨.not, [1]⟩]
  [3, 5, 6]
-- An `or` that is known to be true, and used in another term before that is said.
#guard isUnsat [p, q, ⟨.or, [0, 1]⟩, ⟨.eq, [2, 0]⟩, ⟨.not, [0]⟩, ⟨.not, [1]⟩] [2, 4, 5]
#guard isSat [p, q, ⟨.or, [0, 1]⟩, ⟨.eq, [2, 0]⟩, ⟨.not, [1]⟩] [2, 3, 4]

/-! ## What the engine must not answer -/

-- Integers are not about bits, and the engine says that it can do nothing for them.
#guard answer [⟨.const "n" .int, []⟩, ⟨.eq, [0, 0]⟩] [1] matches .unknown _
#guard !Circuit.engine.handles { nodes := #[⟨.const "n" .int, []⟩] }
-- Nor does it start with a circuit that would not fit into memory.
#guard answer [x 100000, y 100000, binary .mul 100000 0 1, ⟨.eq, [2, 0]⟩] [3] matches .unknown _

/-! ## The checker

It must reject steps that do not refute the clauses, whatever they claim. -/

/-- `a ∨ b`, `¬a ∨ b` and `¬b`. -/
def clauses : Array Clause := #[#[0, 2], #[1, 2], #[3]]
def solved (clauses : Array Clause) : Outcome := solveClauses 2 clauses 1000

#guard match solved clauses with
  | .refuted log => let (indices, steps) := log.refutation; refutes clauses indices steps
  | _ => false
-- The same steps do not refute less.
#guard match solved clauses with
  | .refuted log => let (indices, steps) := log.refutation; !refutes (clauses.pop.push #[0]) indices steps
  | _ => false
#guard !refutes clauses #[0, 1, 2] #[]
#guard !refutes clauses #[0, 1] #[.addEmpty 3 #[1, 2]]
#guard refutes clauses #[0, 1, 2] #[.addEmpty 4 #[3, 1, 2]]
#guard !refutes clauses #[0, 1, 2] #[.addEmpty 4 #[3, 1]]
-- A clause that is true in the model that was found, also about variables that were eliminated.
#guard match solved #[#[0, 2], #[1, 3]] with
  | .model value => #[#[0, 2], #[1, 3]].all fun c => c.any fun l => value.get! l == 1
  | _ => false

end EremosTests.Circuit
