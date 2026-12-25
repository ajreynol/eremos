import Eremos.Circuit.Clauses
import Eremos.Circuit.Sat
import Eremos.Engine

/-!
# The engine for circuits

It turns a problem about Booleans and bit-vectors into a circuit, that into clauses, and searches for
a model of these. Such a model only suggests one for the problem, which the solver evaluates. A
refutation counts if the checker accepts it.

It has nothing to do with covers, which reason about numbers and not about bits.
`verification/EremosProofs/Circuit/Engine.lean` proves that it is sound.
-/

namespace Eremos.Circuit

open Std.Sat Std.Tactic.BVDecide

/-! ## In which order to build -/

/-- The nodes whose value is known and that no other known value implies. -/
private def roots (p : Problem) (known : Array (Option Bool)) : Array Nat :=
  (Array.range p.nodes.size).filter fun i =>
    match known[i]!, p.nodes[i]!.op with
    | some true, .and | some false, .or | some _, .not | none, _ => false
    | _, _ => true

/-- For each constant, a node with the same value, and the equation that says so. -/
private def replacements (p : Problem) (known : Array (Option Bool)) (roots : Array Nat) :
    Array (Option (Nat × Nat)) := Id.run do
  let isConstant (i : Nat) : Bool := p.nodes[i]!.op matches .const ..
  let mut replaced := Array.replicate p.nodes.size none
  for a in roots do
    if known[a]! == some true then
      if let ⟨.eq, [i, j]⟩ := p.nodes[a]! then
        if isConstant i && replaced[i]!.isNone then replaced := replaced.set! i (some (j, a))
        else if isConstant j && replaced[j]!.isNone then replaced := replaced.set! j (some (i, a))
  return replaced

/-- Steps that build the circuit for the known nodes, each after those it needs. -/
partial def plan (p : Problem) (known : Array (Option Bool)) : Array Step := Id.run do
  let roots := roots p known
  let mut replaced := replacements p known roots
  let mut steps := #[]
  -- `0` for new nodes, `1` for those that wait for others, `2` for those that are done, and `3` for
  -- those that only have a value. If one of these is a root, what it says is still to be built.
  let mut state : ByteArray := ⟨Array.replicate p.nodes.size 0⟩
  let mut stack : Array Nat := #[]
  for root in roots do
    stack := stack.push root
    while !stack.isEmpty do
      let i := stack.back!
      let isRoot := i == root && stack.size == 1
      match state.get! i, isRoot with
      | 0, _ | 3, true =>
        if known[i]!.isSome && !isRoot then
          steps := steps.push (.known i)
          state := state.set! i 3
          stack := stack.pop
        else
          state := state.set! i 1
          let needed := match replaced[i]! with
            | some (j, _) => [j]
            | none => p.nodes[i]!.args
          if needed.any fun a => state.get! a == 1 then
            -- A cycle goes through a constant that was to be replaced. The last one stays a variable,
            -- and what waits for others above it on the stack starts again.
            while (state.get! stack.back! != 1 || replaced[stack.back!]!.isNone) && stack.size > 1 do
              if state.get! stack.back! == 1 then state := state.set! stack.back! 0
              stack := stack.pop
            let c := stack.back!
            replaced := replaced.set! c none
            steps := steps.push (.node c)
            state := state.set! c 2
            stack := stack.pop
          else for a in needed do if state.get! a == 0 then stack := stack.push a
      | 1, _ =>
        steps := steps.push <| match replaced[i]! with
          | some (j, a) => .same i j a
          | none => .node i
        state := state.set! i 2
        stack := stack.pop
      | _, _ => stack := stack.pop
  return steps

/-! ## Reading a model -/

/-- The value of each gate, given those of the inputs. -/
private def evaluate (g : Gates) (input : Nat → Bool) : ByteArray := Id.run do
  let mut values := ByteArray.emptyWithCapacity g.decls.size
  for k in [0:g.decls.size] do
    let get (r : AIG.Fanin) : Bool := (values.get! r.gate == 1) != r.invert
    let value := match g.decls[k]? with
      | some (.atom _) => input k
      | some (.gate l r) => get l && get r
      | _ => false
    values := values.push (if value then 1 else 0)
  return values

private def model (p : Problem) (b : Build) (input : Nat → Bool) : Model := Id.run do
  let values := evaluate b.gates input
  let get (r : AIG.Fanin) : Bool := (values.get! r.gate == 1) != r.invert
  let mut m : Model := {}
  for i in [0:p.nodes.size] do
    if let ⟨.const name _, _⟩ := p.nodes[i]! then
      match b.done[i]? with
      | some (some (.bool r)) => m := m.set name (.bool (get r))
      | some (some (.word w bits)) =>
        let n := bits.toArray.foldr (init := 0) fun r n => 2 * n + (if get r then 1 else 0)
        m := m.set name (.word w (.ofNat w n))
      | _ => pure ()
  return m

/-! ## The engine -/

/-- About how many gates the largest circuit for an operator needs. -/
private def largest (p : Problem) (sorts : Array (Option Srt)) : Nat :=
  p.nodes.foldl (init := 0) fun most n =>
    let isLiteral (a : Nat) : Bool := p.nodes[a]!.op matches .word ..
    let width (a : Nat) : Nat := match sorts[a]? with | some (some (.word w)) => w | _ => 1
    max most <| match n.op, n.args with
      | .wordBinary f w, [a, b] => match f with
        | .mul => if isLiteral a || isLiteral b then 3 * w * w else 8 * w * w
        | .udiv | .urem => 14 * w * w
        | .shl | .lshr => if isLiteral b then w else 3 * w * (w.log2 + 1) + w * w
        | .add => 8 * w
        | _ => 3 * w
      | _, a :: _ => 3 * width a
      | _, _ => 1

/-- The sorts and operators that a circuit is about. -/
private def handles (p : Problem) : Bool :=
  p.nodes.all fun n => match n.op with
    | .const _ .bool | .const _ (.word _) | .bool _ | .not | .and | .or | .eq | .ite | .word ..
    | .wordUnary .not _ | .wordUnary .neg _ | .wordBinary .. | .wordLt | .concat _ | .extract ..
    | .zeroExtend _ | .signExtend .. => true
    | _ => false

def run (p : Problem) (limit : Nat) : Claim :=
  let known := facts p
  let b := build p p.sorts known (plan p known)
  if b.gates.decls.size > maxGates then .unknown "the circuit is too large" else
  let clauses := clauses b known
  match solveClauses b.gates.decls.size clauses limit with
  | .unknown => .unknown "step limit reached"
  | .model value => .candidate (model p b fun v => value.get! (2 * v) == 1)
  | .refuted log =>
    let (indices, steps) := log.refutation
    if refutes clauses indices steps then .unsat else .unknown "a refutation was rejected"

def engine : Engine where
  name := "circuit"
  first := 100000000
  handles := handles
  run p limits :=
    if !handles p then .unknown "there are sorts or operators other than those of circuits"
    else if largest p p.sorts > maxGates then .unknown "the circuit is too large"
    else run p limits.steps

end Eremos.Circuit
