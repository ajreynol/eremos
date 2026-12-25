import Eremos.Circuit.Ranges
import Eremos.Circuit.Shortcuts
import Eremos.Circuit.Refine
import Eremos.Circuit.Sat
import Eremos.Engine

/-!
# The engine for circuits

It turns a problem about Booleans and bit-vectors into a circuit, that into clauses, and searches for
a model of these. Such a model only suggests one for the problem, which the solver evaluates. A
refutation counts if the checker accepts it.

**Arrays and functions** are inputs at first, so a model of the clauses can give a function two values
for equal arguments. The search goes on with facts that such a model violates, until there is none, or
a refutation. That needs few of the facts, which would be too many to add all.

It has nothing to do with covers, which reason about numbers and not about bits.
`verification/EremosProofs/Circuit/Engine.lean` proves that it is sound.
-/

namespace Eremos.Circuit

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

/-- A sort whose values have wires. -/
private def isWired : Srt → Bool
  | .bool | .word _ => true
  | _ => false

private def isDeclared : Srt → Bool
  | .declared _ => true
  | _ => false

/-- Sorts that the engine knows. An array has elements with wires. -/
private def isKnown : Srt → Bool
  | .array s t => isWired s && isWired t
  | s => isWired s

/-- The sorts and operators that a circuit is about. -/
private def handles (p : Problem) : Bool :=
  p.nodes.all fun n => match n.op with
    | .const _ s => isKnown s || isDeclared s
    | .apply _ params s =>
      (isKnown s || isDeclared s) && params.all fun s => isWired s || isDeclared s
    | .bool _ | .not | .and | .or | .eq | .ite | .distinct | .word .. | .wordUnary .not _ | .wordUnary .neg _
    | .wordBinary .. | .wordLt | .concat _ | .extract .. | .zeroExtend _ | .signExtend .. | .read
    | .write => true
    | _ => false

/-- Whether there is more than a circuit. -/
private def isOpen (p : Problem) : Bool :=
  p.nodes.any fun n => n.op matches .apply .. | .read | .write | .distinct | .const _ (.array ..) |
    .const _ (.declared _)

/-- A refutation, and the circuit and the facts that it is about. -/
structure Refutation where
  /-- Terms that the problem does not have. -/
  nodes : Array Node
  steps : Array Step
  facts : Array Fact
  clauses : Array Clause
  proof : Array Std.Tactic.BVDecide.LRAT.IntAction

/-- Check a refutation. This builds the circuit again. -/
def Refutation.check (r : Refutation) (p : Problem) : Bool :=
  let q := p.extend r.nodes
  let t := Context.of q
  q.wellFormed && refutes t (build t r.steps) r.facts r.clauses r.proof

inductive Answer where
  | unknown (reason : String)
  | tooLarge
  | candidate (m : Model)
  | refuted (r : Refutation)
deriving Inhabited

/-- What the search works with. -/
structure Work where
  planner : Planner
  build : Build
  session : Session
  /-- The clauses at the start. -/
  first : Array Clause
  /-- For each gate, `2` if its clauses have been added. -/
  used : ByteArray
  facts : Array Fact := #[]
  known : Std.HashSet Fact := {}

/-- Search, and add facts until a model satisfies all or there is none. `size` is how many nodes the
problem has. -/
partial def Work.run (w : Work) (size limit : Nat) : Answer :=
  let { planner, build, session, first, used, facts, known } := w
  match session.search limit with
  | (_, .unknown) => .unknown "step limit reached"
  | (session, .refuted) =>
    let (clauses, proof) := session.solver.log.refutation first
    let nodes := planner.context.problem.nodes.extract size
    -- Only the facts that the refutation uses have to be checked.
    let needed := clauses.foldl (init := (∅ : Std.HashSet Clause)) (·.insert ·)
    let facts := facts.filter fun f => (f.clauses planner.context build).any needed.contains
    .refuted { nodes, steps := planner.steps, facts, clauses, proof }
  | (session, .model value) =>
    let gates := evaluate build.gates fun v => value.get! (2 * v) == 1
    match judge planner build.done gates known with
    | .model m => .candidate m
    | .facts new planner =>
      let (oldSteps, oldGates) := (planner.steps.size, build.gates.decls.size)
      let planner := planner.visitAll
      let t := planner.context
      let build := build.extendNodes (t.problem.nodes.size - build.done.size)
      let build := build.steps t (planner.steps.extract oldSteps)
      if build.gates.decls.size > maxGates then .tooLarge
      else
        let more := build.gates.decls.size - oldGates
        let clauses := new.flatMap fun f => (f.clauses t build).toArray
        let used := used ++ ByteArray.mk (Array.replicate more 0)
        let used := clauses.foldl (init := used) fun used c => c.foldl (init := used) fun used l =>
          if used.get! (l / 2) == 0 then used.set! (l / 2) 1 else used
        let (used, clauses) := clausesBelow build.gates build.gates.decls.size used clauses
        let session := (session.extend more).add clauses
        -- A round takes time, even if the search finds a model at once.
        let session := { session with
          solver := { session.solver with visits := session.solver.visits + oldGates / 4 + 1000 } }
        let known := new.foldl (init := known) (·.insert ·)
        let facts := facts ++ new
        Work.run { planner, build, session, first, used, facts, known } size limit

/-- Start a search with the circuit of a plan, and with these facts. -/
def search (planner : Planner) (build : Build) (facts : Array Fact) (isOpen : Bool)
    (size limit : Nat) : Answer :=
  if build.gates.decls.size > maxGates then .tooLarge else
  let outputs := outputs build planner.context.known.values ++
    facts.flatMap fun f => (f.clauses planner.context build).toArray
  let used := outputs.foldl (init := ⟨Array.replicate build.gates.decls.size 0⟩) fun used c =>
    c.foldl (init := used) fun used l => used.set! (l / 2) 1
  let (used, first) := clausesBelow build.gates build.gates.decls.size used outputs
  let session := .start build.gates.decls.size first limit isOpen
  -- Models satisfy these facts, so they need not be known.
  Work.run { planner, build, session, first, used, facts } size limit

def run (p : Problem) (t : Context) (limit : Nat) : Claim :=
  if t.known.isRefuted then .unsat else
  let isOpen := isOpen p
  let (short, planner) := shortcuts (plan t isOpen)
  let (facts, planner) := instances planner
  let facts := short ++ facts
  let steps := planner.steps
  let hasNew := planner.context.problem.nodes.size != p.nodes.size
  let build := build (if hasNew then planner.context else t) steps
  match search planner build facts isOpen p.nodes.size limit with
  | .unknown reason => .unknown reason
  | .tooLarge => .hopeless "the circuit is too large"
  | .candidate m => .candidate m
  | .refuted r =>
    -- Without new terms and facts, the circuit is right as it is.
    if hasNew || !r.facts.isEmpty then
      if r.check p then .unsat else .unknown "a refutation was rejected"
    else if refutes t build #[] r.clauses r.proof then .unsat
    else .unknown "a refutation was rejected"

def engine : Engine where
  name := "circuit"
  first := 100000000
  handles := handles
  run p limits :=
    if !handles p then .hopeless "there are sorts or operators other than those of circuits"
    else
      let t := Context.of p
      if largest p t.sorts > maxGates then .hopeless "the circuit is too large"
      else run p t limits.steps

end Eremos.Circuit
