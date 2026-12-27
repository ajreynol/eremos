import Eremos.Cover.Search
import Eremos.RootSteps

/-!
# The engine that covers

With products of real terms, the search also looks for points whose values are roots of polynomials. The
claims in the certificate for such a point are refuted with covers too.
-/

namespace Eremos.Cover

/-- How many steps a claim about a root may take. -/
def claimLimit : Nat := 100000

/-- Whether covers show that a claim is right. -/
def refute (q : Problem) : Bool :=
  (attempt q true claimLimit (seeksModels := false)).result matches .unsat

/-- How many points with roots to try. -/
def maxPoints : Nat := 4

/-- Like `attempt`, but a point with roots can end the search too. `more` is how many of them may still be
tried. If one turns out to be wrong, then the search starts again. The first points can be in cells in which
not much is decided, so that it skips more and more of them. -/
def attemptRoots (p : Problem) (limit : Nat) : (more : Nat) → Traced Claim
  | 0 => attempt p true limit
  | more + 1 => do
    if (initial p).empty then return .unknown "an assertion that is not Boolean"
    else
      tellAttempt "roots" limit
      let ctx := { problem := { p with nodes := #[] }, added := p.nodes.size, rich := true, seeksRoots := true }
      let result ← rounds p limit (Graph.ofProblem p) 0 #[] ctx { skipped := 3 ^ (maxPoints - (more + 1)) - 1 } true
      match result.2.2.point with
      | none => conclude p result
      | some (terms, points, m) =>
        let right := points.findSome? fun point => do
          let (c, m) ← Roots.certificate p terms point m
          if c.check refute p m then some m else none
        tellCheck right.isSome points.length
        match right with
        | some m => return .sat m
        | none => attemptRoots p limit more

/-- The limit for the first attempt, for each node. -/
def firstLimit : Nat := 30

/-- The limits for the first attempts with products of real terms. -/
def firstProducts : Nat := 30000

/-- Try without added terms first, unless there are quantifiers or products of real terms. That is
enough for many problems, and in a large one the terms can cost more than the search.

With products of real terms, a few problems need all products of a low degree, and the others are
harder with them. So there is one short attempt with these. -/
def engine : Engine where
  name := "cover"
  first _ := 400000
  run p limits := do
    let isLiteral (a : Nat) : Bool := p.nodes[a]!.op matches .real _
    let isProduct (n : Node) : Bool := match n.op, n.args with
      | .realMul, args => !args.any isLiteral
      | .realDiv, [_, b] => !isLiteral b
      | _, _ => false
    if p.nodes.any isProduct then
      -- A certificate for roots is only about constants.
      let points := if p.nodes.any (·.op.binds.isSome) then 0 else maxPoints
      let short := min limits.steps firstProducts
      match ← attemptRoots p short points with
      | .unknown _ => match ← attempt p true short (completes := true) with
        | .unknown _ => attemptRoots p limits.steps points
        | result => return result
      | result => return result
    else if p.nodes.any fun n => n.op matches .forall .. then
      match Game.Match.start p with
      | some m => attemptMatch m p limits.steps
      | none => attempt p true limits.steps
    else match ← attempt p false (min limits.steps (firstLimit * p.nodes.size)) with
      | .unknown _ => attempt p true limits.steps
      | result => return result

end Eremos.Cover
