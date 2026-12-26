import Eremos.LinearReal
import Eremos.Quantifier

/-!
# Strategies for quantifiers

A formula with quantifiers is a game: one player chooses the values of the variables that exist, and
wants the formula to hold, and the other one chooses those for which it has to hold always. A
strategy of the player who wins says which values to choose, given those that were chosen before. For
a quantifier, these are the terms to put for its variables.

`Eremos/Cover/Game.lean` finds strategies. Nothing here is proven: every instance follows from its
quantifier, whatever a strategy says.
-/

namespace Eremos.Cover.Game

/-- A condition on the variables of a game. -/
inductive Condition where
  /-- The sum is not negative, and not `0` either if `strict`. -/
  | positive (sum : Linear) (strict : Bool)
  /-- A Boolean variable has this value. -/
  | flag (x : Nat) (value : Bool)
deriving Inhabited, BEq, Hashable, Repr

/-- The variable is chosen such that these conditions hold, all of which have it. The others in them are
chosen before. -/
structure Move where
  var : Nat
  conditions : List Condition
deriving Inhabited, Repr

/-- What to choose if a condition on the variables before holds. -/
structure Rule where
  guard : List Condition
  /-- The moves in their order. -/
  moves : List Move
deriving Inhabited, Repr

/-- Where a variable of a game is from. -/
inductive Origin where
  /-- It is a sum of others, and no variable of the problem. -/
  | sum
  /-- A constant, which is this node. -/
  | constant (node : Nat)
  /-- The variable that this node binds. `outer` are the variables that are bound further out. -/
  | bound (quantifier : Nat) (outer : List ((Nat × Srt) × Nat))
deriving Inhabited, Repr

/-- What a strategy puts for a variable of a quantifier. -/
inductive Choice where
  /-- An expression over nodes. -/
  | number (x : Quotient)
  | flag (value : Bool)
deriving Inhabited, BEq, Hashable, Repr

structure Strategy where
  /-- Whether the player wins who wants the formula to hold. -/
  holds : Bool
  /-- Where each variable is from, and its sort. -/
  origins : Array Origin
  sorts : Array Srt
  /-- For each quantifier of the problem, the variables that it binds. There can be several if it occurs at
  several places. -/
  variables : Std.HashMap Nat (List Nat)
  rules : Array Rule
deriving Inhabited

end Eremos.Cover.Game
