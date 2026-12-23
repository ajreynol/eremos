import Eremos.Problem

/-!
# Instances of quantifiers

An instance puts terms for the variables of a quantifier. The search builds it as new nodes,
and says for each node of the quantifier's body which node it became. This file checks
that. `Eremos/Cover/Match.lean` finds the instances.
-/

namespace Eremos

/-- The variables of an operator's result, given those of the arguments. -/
def Op.free (op : Op) (args : List (List (Nat × Srt))) : List (Nat × Srt) :=
  let all := args.foldl (fun all vars => vars.foldl (fun l v => l.insert v) all) []
  match op, op.binds with
  | .var l s, _ => [(l, s)]
  | _, some v => all.filter (· != v)
  | _, none => all

/-- The variables that occur in each node and are not bound there. -/
def Problem.free (p : Problem) : Array (List (Nat × Srt)) := p.fold Op.free

/-- The terms that are put for variables. -/
abbrev Env := List ((Nat × Srt) × Nat)

/-- Whether node `b` is what node `a` becomes. `done` has this for the arguments. -/
def becomes (p : Problem) (free : Array (List (Nat × Srt))) (env : Env)
    (done : Std.HashMap Nat Nat) (a b : Nat) : Bool :=
  match p.nodes[a]?, p.nodes[b]? with
  | some m, some n =>
    if a == b && (free.getD a []).all fun v => (env.lookup v).isNone then true
    else if let .var l s := m.op then env.lookup (l, s) == some b
    else
      m.op == n.op && (m.op.binds.all fun v => (env.lookup v).isNone) &&
        m.args.length == n.args.length &&
        (m.args.zip n.args).all fun (x, y) => done[x]? == some y
  | _, _ => false

/-- The node that each node in the list becomes, if the list is right. -/
def substitution (p : Problem) (free : Array (List (Nat × Srt))) (env : Env) :
    List (Nat × Nat) → Std.HashMap Nat Nat → Option (Std.HashMap Nat Nat)
  | [], done => some done
  | (a, b) :: pairs, done =>
    if becomes p free env done a b then substitution p free env pairs (done.insert a b) else none

/-- Put terms for the variables of a quantifier, from the outermost one on. Returns what
is left of it, and the terms by the variables. The terms must have no variables. -/
def peel (p : Problem) (sorts : Array (Option Srt)) (free : Array (List (Nat × Srt))) :
    Nat → List Nat → Option (Nat × Env)
  | q, [] => some (q, [])
  | q, t :: ts =>
    match p.nodes[q]? with
    | some ⟨.forall l s, [body]⟩ =>
      match peel p sorts free body ts with
      | some (rest, env) =>
        if sorts.getD t none = some s ∧ free.getD t [] = [] ∧ env.lookup (l, s) = none then
          some (rest, ((l, s), t) :: env)
        else none
      | none => none
    | _ => none

structure Instance where
  quantifier : Nat
  /-- The terms for its variables, from the outermost one on. There can be fewer. -/
  terms : List Nat
  result : Nat
  /-- What each node of the body becomes, arguments first. -/
  pairs : List (Nat × Nat)
deriving Repr, Inhabited, BEq

/-- Whether the terms are the one that shows that the quantifier is false, if it is. -/
def Instance.isWitness (p : Problem) (i : Instance) : Bool :=
  match p.nodes[i.quantifier]?, i.terms with
  | some ⟨.forall l s, [body]⟩, [t] => p.nodes[t]? == some ⟨.witness l s, [body]⟩
  | _, _ => false

/-- What an instance says: the quantifier is false or the instance is true, and the
opposite for a witness. -/
def Instance.covers (p : Problem) (sorts : Array (Option Srt)) (free : Array (List (Nat × Srt)))
    (i : Instance) : List (List (Nat × Bool)) :=
  match peel p sorts free i.quantifier i.terms with
  | none => []
  | some (body, env) =>
    match substitution p free env i.pairs {} with
    | none => []
    | some done =>
      if i.terms = [] ∨ done[body]? ≠ some i.result then []
      else [(i.quantifier, false), (i.result, true)] ::
        if i.isWitness p then [[(i.quantifier, true), (i.result, false)]] else []

end Eremos
