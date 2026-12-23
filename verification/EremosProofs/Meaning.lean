import Cpc.SmtModel
import Eremos.Problem

/-!
# What a problem means

**This file is trusted.** It translates a problem to a term of Logos, whose
semantics gives the theorems about Eremos their meaning. A mistake here would make
those theorems true of the wrong formula. Nothing below is executed.
-/

namespace Eremos

open Smtm SmtEval

def Srt.toSmt : Srt → SmtType
  | .bool => .Bool
  | .int => .Int

/-- The Logos term for a node, given those for earlier nodes. -/
def Node.toSmt (get : Nat → SmtTerm) : Node → SmtTerm
  | .const s x => .UConst (native_string_lit x) s.toSmt
  | .bool b => .Boolean b
  | .int n => .Numeral n
  | .not a => .not (get a)
  | .and a b => .and (get a) (get b)
  | .or a b => .or (get a) (get b)
  | .eq a b => .eq (get a) (get b)
  | .ite c a b => .ite (get c) (get a) (get b)
  | .add a b => .plus (get a) (get b)
  | .mul a b => .mult (get a) (get b)
  | .le a b => .leq (get a) (get b)
  | .div a k => .div (get a) (.Numeral k)
  | .mod a k => .mod (get a) (.Numeral k)

/-- The Logos term for every node. -/
def Problem.terms (p : Problem) : Array SmtTerm := p.fold Node.toSmt

/-- The Logos term for the node with index `i`. -/
def Problem.term (p : Problem) (i : Nat) : SmtTerm := p.terms.getD i default

/-- The Logos term for a problem: the conjunction of its assertions. -/
def Problem.toSmt (p : Problem) : SmtTerm :=
  p.asserts.toList.foldr (fun a t => .and (p.term a) t) (.Boolean true)

end Eremos
