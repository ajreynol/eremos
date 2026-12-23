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

/-- The Logos term for an operator applied to terms. A wrong number of arguments,
which a well-formed problem does not have, gives a term with no value. -/
def Op.toSmt : Op → List SmtTerm → SmtTerm
  | .const x s, [] => .UConst (native_string_lit x) s.toSmt
  | .bool b, [] => .Boolean b
  | .int n, [] => .Numeral n
  | .not, [a] => .not a
  | .and, [a, b] => .and a b
  | .or, [a, b] => .or a b
  | .eq, [a, b] => .eq a b
  | .ite, [c, a, b] => .ite c a b
  | .add, [a, b] => .plus a b
  | .mul, [a, b] => .mult a b
  | .le, [a, b] => .leq a b
  | .div k, [a] => .div a (.Numeral k)
  | .mod k, [a] => .mod a (.Numeral k)
  | _, _ => .None

/-- The Logos term for every node. -/
def Problem.terms (p : Problem) : Array SmtTerm := p.fold Op.toSmt

/-- The Logos term for the node with index `i`. -/
def Problem.term (p : Problem) (i : Nat) : SmtTerm := p.terms.getD i default

/-- The Logos term for a problem: the conjunction of its assertions. -/
def Problem.toSmt (p : Problem) : SmtTerm :=
  p.asserts.toList.foldr (fun a t => .and (p.term a) t) (.Boolean true)

end Eremos
