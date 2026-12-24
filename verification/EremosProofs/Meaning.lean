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

mutual

def Field.toSmt : Field → SmtType
  | .bool => .Bool
  | .int => .Int
  | .real => .Real
  | .word w => .BitVec w
  | .declared id => .USort id
  | .inner n => .TypeRef (native_string_lit n)
  | .outer n b => .Datatype (native_string_lit n) b.toSmt
  | .array f g => .Map f.toSmt g.toSmt

def Fields.toSmt : Fields → SmtDatatypeCons
  | .nil => .unit
  | .cons f fs => .cons f.toSmt fs.toSmt

def Constructors.toSmt : Constructors → SmtDatatype
  | .nil => .null
  | .cons fs cs => .sum fs.toSmt cs.toSmt

def Block.toSmt : Block → SmtDatatypeDecl
  | .nil => .nil
  | .cons n cs rest => .cons (native_string_lit n) cs.toSmt rest.toSmt

end

def Srt.toSmt : Srt → SmtType
  | .bool => .Bool
  | .int => .Int
  | .real => .Real
  | .word w => .BitVec w
  | .declared id => .USort id
  | .datatype d => .Datatype (native_string_lit d.name) d.block.toSmt
  | .array s t => .Map s.toSmt t.toSmt

/-- Whether bit `k` of a term is one. -/
def bitTerm (a : SmtTerm) (k : Nat) : SmtTerm :=
  .eq (.extract (.Numeral k) (.Numeral k) a) (.Binary 1 1)

/-- The position of the lowest bit from `k` on that is one, among the next `n`, or else `k + n`.
No script has this operator or the next one. The search uses them. -/
def lowestTerm (w : Nat) (a : SmtTerm) (k : Nat) : Nat → SmtTerm
  | 0 => .Binary w k
  | n + 1 => .ite (bitTerm a k) (.Binary w k) (lowestTerm w a (k + 1) n)

/-- The position of the highest bit that is one among the lowest `n`, or else `0`. -/
def highestTerm (w : Nat) (a : SmtTerm) : Nat → SmtTerm
  | 0 => .Binary w 0
  | n + 1 => .ite (bitTerm a n) (.Binary w n) (highestTerm w a n)

/-- An operator on bit-vectors of width `w`. -/
def WordUnary.toSmt (w : Nat) : WordUnary → SmtTerm → SmtTerm
  | .not => .bvnot
  | .neg => .bvneg
  | .lowest => fun a => lowestTerm w a 0 w
  | .highest => fun a => highestTerm w a w

def WordBinary.toSmt : WordBinary → SmtTerm → SmtTerm → SmtTerm
  | .and => .bvand
  | .or => .bvor
  | .xor => .bvxor
  | .add => .bvadd
  | .mul => .bvmul
  | .udiv => .bvudiv
  | .urem => .bvurem
  | .shl => .bvshl
  | .lshr => .bvlshr

/-- The type of a function. Logos applies a function to one argument at a time. -/
def functionType (params : List Srt) (result : Srt) : SmtType :=
  params.foldr (fun s T => .FunType s.toSmt T) result.toSmt

/-- The name in Logos of a bound variable. Different levels have different names. -/
def boundName (level : Nat) : native_String := List.replicate level 120

/-- No two of the terms are equal. -/
def distinctTerm : List SmtTerm → SmtTerm
  | [] => .Boolean true
  | a :: as => as.foldr (fun b t => .and (.not (.eq a b)) t) (distinctTerm as)

/-- The Logos term for an operator applied to terms. A wrong number of arguments,
which a well-formed problem does not have, gives a term with no value. -/
def Op.toSmt : Op → List SmtTerm → SmtTerm
  | .const x s, [] => .UConst (native_string_lit x) s.toSmt
  | .apply f params s, args =>
    args.foldl .Apply (.UConst (native_string_lit f) (functionType params s))
  | .var l s, [] => .Var (boundName l) s.toSmt
  | .forall l s, [a] => .forall (boundName l) s.toSmt a
  | .witness l s, [a] => .choice (boundName l) s.toSmt (.not a)
  | .bool b, [] => .Boolean b
  | .int n, [] => .Numeral n
  | .not, [a] => .not a
  | .and, [a, b] => .and a b
  | .or, [a, b] => .or a b
  | .eq, [a, b] => .eq a b
  | .distinct, args => distinctTerm args
  | .ite, [c, a, b] => .ite c a b
  | .add, [a, b] => .plus a b
  | .mul, [a, b] => .mult a b
  | .le, [a, b] => .leq a b
  | .div k, [a] => .div a (.Numeral k)
  | .mod k, [a] => .mod a (.Numeral k)
  | .quotient, [a, b] => .div a b
  | .remainder, [a, b] => .mod a b
  | .real q, [] => .Rational q
  | .realAdd, [a, b] => .plus a b
  | .realMul, [a, b] => .mult a b
  | .realLe, [a, b] => .leq a b
  | .realDiv, [a, b] => .qdiv a b
  | .toReal, [a] => .to_real a
  | .floor, [a] => .to_int a
  | .word w n, [] => .Binary w n
  | .wordUnary f w, [a] => f.toSmt w a
  | .wordBinary f _, [a, b] => f.toSmt a b
  | .wordLt, [a, b] => .bvult a b
  | .concat _, [a, b] => .concat a b
  | .extract h l, [a] => .extract (.Numeral h) (.Numeral l) a
  | .zeroExtend k, [a] => .zero_extend (.Numeral k) a
  | .signExtend _ k, [a] => .sign_extend (.Numeral k) a
  | .wordToInt, [a] => .ubv_to_int a
  | .intToWord w, [a] => .int_to_bv (.Numeral w) a
  | .construct d c, args =>
    args.foldl .Apply (.DtCons (native_string_lit d.name) d.block.toSmt c)
  | .select d c k, [a] => .Apply (.DtSel (native_string_lit d.name) d.block.toSmt c k) a
  | .test d c, [a] => .Apply (.DtTester (native_string_lit d.name) d.block.toSmt c) a
  | .read, [a, i] => .select a i
  | .write, [a, i, e] => .store a i e
  | .difference, [a, b] => .map_diff a b
  | _, _ => .None

/-- The Logos term for every node. -/
def Problem.terms (p : Problem) : Array SmtTerm := p.fold Op.toSmt

/-- The Logos term for the node with index `i`. -/
def Problem.term (p : Problem) (i : Nat) : SmtTerm := p.terms.getD i default

/-- The Logos term for a problem: the conjunction of its assertions. -/
def Problem.toSmt (p : Problem) : SmtTerm :=
  p.asserts.toList.foldr (fun a t => .and (p.term a) t) (.Boolean true)

end Eremos
