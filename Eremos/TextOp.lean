import Eremos.Model
import Eremos.Regex

/-!
# Operators on strings

Each of these has arguments and a result of fixed sorts. A regular expression is a part of the
operator and not an argument, so no term stands for one.
-/

namespace Eremos

namespace Regex

/-- The first place at which a string has a part that `r` matches, and the length of the shortest one
there. The string starts at the place `k`. -/
def findFrom (r : Regex) (k : Nat) (s : Text) : Option (Nat × Nat) :=
  match r.shortest s with
  | some n => some (k, n)
  | .none => match s with
    | [] => .none
    | _ :: s => findFrom r (k + 1) s

/-- The first place from `i` on at which `r` matches, or else `-1`. -/
def indexIn (r : Regex) (s : Text) (i : Int) : Int :=
  if i < 0 ∨ s.length < i then -1
  else match r.findFrom i.toNat (s.drop i.toNat) with
    | some (k, _) => k
    | .none => -1

/-- Put `t` for the first and shortest part that `r` matches. -/
def replaceIn (r : Regex) (s t : Text) : Text :=
  match r.findFrom 0 s with
  | some (k, n) => s.take k ++ t ++ s.drop (k + n)
  | .none => s

/-- Put `t` for all parts that `r` matches and that are not empty, from left to right, the shortest
ones first. The next `skip` characters are part of the last one. -/
def replaceFrom (r : Regex) (t : Text) (skip : Nat) : Text → Text
  | [] => []
  | c :: s => match skip with
    | k + 1 => replaceFrom r t k s
    | 0 => match r.shortestPositive (c :: s) with
      | some n => t ++ replaceFrom r t (n - 1) s
      | .none => c :: replaceFrom r t 0 s

end Regex

inductive TextOp where
  | literal (s : Text)
  | length
  | append
  /-- `substr s i n`: the characters from `i` on, `n` of them or all that there are. -/
  | substr
  /-- `contains s t`: `t` occurs in `s`. -/
  | contains
  /-- `indexOf s t i`: the first place from `i` on at which `t` occurs in `s`, or else `-1`. -/
  | indexOf
  /-- `replace s t u`: put `u` for the first occurrence of `t` in `s`. -/
  | replace
  | replaceAll
  /-- The code point of the only character, or else `-1`. -/
  | toCode
  | ofCode
  /-- The number that digits stand for, or else `-1`. -/
  | toInt
  | ofInt
  /-- The order of a dictionary. -/
  | less
  /-- The expression matches the string. -/
  | member (r : Regex)
  | indexIn (r : Regex)
  | replaceIn (r : Regex)
  | replaceAllIn (r : Regex)
  /-- The expressions match the same strings. -/
  | same (r s : Regex)
  /-- A place at which two strings differ, if there is one. It can be after the end of one of them.
  No script has this operator. The search uses it. -/
  | difference
deriving DecidableEq, Repr, Hashable, Inhabited

namespace TextOp

def params : TextOp → List Srt
  | literal _ | same _ _ => []
  | length | toCode | toInt | member _ => [.string]
  | append | contains | less | replaceIn _ | replaceAllIn _ | difference => [.string, .string]
  | substr => [.string, .int, .int]
  | indexOf => [.string, .string, .int]
  | replace | replaceAll => [.string, .string, .string]
  | ofCode | ofInt => [.int]
  | indexIn _ => [.string, .int]

def result : TextOp → Srt
  | literal _ | append | substr | replace | replaceAll | ofCode | ofInt | replaceIn _
  | replaceAllIn _ => .string
  | length | indexOf | toCode | toInt | indexIn _ | difference => .int
  | contains | less | member _ | same _ _ => .bool

/-- Whether all characters in the operator are ones of SMT-LIB. -/
def valid : TextOp → Bool
  | literal s => s.valid
  | member r | indexIn r | replaceIn r | replaceAllIn r => r.valid
  | same r s => r.valid && s.valid
  | _ => true

/-- The value of an application, if one can say without looking for it. -/
def value : TextOp → List Val → Option Val
  | literal s, [] => some (.text s)
  | length, [.text s] => some (.int s.length)
  | append, [.text s, .text t] => some (.text (s ++ t))
  | substr, [.text s, .int i, .int n] => some (.text (s.substr i n))
  | contains, [.text s, .text t] => some (.bool (s.contains t))
  | indexOf, [.text s, .text t, .int i] => some (.int (s.indexOf t i))
  | replace, [.text s, .text t, .text u] => some (.text (s.replace t u))
  | replaceAll, [.text s, .text t, .text u] => some (.text (s.replaceAll t u))
  | toCode, [.text s] => some (.int s.toCode)
  | ofCode, [.int n] => some (.text (.ofCode n))
  | toInt, [.text s] => some (.int s.toInt)
  | ofInt, [.int n] => some (.text (.ofInt n))
  | less, [.text s, .text t] => some (.bool (s.less t))
  | member r, [.text s] => some (.bool (r.accepts s))
  | indexIn r, [.text s, .int i] => some (.int (r.indexIn s i))
  | replaceIn r, [.text s, .text t] => some (.text (r.replaceIn s t))
  | replaceAllIn r, [.text s, .text t] => some (.text (r.replaceFrom t 0 s))
  | _, _ => none

/-- The longest string to compute, because a short term can have a value that no memory can hold. -/
def maxLength : Nat := 1000000

/-- A length that the value does not exceed, if it can be much longer than the arguments. -/
def bound : TextOp → List Val → Nat
  | append, [.text s, .text t] => s.length + t.length
  | replaceAll, [.text s, _, .text u] | replaceAllIn _, [.text s, .text u] =>
    s.length * (u.length + 1)
  | _, _ => 0

/-- How many steps to try to find out whether two expressions match the same strings. -/
def sameFuel : Nat := 10000

/-- Whether all characters of a value that is a string are ones of SMT-LIB. -/
def _root_.Eremos.Val.validText : Val → Bool
  | .text s => s.valid
  | _ => true

/-- The value of an application, or `none` if it takes too long to find out. -/
def eval (f : TextOp) (vs : List Val) : Option Val :=
  if f.valid && vs.all Val.validText && f.bound vs ≤ maxLength then
    match f with
    | same r s => if vs.isEmpty then (r.same sameFuel s).map .bool else none
    | f => f.value vs
  else none

end TextOp

end Eremos
