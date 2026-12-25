/-!
# Strings

A string is the list of the code points of its characters. These are the functions of SMT-LIB on
strings, except those with regular expressions, which are in `Eremos/TextOp.lean`.
-/

namespace Eremos

/-- A string: the code points of its characters. -/
abbrev Text := List Nat

namespace Text

/-- The last code point that SMT-LIB has. -/
def maxChar : Nat := 196607

def valid (s : Text) : Bool := s.all (· ≤ maxChar)

def ofString (s : String) : Text := s.toList.map Char.toNat

/-- The characters from `i` on, `n` of them or all that there are. There are none if `i` is not a
position in the string. -/
def substr (s : Text) (i n : Int) : Text :=
  if i < 0 ∨ n ≤ 0 then [] else (s.drop i.toNat).take n.toNat

/-- The first place at which `t` occurs, if the string starts at the place `k`. -/
def findFrom (t : Text) (k : Nat) : Text → Option Nat
  | [] => if t.isEmpty then some k else none
  | c :: s => if t.isPrefixOf (c :: s) then some k else findFrom t (k + 1) s

/-- The first place from `i` on at which `t` occurs, or else `-1`. -/
def indexOf (s t : Text) (i : Int) : Int :=
  if i < 0 ∨ s.length < i then -1
  else match findFrom t i.toNat (s.drop i.toNat) with
    | some k => k
    | none => -1

def contains (s t : Text) : Bool := (findFrom t 0 s).isSome

/-- Put `u` for the first occurrence of `t`. -/
def replace (s t u : Text) : Text :=
  match findFrom t 0 s with
  | some k => s.take k ++ u ++ s.drop (k + t.length)
  | none => s

/-- Put `u` for all occurrences of `t`, which is not empty, from left to right. The next `skip`
characters are part of the last one. -/
def replaceFrom (t u : Text) (skip : Nat) : Text → Text
  | [] => []
  | c :: s => match skip with
    | k + 1 => replaceFrom t u k s
    | 0 => if t.isPrefixOf (c :: s) then u ++ replaceFrom t u (t.length - 1) s
      else c :: replaceFrom t u 0 s

def replaceAll (s t u : Text) : Text := if t.isEmpty then s else replaceFrom t u 0 s

/-- The code point of the only character, or else `-1`. -/
def toCode : Text → Int
  | [c] => if c ≤ maxChar then c else -1
  | _ => -1

def ofCode (n : Int) : Text := if 0 ≤ n ∧ n ≤ maxChar then [n.toNat] else []

def isDigit (c : Nat) : Bool := 48 ≤ c && c ≤ 57

/-- The number that digits stand for, or `-1` if there are none or something else. -/
def toInt (s : Text) : Int :=
  if s.isEmpty || !s.all isDigit then -1 else (s.foldl (fun n c => 10 * n + (c - 48)) 0 : Nat)

def ofInt (n : Int) : Text := if n < 0 then [] else ofString (toString n)

/-- The order of a dictionary. -/
def less (s t : Text) : Bool := decide (s < t)

end Text

end Eremos
