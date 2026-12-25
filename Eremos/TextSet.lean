import Eremos.Text

/-!
# Sets of strings

One string, or all strings except some. These are what a domain says about a string. The complement
of one of them is another one, and the search needs that to explain what it learns.
-/

namespace Eremos

inductive TextSet where
  /-- This string alone. -/
  | only (s : Text)
  /-- All strings but these. -/
  | except (S : List Text)
deriving DecidableEq, Repr, Inhabited

namespace TextSet

/-- All strings. -/
def top : TextSet := .except []

def has : TextSet → Text → Bool
  | only t, s => s == t
  | except S, s => !S.contains s

/-- The strings in both, or `none` if there are none. -/
def inter : TextSet → TextSet → Option TextSet
  | only s, T => if T.has s then some (only s) else none
  | S, only t => if S.has t then some (only t) else none
  | except S, except T => some (except (S ++ T.filter (!S.contains ·)))

/-- A set with the strings in either. -/
def join : TextSet → TextSet → TextSet
  | only s, only t => if s = t then only s else top
  | only s, except T | except T, only s => except (T.filter (· != s))
  | except S, except T => except (S.filter T.contains)

/-! ## For searching

Nothing is proven about these. -/

def subset : TextSet → TextSet → Bool
  | only s, T => T.has s
  | except S, except T => T.all S.contains
  | except _, only _ => false

def disjoint : TextSet → TextSet → Bool
  | only s, T | T, only s => !T.has s
  | except _, except _ => false

end TextSet

end Eremos
