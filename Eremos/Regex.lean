import Eremos.Text
import Std.Data.HashSet

/-!
# Regular expressions

A regular expression is matched by derivatives: `r.deriv c` matches the strings that `r` matches
after the character `c`. The functions that build expressions simplify them, so that there are few
different derivatives.

`derive` has the derivatives for all characters at once. `noWord` explores them to show that an
expression matches no string, or none with a length in some range.

`verification/EremosProofs/Regex.lean` proves what these functions say.
-/

namespace Eremos

inductive Regex where
  /-- No string. -/
  | none
  /-- This string alone. -/
  | text (s : Text)
  /-- The strings of one character from `lo` to `hi`. -/
  | range (lo hi : Nat)
  | append (r s : Regex)
  | union (r s : Regex)
  | inter (r s : Regex)
  | star (r : Regex)
  | comp (r : Regex)
  /-- At least `lo` and at most `hi` strings that `r` matches, one after the other. -/
  | loop (lo hi : Nat) (r : Regex)
deriving DecidableEq, Repr, Hashable, Inhabited, Ord

namespace Regex

/-- Whether all characters in it are ones of SMT-LIB. -/
def valid : Regex → Bool
  | none => true
  | text s => s.valid
  | range lo hi => lo ≤ Text.maxChar && hi ≤ Text.maxChar
  | append r s | union r s | inter r s => r.valid && s.valid
  | star r | comp r | loop _ _ r => r.valid

/-- Any character. -/
def char : Regex := .range 0 Text.maxChar

/-- Any string. -/
def all : Regex := .star char

/-- Whether it matches the empty string. -/
def nullable : Regex → Bool
  | none | range _ _ => false
  | text s => s.isEmpty
  | append r s | inter r s => r.nullable && s.nullable
  | union r s => r.nullable || s.nullable
  | star _ => true
  | comp r => !r.nullable
  | loop lo hi r => lo ≤ hi && (lo == 0 || r.nullable)

/-! ## Building expressions -/

def mkAppend (r s : Regex) : Regex :=
  match r, s with
  | none, _ | _, none => none
  | text [], s => s
  | r, text [] => r
  | append a b, s => append a (mkAppend b s)
  | r, s => if r = all then match s with
      | append t _ => if t = all then s else append r s
      | s => if s = all then s else append r s
    else append r s

/-- The members of a union, or of another binary operator that `parts` takes apart. -/
def unionParts : Regex → List Regex
  | none => []
  | union r s => r.unionParts ++ s.unionParts
  | r => [r]

def interParts : Regex → List Regex
  | inter r s => r.interParts ++ s.interParts
  | r => if r = all then [] else [r]

/-- Two lists in increasing order as one, without what is in both. -/
def mergeParts : List Regex → List Regex → List Regex
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => match compare a b with
    | .lt => a :: mergeParts as (b :: bs)
    | .gt => b :: mergeParts (a :: as) bs
    | .eq => if a = b then a :: mergeParts as bs else a :: b :: mergeParts as bs

def ofUnion : List Regex → Regex
  | [] => none
  | [r] => r
  | r :: rs => union r (ofUnion rs)

def ofInter : List Regex → Regex
  | [] => all
  | [r] => r
  | r :: rs => inter r (ofInter rs)

/-- What this builds has its members in order if those of the arguments are. -/
def mkUnion (r s : Regex) : Regex :=
  let parts := mergeParts r.unionParts s.unionParts
  if parts.any (· = all) then all
  else
    -- The empty string adds nothing to what matches it.
    let empty := text []
    ofUnion (if parts.any fun r => r ≠ empty ∧ r.nullable then parts.filter (· ≠ empty) else parts)

def mkInter (r s : Regex) : Regex :=
  let parts := mergeParts r.interParts s.interParts
  if parts.any (· = none) then none else ofInter parts

def mkStar : Regex → Regex
  | none | text [] => text []
  | star r => star r
  | r => star r

def mkComp : Regex → Regex
  | none => all
  | comp r => r
  | r => if r = all then none else comp r

def mkLoop (lo hi : Nat) (r : Regex) : Regex :=
  if hi < lo then none
  else if hi = 0 then text []
  else if lo = 1 ∧ hi = 1 then r
  else match r with
    | none => if lo = 0 then text [] else none
    | text [] => text []
    | r => loop lo hi r

/-- The same expression, simplified. -/
def simplify : Regex → Regex
  | none => none
  | text s => text s
  | range lo hi => if lo ≤ hi then range lo hi else none
  | append r s => mkAppend r.simplify s.simplify
  | union r s => mkUnion r.simplify s.simplify
  | inter r s => mkInter r.simplify s.simplify
  | star r => mkStar r.simplify
  | comp r => mkComp r.simplify
  | loop lo hi r => mkLoop lo hi r.simplify

/-! ## Derivatives -/

/-- What matches the rest of the strings that start with `c`. -/
def deriv (c : Nat) : Regex → Regex
  | none | text [] => none
  | text (d :: s) => if c = d then text s else none
  | range lo hi => if lo ≤ c ∧ c ≤ hi then text [] else none
  | append r s =>
    mkUnion (mkAppend (r.deriv c) s) (if r.nullable then s.deriv c else none)
  | union r s => mkUnion (r.deriv c) (s.deriv c)
  | inter r s => mkInter (r.deriv c) (s.deriv c)
  | star r => mkAppend (r.deriv c) (star r)
  | comp r => mkComp (r.deriv c)
  | loop lo hi r =>
    if hi < lo ∨ hi = 0 then none else mkAppend (r.deriv c) (mkLoop (lo - 1) (hi - 1) r)

/-- Whether it matches a string. -/
def accepts (r : Regex) : Text → Bool
  | [] => r.nullable
  | c :: s => (r.deriv c).accepts s

/-- The length of the shortest prefix of a string that it matches. -/
def shortest (r : Regex) : Text → Option Nat
  | [] => if r.nullable then some 0 else .none
  | c :: s => if r.nullable then some 0 else ((r.deriv c).shortest s).map (· + 1)

/-- The same without the empty prefix. -/
def shortestPositive (r : Regex) : Text → Option Nat
  | [] => .none
  | c :: s => ((r.deriv c).shortest s).map (· + 1)

/-! ### Matching part by part

The derivatives of an expression with a repetition can be long: in `.+a{1000}`, each character can
be the first one of the repetition. If each part takes the first characters that it can, there is
nothing to remember. That does not find every match, but a string that is made of shortest strings for
the parts has such a match. -/

/-- Take `k` pieces from the beginning of a string, and add up their lengths. -/
def takeMany (first : Text → Option (Nat × Text)) : Nat → Nat → Text → Option (Nat × Text)
  | 0, n, s => some (n, s)
  | k + 1, n, s => match first s with
    | some (m, rest) => takeMany first k (n + m) rest
    | .none => .none

/-- A string at the beginning that is matched: its length, and what is behind it. -/
def first : Regex → Text → Option (Nat × Text)
  | none, _ => .none
  | text t, s => if t.isPrefixOf s then some (t.length, s.drop t.length) else .none
  | range _ _, [] => .none
  | range lo hi, c :: s => if lo ≤ c ∧ c ≤ hi then some (1, s) else .none
  | append r t, s => match r.first s with
    | some (n, rest) => (t.first rest).map fun (m, rest) => (n + m, rest)
    | .none => .none
  | union r t, s => match r.first s, t.first s with
    | some a, some b => some (if a.1 ≤ b.1 then a else b)
    | some a, .none | .none, some a => some a
    | .none, .none => .none
  | star _, s => some (0, s)
  | loop lo hi r, s => if lo ≤ hi then takeMany r.first lo 0 s else .none
  | inter r t, s => ((inter r t).shortest s).map fun n => (n, s.drop n)
  | comp r, s => ((comp r).shortest s).map fun n => (n, s.drop n)

/-- Whether it matches a string, which is the same as `accepts`. -/
def fits (r : Regex) (s : Text) : Bool :=
  (match r.first s with
    | some (_, []) => true
    | _ => false) || r.accepts s

/-! ### All characters at once -/

/-- An expression for every character: the first one is for the characters up to the number with
it, the next one for those above it up to the next number, and so on. -/
abbrev Cases := List (Nat × Regex)

namespace Cases

def find (c : Nat) : Cases → Regex
  | [] => .none
  | (h, r) :: rest => if c ≤ h then r else find c rest

/-- Put a case in front, as one with the next if both have the same expression. -/
def cons (h : Nat) (r : Regex) : Cases → Cases
  | [] => [(h, r)]
  | (k, s) :: rest => if r = s ∧ h ≤ k then (k, s) :: rest else (h, r) :: (k, s) :: rest

def map (f : Regex → Regex) : Cases → Cases
  | [] => []
  | (h, r) :: rest => cons h (f r) (map f rest)

/-- Combine the expressions for each character. Where one of the lists ends, so does the result. -/
def zip (f : Regex → Regex → Regex) : Cases → Cases → Cases
  | [], _ | _, [] => []
  | (h, r) :: as, (k, s) :: bs =>
    if h < k then cons h (f r s) (zip f as ((k, s) :: bs))
    else if k < h then cons k (f r s) (zip f ((h, r) :: as) bs)
    else cons h (f r s) (zip f as bs)
termination_by as bs => as.length + bs.length

/-- The same expression for all characters. -/
def const (r : Regex) : Cases := [(Text.maxChar, r)]

/-- One expression for the characters from `lo` to `hi`, and `none` for others. -/
def between (lo hi : Nat) (r : Regex) : Cases :=
  if hi < lo ∨ Text.maxChar < lo then const .none
  else
    let rest := if hi < Text.maxChar then [(hi, r), (Text.maxChar, .none)] else [(Text.maxChar, r)]
    if lo = 0 then rest else (lo - 1, .none) :: rest

end Cases

/-- The derivatives for all characters. -/
def derive : Regex → Cases
  | none | text [] => .const none
  | text (d :: s) => .between d d (text s)
  | range lo hi => .between lo hi (text [])
  | append r s =>
    let first := r.derive.map (mkAppend · s)
    if r.nullable then first.zip mkUnion s.derive else first.map (mkUnion · none)
  | union r s => r.derive.zip mkUnion s.derive
  | inter r s => r.derive.zip mkInter s.derive
  | star r => r.derive.map (mkAppend · (star r))
  | comp r => r.derive.map mkComp
  | loop lo hi r =>
    if hi < lo ∨ hi = 0 then .const none
    else r.derive.map (mkAppend · (mkLoop (lo - 1) (hi - 1) r))

/-! ## Showing that nothing matches -/

/-- The derivatives of these expressions, without `none`. -/
def successors (rs : List Regex) : List Regex :=
  -- The members of a union stay apart. All of them together have more combinations.
  (rs.foldl (init := (∅ : Std.HashSet Regex)) fun found r =>
    r.derive.foldl (init := found) fun found (_, s) => found.insertMany s.unionParts).toList

/-- What is left to match after `n` characters. -/
def after : Nat → List Regex → List Regex
  | 0, rs => rs
  | n + 1, rs => if rs.isEmpty then [] else after n (successors rs)

/-- Whether none of the expressions in `new` matches a string, or with `short` one with at most
`n` characters. Those in `seen` were looked at before, and their derivatives are in `seen` or `new`.
Without `short`, the answer is also `false` if `n` steps are not enough to find out. -/
def explore (short : Bool) : Nat → Std.HashSet Regex → List Regex → Bool
  | n, seen, new =>
    if new.any nullable then false
    else match n with
      | 0 => short || new.isEmpty
      | n + 1 =>
        let seen := seen.insertMany new
        let next := (successors new).filter (!seen.contains ·)
        next.isEmpty || explore short n seen next

/-- No string that it matches is shorter than this. -/
def least : Regex → Nat
  | none | star _ | comp _ => 0
  | text s => s.length
  | range _ _ => 1
  | append r s => r.least + s.least
  | union r s => min r.least s.least
  | inter r s => max r.least s.least
  | loop lo _ r => lo * r.least

/-- No string that it matches is longer than this, if there is a number. -/
def most : Regex → Option Nat
  | none => some 0
  | text s => some s.length
  | range _ _ => some 1
  | append r s => match r.most, s.most with
    | some m, some n => some (m + n)
    | _, _ => .none
  | union r s => match r.most, s.most with
    | some m, some n => some (max m n)
    | _, _ => .none
  | inter r s => match r.most, s.most with
    | some m, some n => some (min m n)
    | some m, .none | .none, some m => some m
    | .none, .none => .none
  | star r => if r.most = some 0 then some 0 else .none
  | comp _ => .none
  | loop _ hi r => r.most.map (hi * ·)

/-- Whether it matches no string with a length from `lo` to `hi`, or from `lo` on. The answer is
also `false` if that takes more than `fuel` steps to find out. -/
def noWord (fuel : Nat) (r : Regex) (lo : Nat) (hi : Option Nat) : Bool :=
  if r.most.any (· < lo) || hi.any fun h => h < lo || h < r.least then true
  else
    let start := after lo (if r = none then [] else [r])
    match hi with
    | .none => explore false fuel ∅ start
    | some h => explore true (h - lo) ∅ start

/-- Whether two expressions match the same strings, if that can be found out. -/
def same (fuel : Nat) (r s : Regex) : Option Bool :=
  let (r, s) := (r.simplify, s.simplify)
  if r = s then some true
  else if noWord fuel (mkUnion (mkInter r (mkComp s)) (mkInter s (mkComp r))) 0 .none then some true
  else .none

end Regex

end Eremos
