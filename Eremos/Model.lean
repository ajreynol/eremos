import Eremos.Sort
import Eremos.Text
import Std.Data.HashMap

/-!
# Values and models

A model gives a table to each symbol: finitely many arguments with their values, and one
value for all others. A constant is a function without arguments.

Some symbols are not in the script. SMT-LIB leaves it to the model what `x div 0` is, and
what a selector gives for a value of another constructor. Logos has a function for each, and
so do the models here, under the same names.
-/

namespace Eremos

/-- A value that can be computed with. A sort may have other values too: only some
real numbers have a finite description. So this is enough to describe a model that
was found, but **"no `Val` works" does not mean "unsatisfiable"**. -/
inductive Val where
  | bool (b : Bool)
  | int (n : Int)
  /-- A rational number. No other real number is a value here. -/
  | real (q : Rat)
  | text (s : Text)
  | word (width : Nat) (x : BitVec width)
  /-- One of the values of a declared sort. Different numbers are different values. -/
  | element (sort n : Nat)
  /-- What the constructor with index `c` builds from the fields. -/
  | built (d : Datatype) (c : Nat) (fields : List Val)
  /-- The array with this element at every index. -/
  | array (index : Srt) (element : Val)
  /-- An array with another element at one index. As in Logos, equal arrays have equal descriptions:
  each index comes after the next one in the order `Val.before`, and none has the element that is
  everywhere else. `Val.proper` says so. -/
  | updated (index element rest : Val)
  /-- The set of the indices at which an array of Booleans has `true`. As in Logos, the array has
  `false` everywhere else than at the indices that are listed. -/
  | set (elements : Val)
deriving Repr, Inhabited, Hashable

mutual

/-- Whether two values are equal. -/
def Val.same : Val → Val → Bool
  | .bool a, .bool b => a == b
  | .int m, .int n => m == n
  | .real p, .real q => p == q
  | .text s, .text t => s == t
  | .word u x, .word v y => u == v && x.toNat == y.toNat
  | .element s m, .element t n => s == t && m == n
  | .built d c us, .built e k vs => c == k && allSame us vs && decide (d = e)
  | .array s u, .array t v => u.same v && decide (s = t)
  | .updated i u r, .updated j v q => i.same j && u.same v && r.same q
  | .set a, .set b => a.same b
  | _, _ => false

def Val.allSame : List Val → List Val → Bool
  | [], [] => true
  | u :: us, v :: vs => u.same v && allSame us vs
  | _, _ => false

end

mutual

theorem Val.same_iff : ∀ (u v : Val), u.same v = true ↔ u = v
  | .bool _, v | .int _, v | .real _, v | .text _, v | .element _ _, v => by
    cases v <;> simp [Val.same]
  | .word u x, v => by
    cases v with
    | word v y =>
      simp only [Val.same, Bool.and_eq_true, beq_iff_eq, Val.word.injEq]
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨rfl, heq_of_eq (BitVec.eq_of_toNat_eq h)⟩
      · rintro ⟨rfl, h⟩; exact ⟨rfl, by rw [eq_of_heq h]⟩
    | _ => simp [Val.same]
  | .built d c us, v => by
    cases v with
    | built e k vs =>
      simp only [Val.same, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Val.allSame_iff us vs,
        Val.built.injEq]
      constructor
      · rintro ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl, rfl⟩
      · rintro ⟨rfl, rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl⟩
    | _ => simp [Val.same]
  | .array s u, v => by
    cases v with
    | array t w =>
      simp only [Val.same, Bool.and_eq_true, decide_eq_true_eq, Val.same_iff u w, Val.array.injEq]
      exact And.comm
    | _ => simp [Val.same]
  | .updated i u r, v => by
    cases v with
    | updated j w q =>
      simp only [Val.same, Bool.and_eq_true, Val.same_iff i j, Val.same_iff u w, Val.same_iff r q,
        Val.updated.injEq, and_assoc]
    | _ => simp [Val.same]
  | .set a, v => by
    cases v with
    | set b => simp only [Val.same, Val.same_iff a b, Val.set.injEq]
    | _ => simp [Val.same]

theorem Val.allSame_iff : ∀ (us vs : List Val), Val.allSame us vs = true ↔ us = vs
  | [], vs => by cases vs <;> simp [Val.allSame]
  | u :: us, vs => by
    cases vs <;> simp [Val.allSame, Val.same_iff u, Val.allSame_iff us]

end

instance : DecidableEq Val := fun u v => decidable_of_iff _ (Val.same_iff u v)

def Val.srt : Val → Srt
  | bool _ => .bool
  | int _ => .int
  | real _ => .real
  | text _ => .string
  | word w _ => .word w
  | element s _ => .declared s
  | built d _ _ => .datatype d
  | array s e => .array s e.srt
  | updated _ _ r => r.srt
  | set a => match a.srt with
    | .array s _ => .set s
    | t => t

/-- The value of a constant that a model does not mention, for sorts where there is
an obvious one. It is also the one that Logos has as the default of the sort. -/
def Srt.default : Srt → Option Val
  | .bool => some (.bool false)
  | .int => some (.int 0)
  | .real => some (.real 0)
  | .string => some (.text [])
  | .word w => some (.word w 0)
  | .declared s => some (.element s 0)
  | .datatype _ => none
  | .array s t => t.default.map (.array s)
  | .set s => some (.set (.array s (.bool false)))

/-! ### Arrays -/

namespace Val

/-- An order of strings, which is that of Logos. The first character that differs decides, and the end of a string
comes after all characters. -/
def textBefore : Text → Text → Bool
  | c :: s, d :: t => c < d || c == d && textBefore s t
  | _ :: _, [] => true
  | [], _ => false

/-- The element of an array at all indices that are not listed. -/
def base : Val → Option Val
  | .array _ e => some e
  | .updated _ _ r => r.base
  | _ => none

def isArray : Val → Bool
  | .array _ _ | .updated _ _ _ => true
  | _ => false

mutual

/-- An order of the values of a sort, which is that of Logos: `0, 1, 2, …, -1, -2, …` for integers. For values
of a datatype, the number of fields comes first, then the constructor, and then the first field that differs. For
arrays and sets, the first index that is listed comes first, then its element, and then the rest. -/
def before : Val → Val → Bool
  | .bool a, .bool b => !a && b
  | .int m, .int n => if 0 ≤ m then n < 0 || m < n else n < 0 && n < m
  | .real p, .real q => p < q
  | .text s, .text t => textBefore s t
  | .word u x, .word v y => u == v && x.toNat < y.toNat
  | .element s m, .element t n => s == t && m < n
  | .built d c us, .built e k vs => d == e && (us.length < vs.length ||
      us.length == vs.length && (c < k || c == k && allBefore us vs))
  | .array s x, .array t y => s == t && x.before y
  | .updated _ _ _, .array _ _ => true
  | .updated i x r, .updated j y q =>
    i.before j || decide (i = j) &&
      (x.before y || decide (x = y) && (r.isArray && q.isArray && r.before q))
  | .set a, .set b => a.isArray && b.isArray && a.before b
  | _, _ => false

/-- The same for lists: the first values that differ decide. -/
def allBefore : List Val → List Val → Bool
  | u :: us, v :: vs => u.before v || decide (u = v) && allBefore us vs
  | _, _ => false

end

/-- Whether an index can be put before those of an array. -/
def fits (i : Val) : Val → Bool
  | .updated j _ _ => j.before i
  | _ => true

/-- The element of an array at an index. -/
def read : (a i : Val) → Option Val
  | .array _ e, _ => some e
  | .updated j e r, i => if j = i then some e else r.read i
  | _, _ => none

/-- The indices of an array that are listed, with their elements. -/
def entries : Val → List (Val × Val)
  | .updated i e r => (i, e) :: r.entries
  | _ => []

/-- Change the element at an index of an array whose element elsewhere is `d`. -/
def writeWith : (a d i e : Val) → Option Val
  | .array s x, d, i, e => some (if d = e then .array s x else .updated i e (.array s x))
  | .updated j x r, d, i, e =>
    if j = i then some (if d = e then r else .updated i e r)
    else if j.before i then some (if d = e then .updated j x r else .updated i e (.updated j x r))
    else if i.before j then (r.writeWith d i e).map (.updated j x)
    else none
  | _, _, _, _ => none

/-- The array with another element at an index. There is no answer if the order says nothing about
the index and the others. -/
def write (a i e : Val) : Option Val := a.base.bind fun d => a.writeWith d i e

/-! ### Sets -/

/-- The set without elements, as an array. -/
def nothing (s : Srt) : Val := .array s (.bool false)

/-- Add the elements of the set `a` to `found` that are in `b`, or those that are not. All of these
are arrays. -/
def addThose (inside : Bool) : (a b found : Val) → Option Val
  | .array _ _, _, found => some found
  | .updated i _ r, b, found => do
    let x ← b.read i
    let found ← if decide (x = .bool true) = inside then found.write i (.bool true) else some found
    r.addThose inside b found
  | _, _, _ => none

/-- What reads as an array: the array itself, or that of a set. -/
def contents : Val → Val
  | .set a => a
  | v => v

end Val

/-- An operator on two sets. -/
inductive SetOp where
  | union
  | inter
  /-- The elements of the first set that are not in the second. -/
  | minus
deriving DecidableEq, Repr, Hashable, Inhabited

/-- Whether something is in the result, given whether it is in the arguments. -/
def SetOp.apply : SetOp → Bool → Bool → Bool
  | .union, a, b => a || b
  | .inter, a, b => a && b
  | .minus, a, b => a && !b

/-- The result for two sets of elements of the sort `s`, as arrays. -/
def SetOp.eval (s : Srt) : SetOp → Val → Val → Option Val
  | .union, a, b => a.addThose false (.nothing s) b
  | .inter, a, b => a.addThose true b (.nothing s)
  | .minus, a, b => a.addThose false b (.nothing s)

/-! ### Values of a model -/

/-- Whether a sort has infinitely many values, if that is easy to see. -/
def Srt.infinite (sizes : Std.HashMap Nat Nat) : Srt → Bool
  | .int | .real | .string => true
  | .declared s => sizes[s]?.isNone
  | .set s => s.infinite sizes
  | _ => false

mutual

/-- Whether each constructor in the value is applied to fields of the right sorts, the declared
sorts have the values in it, its characters are ones of SMT-LIB, and arrays are described as they
should be. If their indices have
finitely many values, then the element at those that are not listed has to be the default of the
sort. `sizes` has how many values the declared sorts have, where that is finite. -/
def Val.proper (sizes : Std.HashMap Nat Nat) : Val → Bool
  | .built d c us => d.fields c == some (us.map srt) && allProper sizes us
  | .element s n => sizes[s]?.all (n < ·)
  | .text s => s.valid
  | .array s e => (s.infinite sizes || e.srt.default == some e) && e.proper sizes
  | .updated i e r => i.proper sizes && e.proper sizes && r.proper sizes &&
    r.srt == .array i.srt e.srt && i.fits r && r.base != some e
  | .set a => a.proper sizes && a.base == some (.bool false)
  | _ => true

def Val.allProper (sizes : Std.HashMap Nat Nat) : List Val → Bool
  | [] => true
  | u :: us => u.proper sizes && allProper sizes us

end

/-- What a model gives a value to: a function, or a constant if there are no parameters.
Symbols of different sorts are different, even if they share a name. -/
structure Symbol where
  name : String
  params : List Srt := []
  result : Srt
deriving DecidableEq, Hashable, Repr

/-- `x div 0`, as a function of `x`. -/
def Symbol.quotient : Symbol := ⟨"@div_by_zero", [.int], .int⟩

/-- `x mod 0`, as a function of `x`. -/
def Symbol.remainder : Symbol := ⟨"@mod_by_zero", [.int], .int⟩

/-- `x / 0`, as a function of `x`. -/
def Symbol.ratio : Symbol := ⟨"@qdiv_by_zero", [.real], .real⟩

/-- The field with index `k` that a selector for the constructor `c` gives, as a function of
the values that other constructors build. -/
def Symbol.select (d : Datatype) (c k : Nat) (result : Srt) : Symbol :=
  ⟨"@wrong_apply_sel_" ++ toString c ++ "_" ++ toString k, [.datatype d], result⟩

/-- The values of a function. -/
structure Table where
  rows : Std.HashMap (List Val) Val := {}
  /-- The value for all other arguments. -/
  default : Val

/-- A constant whose value is a root of a polynomial between two numbers. Each summand of the polynomial has
some constants and a factor. -/
structure ModelRoot where
  name : String
  polynomial : List (List String × Int)
  lower : Rat
  upper : Rat
deriving Inhabited

/-- Values for the symbols of a problem. -/
structure Model where
  tables : Std.HashMap Symbol Table := {}
  /-- How many values a declared sort has, if there are finitely many. -/
  sizes : Std.HashMap Nat Nat := {}
  /-- Constants with other values than those in `tables`, which are only near. The polynomial of each one
  can have constants from earlier in the list. -/
  roots : List ModelRoot := []
deriving Inhabited

namespace Model

/-- The value of a function for some arguments. -/
def apply (m : Model) (f : Symbol) (args : List Val) : Option Val :=
  match m.tables[f]? with
  | some t => some (t.rows[args]?.getD t.default)
  | none => f.result.default

/-- The value of a constant. -/
def get (m : Model) (name : String) (s : Srt) : Option Val := m.apply ⟨name, [], s⟩ []

/-- Give a constant a value. -/
def set (m : Model) (name : String) (v : Val) : Model :=
  { m with tables := m.tables.insert ⟨name, [], v.srt⟩ { default := v } }

/-- Whether the values of each symbol have its sort, and each sort has a value. -/
def proper (m : Model) : Bool :=
  (m.sizes.toList.all fun (_, n) => n != 0) &&
  m.tables.toList.all fun (f, t) =>
    let fits (v : Val) : Bool := v.srt == f.result && v.proper m.sizes
    fits t.default && t.rows.toList.all fun (_, v) => fits v

end Model

end Eremos
