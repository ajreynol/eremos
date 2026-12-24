import Eremos.Sort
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
  | word (width : Nat) (x : BitVec width)
  /-- One of the values of a declared sort. Different numbers are different values. -/
  | element (sort n : Nat)
  /-- What the constructor with index `c` builds from the fields. -/
  | built (d : Datatype) (c : Nat) (fields : List Val)
deriving Repr, Inhabited, Hashable

mutual

/-- Whether two values are equal. -/
def Val.same : Val → Val → Bool
  | .bool a, .bool b => a == b
  | .int m, .int n => m == n
  | .real p, .real q => p == q
  | .word u x, .word v y => u == v && x.toNat == y.toNat
  | .element s m, .element t n => s == t && m == n
  | .built d c us, .built e k vs => c == k && allSame us vs && decide (d = e)
  | _, _ => false

def Val.allSame : List Val → List Val → Bool
  | [], [] => true
  | u :: us, v :: vs => u.same v && allSame us vs
  | _, _ => false

end

mutual

theorem Val.same_iff : ∀ (u v : Val), u.same v = true ↔ u = v
  | .bool _, v | .int _, v | .real _, v | .element _ _, v => by cases v <;> simp [Val.same]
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
  | word w _ => .word w
  | element s _ => .declared s
  | built d _ _ => .datatype d

mutual

/-- Whether each constructor in the value is applied to fields of the right sorts, and the declared
sorts have the values in it. `sizes` has how many, where that is finite. -/
def Val.proper (sizes : Std.HashMap Nat Nat) : Val → Bool
  | .built d c us => d.fields c == some (us.map srt) && allProper sizes us
  | .element s n => sizes[s]?.all (n < ·)
  | _ => true

def Val.allProper (sizes : Std.HashMap Nat Nat) : List Val → Bool
  | [] => true
  | u :: us => u.proper sizes && allProper sizes us

end

/-- The value of a constant that a model does not mention, for sorts where there is
an obvious one. -/
def Srt.default : Srt → Option Val
  | .bool => some (.bool false)
  | .int => some (.int 0)
  | .real => some (.real 0)
  | .word w => some (.word w 0)
  | .declared s => some (.element s 0)
  | .datatype _ | .array _ _ => none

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

/-- Values for the symbols of a problem. -/
structure Model where
  tables : Std.HashMap Symbol Table := {}
  /-- How many values a declared sort has, if there are finitely many. -/
  sizes : Std.HashMap Nat Nat := {}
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
