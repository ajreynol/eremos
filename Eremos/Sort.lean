/-!
# Sorts

A sort describes itself completely. The sort of a datatype contains its declaration, as
it does in Logos, and does not refer to a table elsewhere.

Datatypes that refer to each other are declared together, in a block. Logos accepts a
block only if each of its datatypes has a constructor whose fields refer to datatypes
further down, and to no others of the block. That shows that the datatypes have values.
Every block of datatypes that have values can be put in such an order, which is up to who
builds it.
-/

namespace Eremos

mutual

/-- The sort of a field of a constructor. -/
inductive Field where
  | bool
  | int
  | real
  | string
  | word (width : Nat)
  | declared (id : Nat)
  /-- A datatype of the block that the field is in. -/
  | inner (name : String)
  /-- A datatype of another block. -/
  | outer (name : String) (block : Block)
  /-- Arrays. As in Logos, their indices and elements are not datatypes of the block. -/
  | array (index element : Field)
  /-- Finite sets. Their elements are not datatypes of the block either. -/
  | set (element : Field)

/-- The sorts of the fields of a constructor. -/
inductive Fields where
  | nil
  | cons (field : Field) (rest : Fields)

inductive Constructors where
  | nil
  | cons (fields : Fields) (rest : Constructors)

/-- Datatypes that can refer to each other. -/
inductive Block where
  | nil
  | cons (name : String) (constructors : Constructors) (rest : Block)

end

deriving instance DecidableEq for Field, Fields, Constructors, Block

def Block.find (name : String) : Block → Option Constructors
  | .nil => none
  | .cons n cs rest => if name = n then some cs else rest.find name

def Block.has (b : Block) (name : String) : Bool := (b.find name).isSome

def Constructors.get? : Constructors → Nat → Option Fields
  | .nil, _ => none
  | .cons fs _, 0 => some fs
  | .cons _ rest, n + 1 => rest.get? n

def Constructors.length : Constructors → Nat
  | .nil => 0
  | .cons _ rest => rest.length + 1

/-- The fields refer to no other datatypes of the block than those in `rest`. -/
def Fields.grounded (rest : Block) : Fields → Bool
  | .nil => true
  | .cons (.inner n) fs => rest.has n && fs.grounded rest
  | .cons _ fs => fs.grounded rest

def Constructors.grounded (rest : Block) : Constructors → Bool
  | .nil => false
  | .cons fs cs => fs.grounded rest || cs.grounded rest

/-- Whether the sort does not depend on the block that the field is in. -/
def Field.closed : Field → Bool
  | .inner _ => false
  | _ => true

mutual

/-- Whether Logos accepts a field of a datatype in the block `all`. -/
def Field.valid : Field → (all : Block) → Bool
  | .inner n, all => all.has n
  | .outer n b, _ => b.has n && b.validIn b
  | .array f g, all => f.closed && g.closed && f.valid all && g.valid all
  | .set f, all => f.closed && f.valid all
  | .bool, _ | .int, _ | .real, _ | .string, _ | .word _, _ | .declared _, _ => true

def Fields.valid : Fields → (all : Block) → Bool
  | .nil, _ => true
  | .cons f fs, all => f.valid all && fs.valid all

def Constructors.valid : Constructors → (all : Block) → Bool
  | .nil, _ => true
  | .cons fs cs, all => fs.valid all && cs.valid all

/-- Whether Logos accepts these datatypes of the block `all`. -/
def Block.validIn : Block → (all : Block) → Bool
  | .nil, _ => true
  | .cons n cs rest, all =>
    cs.valid all && cs.grounded rest && !rest.has n && rest.validIn all

end

/-- One datatype of a block that Logos accepts. -/
structure Datatype where
  name : String
  block : Block
  valid : (block.has name && block.validIn block) = true

/-- Terms of one problem mostly share a block, so its address is compared first. -/
instance : DecidableEq Datatype := fun ⟨n, b, _⟩ ⟨m, c, _⟩ =>
  if hn : n = m then
    match withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) b c fun _ => inferInstance with
    | .isTrue hb => .isTrue (by subst hn hb; rfl)
    | .isFalse hb => .isFalse (by simp [hb])
  else .isFalse (by simp [hn])

instance : Hashable Datatype := ⟨fun d => hash d.name⟩
instance : Repr Datatype := ⟨fun d _ => repr d.name⟩

/-- The sort of a term. -/
inductive Srt where
  | bool
  | int
  | real
  | string
  /-- Bit-vectors of the given width. -/
  | word (width : Nat)
  /-- A sort that a script declares, about which nothing is known. The number tells such
  sorts apart. -/
  | declared (id : Nat)
  | datatype (d : Datatype)
  /-- Arrays. Each has the same element at all but finitely many indices, as in Logos. -/
  | array (index element : Srt)
  /-- Finite sets. -/
  | set (element : Srt)
deriving DecidableEq, Repr, Hashable, Inhabited

/-! ## The fields of a datatype -/

def Field.srt (all : Block) (hall : all.validIn all = true) :
    (f : Field) → f.valid all = true → Srt
  | .bool, _ => .bool
  | .int, _ => .int
  | .real, _ => .real
  | .string, _ => .string
  | .word w, _ => .word w
  | .declared id, _ => .declared id
  | .inner n, h => .datatype ⟨n, all, by rw [hall, Bool.and_true]; simpa [Field.valid] using h⟩
  | .outer n b, h => .datatype ⟨n, b, by simpa [Field.valid] using h⟩
  | .array f g, h =>
    .array (f.srt all hall (by simp_all [Field.valid])) (g.srt all hall (by simp_all [Field.valid]))
  | .set f, h => .set (f.srt all hall (by simp_all [Field.valid]))

def Fields.srts (all : Block) (hall : all.validIn all = true) :
    (fs : Fields) → fs.valid all = true → List Srt
  | .nil, _ => []
  | .cons f fs, h =>
    f.srt all hall (by simp_all [Fields.valid]) :: fs.srts all hall (by simp_all [Fields.valid])

theorem Constructors.valid_get? {all : Block} {fs : Fields} :
    ∀ {cs : Constructors} {c : Nat}, cs.valid all = true → cs.get? c = some fs → fs.valid all = true
  | .cons _ _, 0, h, hc => by simp_all [Constructors.valid, Constructors.get?]
  | .cons _ cs, _ + 1, h, hc =>
    valid_get? (cs := cs) (by simp_all [Constructors.valid]) (by simpa [Constructors.get?] using hc)

theorem Block.valid_find {all : Block} {n : String} {cs : Constructors} :
    ∀ {b : Block}, b.validIn all = true → b.find n = some cs → cs.valid all = true
  | .cons _ _ b, h, hn => by
    simp only [Block.validIn, Bool.and_eq_true] at h
    simp only [Block.find] at hn
    split at hn
    · cases hn; exact h.1.1.1
    · exact valid_find h.2 hn

namespace Datatype

theorem block_valid (d : Datatype) : d.block.validIn d.block = true :=
  (Bool.and_eq_true _ _ ▸ d.valid).2

def constructors (d : Datatype) : Constructors := (d.block.find d.name).getD .nil

theorem constructors_valid (d : Datatype) : d.constructors.valid d.block = true := by
  unfold constructors
  cases h : d.block.find d.name with
  | none => simp [Constructors.valid]
  | some cs => exact Block.valid_find d.block_valid h

/-- The number of constructors. -/
def size (d : Datatype) : Nat := d.constructors.length

/-- The sorts of the fields of the constructor with index `c`, if there is one. -/
def fields (d : Datatype) (c : Nat) : Option (List Srt) :=
  match h : d.constructors.get? c with
  | none => none
  | some fs => some (fs.srts d.block d.block_valid (Constructors.valid_get? d.constructors_valid h))

end Datatype

end Eremos
