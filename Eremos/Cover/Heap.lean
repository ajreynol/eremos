/-!
# A priority queue of terms

A binary heap of numbers below a fixed size, ordered by a score that changes.
-/

namespace Eremos.Cover

structure Heap where
  score : FloatArray
  heap : Array Nat := #[]
  /-- The position of each term in `heap` plus one, or `0` if it is not there. -/
  place : Array Nat
deriving Inhabited

namespace Heap

def ofSize (n : Nat) : Heap where
  score := ⟨Array.replicate n 0⟩
  place := Array.replicate n 0

/-- Make room for more terms. -/
def extend (h : Heap) (more : Nat) : Heap := { h with
  score := more.fold (init := h.score) fun _ _ score => score.push 0
  place := h.place ++ Array.replicate more 0 }

@[inline] private def put (h : Heap) (i t : Nat) : Heap :=
  { h with heap := h.heap.set! i t, place := h.place.set! t (i + 1) }

@[inline] private def before (h : Heap) (t u : Nat) : Bool := h.score.get! t > h.score.get! u

private partial def up (h : Heap) (i t : Nat) : Heap :=
  if i == 0 then h.put i t
  else
    let parent := (i - 1) / 2
    let u := h.heap[parent]!
    if h.before t u then (h.put i u).up parent t else h.put i t

private partial def down (h : Heap) (i t : Nat) : Heap :=
  let left := 2 * i + 1
  if left ≥ h.heap.size then h.put i t
  else
    let right := left + 1
    let child := if right < h.heap.size && h.before h.heap[right]! h.heap[left]! then right else left
    let u := h.heap[child]!
    if h.before u t then (h.put i u).down child t else h.put i t

def insert (h : Heap) (t : Nat) : Heap :=
  if h.place[t]! != 0 then h
  else
    let i := h.heap.size
    { h with heap := h.heap.push t }.up i t

/-- Remove the term with the highest score. -/
def pop (h : Heap) : Option Nat × Heap :=
  if h.heap.isEmpty then (none, h)
  else
    let t := h.heap[0]!
    let last := h.heap.back!
    let h := { h with heap := h.heap.pop, place := h.place.set! t 0 }
    (some t, if h.heap.isEmpty then h else h.down 0 last)

def bump (h : Heap) (t : Nat) (by_ : Float) : Heap :=
  let h := { h with score := h.score.set! t (h.score.get! t + by_) }
  let i := h.place[t]!
  if i == 0 then h else h.up (i - 1) t

/-- Multiply every score, which keeps the order. -/
def rescale (h : Heap) (factor : Float) : Heap :=
  { h with score := ⟨h.score.data.map (· * factor)⟩ }

end Heap

/-! ## Numbers in order -/

/-- Some numbers, the largest first. -/
structure Queue where
  heap : Array Nat := #[]

namespace Queue

private partial def up (a : Array Nat) (i x : Nat) : Array Nat :=
  if i == 0 then a.set! i x
  else
    let parent := (i - 1) / 2
    let y := a[parent]!
    if y < x then up (a.set! i y) parent x else a.set! i x

private partial def down (a : Array Nat) (i x : Nat) : Array Nat :=
  let left := 2 * i + 1
  if left ≥ a.size then a.set! i x
  else
    let right := left + 1
    let child := if right < a.size && a[left]! < a[right]! then right else left
    let y := a[child]!
    if x < y then down (a.set! i y) child x else a.set! i x

def insert (q : Queue) (x : Nat) : Queue := let i := q.heap.size; ⟨up (q.heap.push x) i x⟩

def max? (q : Queue) : Option Nat := q.heap[0]?

/-- Remove the largest number. -/
def pop (q : Queue) : Queue :=
  if q.heap.isEmpty then q
  else
    let last := q.heap.back!
    let heap := q.heap.pop
    ⟨if heap.isEmpty then heap else down heap 0 last⟩

end Queue

end Eremos.Cover
