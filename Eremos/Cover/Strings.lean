import Eremos.Cover.Classes

/-!
# Looking for strings

When every Boolean has a value, the simplex gives every string a length. Then a string is a row of
cells, one for each character, and equations, concatenations and parts say which cells have the same
character. What regular expressions say is a constraint on a row of cells: it leaves some characters for
each, which an automaton finds in two passes.

If this gives every cell a character, there are words for all strings. If not, there is an axiom that is false
for these lengths (`Eremos/Cover/TextAxioms.lean`), and which rules out as many others as possible.

Nothing here is proven.
-/

namespace Eremos.Cover

/-! ## Characters -/

/-- A set of characters: ranges in increasing order. -/
abbrev Chars := List (Nat × Nat)

namespace Chars

def full : Chars := [(0, Text.maxChar)]

def inter : Chars → Chars → Chars
  | [], _ | _, [] => []
  | (a, b) :: as, (c, d) :: cs =>
    let rest := if b < d then inter as ((c, d) :: cs) else inter ((a, b) :: as) cs
    if max a c ≤ min b d then (max a c, min b d) :: rest else rest
termination_by as cs => as.length + cs.length

/-- Ranges in any order as a set. -/
def ofRanges (rs : List (Nat × Nat)) : Chars :=
  let rs := rs.mergeSort fun a b => a.1 ≤ b.1
  (rs.foldl (init := []) fun (done : List (Nat × Nat)) (a, b) => match done with
    | (c, d) :: rest => if a ≤ d + 1 then (c, max b d) :: rest else (a, b) :: done
    | [] => [(a, b)]).reverse

def single? : Chars → Option Nat
  | [(a, b)] => if a == b then some a else none
  | _ => none

def has (s : Chars) (c : Nat) : Bool := s.any fun (a, b) => a ≤ c && c ≤ b

/-- The other characters of the set. -/
def without (s : Chars) (c : Nat) : Chars := s.flatMap fun (a, b) =>
  if c < a || b < c then [(a, b)]
  else (if a < c then [(a, c - 1)] else []) ++ if c < b then [(c + 1, b)] else []

def size (s : Chars) : Nat := s.foldl (fun n (a, b) => n + (b + 1 - a)) 0

/-- The character with this number in the set. -/
def nth : Chars → Nat → Nat
  | [], _ => 0
  | (a, b) :: rest, n => if n ≤ b - a then a + n else nth rest (n - (b + 1 - a))

/-- Characters that are easy to read. -/
def readable : List Nat :=
  List.range' 97 26 ++ List.range' 65 26 ++ List.range' 48 10

/-- A character of the set, if possible one that is not in `used`. -/
def pick (s : Chars) (used : Std.HashSet Nat) (seed : Nat) : Nat :=
  let new (c : Nat) : Bool := s.has c && !used.contains c
  match readable.find? new with
  | some c => c
  | none =>
    let n := s.size
    let tries := (List.range (min n 100)).map fun k => s.nth ((seed + k) % n)
    (tries.find? new).getD ((readable.find? s.has).getD (s.nth (seed % max n 1)))

end Chars

/-! ## Automata -/

/-- The derivatives of regular expressions, each with a number. -/
structure Automata where
  states : Array Regex := #[]
  index : Std.HashMap Regex Nat := {}
  /-- For each state, the next ones with the characters that lead there. A string can be read in
  several ways, since the members of a union are different states. -/
  steps : Array (Option (List ((Nat × Nat) × Nat))) := #[]
deriving Inhabited

/-- The most states. -/
def maxStates : Nat := 40000

abbrev AutomataM := StateM Automata

namespace Automata

def state (r : Regex) : AutomataM Nat := modifyGet fun a =>
  match a.index[r]? with
  | some i => (i, a)
  | none => (a.states.size, { a with
      states := a.states.push r, index := a.index.insert r a.states.size, steps := a.steps.push none })

def step (i : Nat) : AutomataM (List ((Nat × Nat) × Nat)) := do
  if let some s := (← get).steps[i]! then return s
  let cases := (← get).states[i]!.derive
  let mut found := []
  let mut lo := 0
  for (h, r) in cases do
    for s in r.unionParts do found := ((lo, h), ← state s) :: found
    lo := h + 1
  let s := found.reverse
  modify fun a => { a with steps := a.steps.set! i (some s) }
  return s

def nullable (a : Automata) (i : Nat) : Bool := a.states[i]!.nullable

/-- The states after one more character. -/
def next (from_ : List Nat) : AutomataM (List Nat) := do
  let mut seen : Std.HashSet Nat := {}
  let mut found := []
  for i in from_ do
    for (_, j) in ← step i do
      unless seen.contains j do
        seen := seen.insert j
        found := j :: found
  return found

/-- If the expression matches no string of length `n`, the range around it of the lengths of which it
matches none. -/
def gap (r : Regex) (n : Nat) : AutomataM (Option (Nat × Option Nat)) := do
  if r == .none then return some (0, none)
  if n < r.least then return some (0, some (r.least - 1))
  if let some m := r.most then
    if m < n then return some (m + 1, none)
  let mut current := [← state r]
  let mut lo := 0
  for k in [0:n] do
    let a ← get
    if a.states.size > maxStates then return none
    if current.any a.nullable then lo := k + 1
    current ← next current
    if current.isEmpty then return some (lo, none)
  let a ← get
  if current.any a.nullable then return none
  let mut seen : Std.HashSet Nat := .ofList current
  let mut k := n
  while true do
    if (← get).states.size > maxStates then return none
    k := k + 1
    let mut fresh := []
    for i in ← next current do
      unless seen.contains i do
        seen := seen.insert i
        fresh := i :: fresh
    if fresh.isEmpty then return some (lo, none)
    let a ← get
    if fresh.any a.nullable then return some (lo, some (k - 1))
    current := fresh
  return none

end Automata

/-! ## The cell -/

/-- What the search knows. -/
structure TextView where
  graph : Graph
  doms : Array Dom
  classes : Classes
  /-- The value of an expression in the solution of the simplex. -/
  value : Linear → Int
  matters : Nat → Bool
  /-- The codes that are not negative, and their strings. -/
  codes : Array (Nat × Nat)

/-- What to do about the strings in a cell. -/
inductive TextNeed where
  | split (t : Nat) (d : Dom)
  | say (a : TextAxiom)
  /-- Say more about the operator of this node, whose string has this length. -/
  | expand (i length : Nat)
  /-- Say what this node means. -/
  | define (i : Nat)
  /-- The string of the index `r` has what is looked for at the position `j`. -/
  | occurrence (r : Nat) (j : Linear)
  /-- Say where the sides of this equation differ. -/
  | differ (e : Nat)
  | equation (a b : Nat)
  /-- The code of the character of this string at this position. -/
  | character (t k : Nat)
deriving Inhabited

inductive TextResult where
  | needs (all : List TextNeed)
  /-- Words for the classes, by their roots. -/
  | words (all : Std.HashMap Nat Text)
  | unknown (why : String)
deriving Inhabited

namespace TextView

def truth (v : TextView) (n : Nat) : Option Bool := v.doms[n]!.point?.map (· != 0)

def root (v : TextView) (t : Nat) : Nat := v.classes.root[t]!

def lengthOf (v : TextView) (t : Nat) : Nat := (v.value ((v.graph.lengths.getD t none).getD {})).toNat

/-- The only string that a term can be. -/
def textOf (v : TextView) (t : Nat) : Option Text := v.doms[t]!.text?

/-! ### Clauses that are false -/

/-- Whether a member of a cover holds for the numbers and the classes. -/
def holds (v : TextView) (l : Nat × Dom) : Option Bool :=
  let (n, d) := l
  let g := v.graph
  match g.sorts[n]! with
  | some .int => some (d.has (v.value (.term n)))
  | some .bool =>
    let says (b : Bool) : Bool := d.has (if b then 1 else 0)
    match v.truth n, g.nodes[n]! with
    | some b, _ => some (says b)
    | none, ⟨.le, [a, b]⟩ => some (says (0 ≤ v.value (g.linears[b]!.sub g.linears[a]!)))
    | none, ⟨.eq, [a, b]⟩ => if v.root a == v.root b then some (says true) else none
    | none, _ => none
  | _ => none

/-- A member to split on, of the first clause that does not hold. -/
def violated (v : TextView) : Option (Nat × Dom) :=
  v.graph.clauses.findSome? fun (c, _) =>
    if c.any (v.holds · == some true) then none
    else c.find? fun (n, d) => !v.doms[n]!.disjoint d

/-! ### Chains -/

/-- An edge of the forest between terms of one class. -/
def neighbours (v : TextView) (t : Nat) : List (Nat × Link) :=
  let own := (v.classes.edge t).toList
  let others := v.classes.terms[v.root t]!.toList.filterMap fun u => match v.classes.edge u with
    | some (w, l) => if w == t then some (u, l) else none
    | none => none
  own ++ others

/-- Where a character also is, or two terms whose equation is needed to say so. -/
abbrev Edge := Hop ⊕ (Nat × Nat)

/-- The same character in other terms. -/
def around (v : TextView) (t k : Nat) : List (Nat × Nat × Edge) := Id.run do
  let g := v.graph
  let mut found := []
  match g.nodes[t]! with
  | ⟨.text .append, [a, b]⟩ =>
    let n := v.lengthOf a
    found := if k < n then [(a, k, .inl .first)] else [(b, k - n, .inl .second)]
  | ⟨.text .substr, [s, i, _]⟩ => found := [(s, k + (v.value g.linears[i]!).toNat, .inl .whole)]
  | _ => pure ()
  for r in g.uses.functions[t]! do
    unless v.matters r do continue
    match g.nodes[r]! with
    | ⟨.text .append, [a, b]⟩ =>
      if a == t then found := (r, k, .inl (.made r true)) :: found
      if b == t then found := (r, k + v.lengthOf a, .inl (.made r false)) :: found
    | ⟨.text .substr, [s, i, _]⟩ =>
      if s == t then
        let j := (k : Int) - v.value g.linears[i]!
        if 0 ≤ j && j < v.lengthOf r then found := (r, j.toNat, .inl (.part r)) :: found
    | _ => pure ()
  for (u, l) in v.neighbours t do
    let e := match l with
      | .equation e => some e
      | _ => (g.equation t u).filter (v.truth · == some true)
    found := (u, k, match e with
      | some e => .inl (.equal e)
      | none => .inr (t, u)) :: found
  return found

/-- The most characters to look at for a chain. -/
def maxChain : Nat := 200000

/-- The shortest way from a character to one that is good, and that one. -/
def path (v : TextView) (t k : Nat) (good : Nat → Nat → Bool) :
    Option (List Edge × Nat × Nat) := Id.run do
  let mut queue : Array (Nat × Nat × Option (Nat × Edge)) := #[(t, k, none)]
  let mut seen : Std.HashSet (Nat × Nat) := .ofList [(t, k)]
  let mut next := 0
  while next < queue.size && next < maxChain do
    let (t, k, _) := queue[next]!
    if good t k then
      let mut edges := []
      let mut at_ := next
      for _ in [0:queue.size] do
        match queue[at_]!.2.2 with
        | some (before, e) =>
          edges := e :: edges
          at_ := before
        | none => break
      return some (edges, t, k)
    for (u, j, e) in v.around t k do
      unless seen.contains (u, j) do
        seen := seen.insert (u, j)
        queue := queue.push (u, j, some (next, e))
    next := next + 1
  return none

/-- A chain, or the equations that it needs. -/
def chain (start : Start) (edges : List Edge) (stop : Stop) : List TextNeed :=
  let missing := edges.filterMap fun
    | .inr (a, b) => some (.equation a b)
    | .inl _ => none
  if missing.isEmpty then
    let hops := edges.filterMap fun
      | .inl h => some h
      | .inr _ => none
    [.say (.chain { start, hops, stop })]
  else missing

def literalAt (v : TextView) (t : Nat) : Option Text := textAt v.graph.textTables t

/-- The largest range around a position in which no character of a string is good. -/
def rangeAround (s : Text) (k : Nat) (good : Nat → Bool) : Option Int × Option Int :=
  let marks := s.zipIdx.filter (good ·.1)
  let lo := (marks.filter (·.2 < k)).getLast?.map fun (_, j) => ((j : Int) + 1)
  let hi := (marks.find? (k < ·.2)).map fun (_, j) => ((j : Int) - 1)
  (lo, hi)

/-- What says which character a cell has. -/
inductive Source where
  | literal (t k : Nat)
  /-- The code of a string of one character. -/
  | code (n : Nat)
  /-- The number that a string stands for. -/
  | number (r : Nat)
deriving Inhabited

/-- More about the operator of a node. -/
def expansion (v : TextView) (i : Nat) : TextNeed :=
  .expand i (v.lengthOf (v.graph.nodes[i]!.args.headD 0))

/-- Two sources say that a cell has different characters. -/
def clash (v : TextView) (a b : Source) (c d : Nat) : List TextNeed :=
  match a, b with
  | .number r, _ | _, .number r => [v.expansion r]
  | .literal t k, .literal .. =>
    let differs (u j : Nat) : Bool := match v.literalAt u with
      | some s => s[j]? != some c
      | none => false
    match v.path t k differs with
    | some (edges, u, j) =>
      let (lo, hi) := rangeAround ((v.literalAt u).getD []) j (· == c)
      chain (.literal t k) edges (.literal lo hi)
    | none => []
  | .literal t k, .code n | .code n, .literal t k =>
    let s := v.graph.nodes[n]!.args.headD 0
    let c := ((v.literalAt t).getD [])[k]?.getD 0
    match v.path t k fun u j => u == s && j == 0 with
    | some (edges, _, _) => chain (.literal t k) edges (.code n ((c : Int) < v.value (.term n)))
    | none => []
  | .code m, .code n =>
    let u := v.graph.nodes[m]!.args.headD 0
    let s := v.graph.nodes[n]!.args.headD 0
    match v.path u 0 fun w j => w == s && j == 0 with
    | some (edges, _, _) => chain (.code m) edges (.code n (c < d))
    | none => []

/-! ### Cells -/

/-- The classes with their cells. Cells with the same character are joined. -/
structure Cells where
  /-- The first cell of each class, and the length. -/
  rows : Std.HashMap Nat (Nat × Nat) := {}
  /-- The term that each class got its length from. -/
  parent : Array Nat := #[]
  known : Array (Option (Nat × Source)) := #[]
  /-- The codes that are about a cell. -/
  codes : List (Nat × Nat) := []
  needs : List TextNeed := []
deriving Inhabited

namespace Cells

partial def find (c : Cells) (i : Nat) : Nat := if c.parent[i]! == i then i else c.find c.parent[i]!

/-- The cell of a class at a position. -/
def at_ (c : Cells) (r k : Nat) : Nat := match c.rows[r]? with
  | some (first, _) => c.find (first + k)
  | none => 0

/-- The cells of a class. -/
def row (c : Cells) (r : Nat) : Array Nat := match c.rows[r]? with
  | some (first, n) => (Array.range' first n).map c.find
  | none => #[]

end Cells

/-- The most cells. -/
def maxCells : Nat := 1000000

def join (v : TextView) (c : Cells) (i j : Nat) : Cells :=
  let (i, j) := (c.find i, c.find j)
  if i == j then c
  else
    let (i, j) := (min i j, max i j)
    let c := { c with parent := c.parent.set! j i }
    match c.known[i]!, c.known[j]! with
    | none, some x => { c with known := c.known.set! i (some x) }
    | some (a, x), some (b, y) =>
      if a != b && c.needs.isEmpty then { c with needs := v.clash x y a b } else c
    | _, none => c

def tell (v : TextView) (c : Cells) (i a : Nat) (x : Source) : Cells :=
  let i := c.find i
  match c.known[i]! with
  | none => { c with known := c.known.set! i (some (a, x)) }
  | some (b, y) => if a != b && c.needs.isEmpty then { c with needs := v.clash y x b a } else c

/-- The digits of a number, with zeros in front, if there are not too many. -/
def digitsOf (n : Int) (length : Nat) : Option Text :=
  let s := Text.ofInt n
  if s.length ≤ length then some (List.replicate (length - s.length) 48 ++ s) else none

/-- Whether the text that a node replaces has the occurrences before it. -/
partial def isReached (v : TextView) (i : Nat) : Bool := match v.graph.after[i]? with
  | some (k, r) => 0 ≤ v.value (.term k) && v.isReached r
  | none => true

/-- The strings that matter. -/
def strings (v : TextView) : Array Nat :=
  -- What only occurs below a quantifier has no length until an instance needs it.
  v.graph.ground.filter fun t =>
    v.graph.isText t && v.matters t && (v.graph.lengths.getD t none).isSome

def cells (v : TextView) (strings : Array Nat) : Except (List TextNeed) Cells := do
  let g := v.graph
  let mut c : Cells := {}
  for t in strings do
    let n := v.lengthOf t
    let r := v.root t
    match c.rows[r]? with
    | none =>
      if c.parent.size + n > maxCells then throw []
      c := { c with
        rows := c.rows.insert r (c.parent.size, n)
        parent := c.parent ++ Array.range' c.parent.size n, known := c.known ++ Array.replicate n none }
    | some (_, m) =>
      if n != m then
        -- Equal terms have equal lengths if an equation says so.
        let edge : Option (Nat × Nat × Link) := v.classes.terms[r]!.findSome? fun u =>
          match v.classes.edge u with
          | some (w, l) => if v.lengthOf u != v.lengthOf w then some (u, w, l) else none
          | none => none
        match edge with
        | some (_, _, .equation e) => throw [.define e]
        | some (u, w, _) => throw [.equation u w]
        | none => throw []
  for t in strings do
    let r := v.root t
    match g.nodes[t]! with
    | ⟨.text (.literal s), _⟩ =>
      for (a, k) in s.zipIdx do c := v.tell c (c.at_ r k) a (.literal t k)
    | ⟨.text .append, [a, b]⟩ =>
      let (n, m) := (v.lengthOf a, v.lengthOf b)
      for k in [0:n] do c := v.join c (c.at_ r k) (c.at_ (v.root a) k)
      for k in [0:m] do c := v.join c (c.at_ r (n + k)) (c.at_ (v.root b) k)
    | ⟨.text .substr, [s, i, _]⟩ =>
      let i := (v.value g.linears[i]!).toNat
      for k in [0:v.lengthOf t] do c := v.join c (c.at_ r k) (c.at_ (v.root s) (i + k))
    | _ => pure ()
    unless c.needs.isEmpty do throw c.needs
  for i in g.uses.functions.size.fold (init := #[]) (fun i _ a => if v.matters i then a.push i else a) do
    match g.nodes[i]! with
    | ⟨.text .toCode, [s]⟩ =>
      let n := v.value (.term i)
      if 0 ≤ n && v.lengthOf s == 1 then
        c := v.tell c (c.at_ (v.root s) 0) n.toNat (.code i)
        c := { c with codes := (c.at_ (v.root s) 0, i) :: c.codes }
    | ⟨.text .toInt, [s]⟩ =>
      let n := v.value (.term i)
      let explained := if v.lengthOf s == 1 then g.index.contains ⟨.text .toCode, [s]⟩
        else g.unfolded.contains i
      if 0 ≤ n && !explained then
        match digitsOf n (v.lengthOf s) with
        | some digits =>
          for (a, k) in digits.zipIdx do c := v.tell c (c.at_ (v.root s) k) a (.number i)
        | none => throw [.say (.meaning (.short i (v.lengthOf s)))]
    | ⟨.text .ofInt, [n]⟩ =>
      let k := v.value g.linears[n]!
      if 0 ≤ k then
        let digits := (Text.ofInt k).length
        if digits < v.lengthOf i then throw [.say (.meaning (.long i digits))]
    | ⟨.text .replaceAll, [s, u, _]⟩ =>
      -- Without an occurrence, what is behind it is not shorter, and nothing depends on it.
      if 0 < v.lengthOf u && !g.unfolded.contains i && v.isReached i then
        let start := (g.index[(⟨.int 0, []⟩ : Node)]?).getD 0
        if let some k := g.index[(⟨.text .indexOf, [s, u, start]⟩ : Node)]? then
          if 0 ≤ v.value (.term k) then throw [.expand i 0]
    | _ => pure ()
    unless c.needs.isEmpty do throw c.needs
  return c

/-! ### Constraints -/

/-- The characters in these cells are a string that the expression matches. -/
structure Row where
  cells : Array Nat
  regex : Regex
  /-- The term that this is about. -/
  term : Nat
  /-- Others with the same cells that this is about too. -/
  more : List Nat := []
deriving Inhabited

def without (s : Text) : Regex := .comp (containing s)

/-- What regular expressions and similar operators say. What they say of the same cells is one row. -/
def rowsOf (v : TextView) (c : Cells) (merge : Bool) : Array Row := Id.run do
  let g := v.graph
  let mut rows : Array Row := #[]
  let mut index : Std.HashMap (Array Nat) Nat := {}
  for i in g.ground do
    unless v.matters i do continue
    let ⟨.text f, args⟩ := g.nodes[i]! | continue
    let row : Option Row := match f, args with
      | .member r, [t] => (v.truth i).map fun b =>
        { cells := c.row (v.root t), regex := if b then r else .comp r, term := t }
      | .indexOf, [t, u, j] => match v.textOf u with
        | some s =>
          let (n, k, j) := (v.lengthOf t, v.value (.term i), v.value g.linears[j]!)
          let stop := if 0 ≤ k then k.toNat + s.length - 1 else n
          -- Nothing is before an occurrence at `j` itself.
          if 0 ≤ j && j ≤ n && k != j && j.toNat + s.length ≤ stop then some {
            cells := (c.row (v.root t)).extract j.toNat stop, regex := without s, term := t }
          else none
        | none => none
      | _, _ => none
    let some row := row | continue
    let row := { row with regex := row.regex.simplify }
    match if merge then index[row.cells]? else none with
    | some j => rows := rows.modify j fun old => { old with
        regex := .mkInter old.regex row.regex
        more := if row.term == old.term || old.more.contains row.term then old.more
          else row.term :: old.more }
    | none =>
      index := index.insert row.cells rows.size
      rows := rows.push row
  return rows

/-- The characters that are left for each cell of a row, or `none` if there is no string. -/
def narrow (row : Row) (allowed : Array Chars) : AutomataM (Option (Array Chars)) := do
  let start ← Automata.state row.regex
  let mut layers : Array (List Nat) := #[[start]]
  for i in row.cells do
    let mut seen : Std.HashSet Nat := {}
    let mut next := []
    for q in layers.back! do
      for ((lo, hi), r) in ← Automata.step q do
        unless seen.contains r do
          unless (allowed[i]!.inter [(lo, hi)]).isEmpty do
            seen := seen.insert r
            next := r :: next
    if next.isEmpty then return none
    layers := layers.push next
  let a ← get
  let mut good : Std.HashSet Nat := .ofList (layers.back!.filter a.nullable)
  if good.isEmpty then return none
  let mut allowed := allowed
  for k in (List.range row.cells.size).reverse do
    let i := row.cells[k]!
    let mut before : Std.HashSet Nat := {}
    let mut left := []
    for q in layers[k]! do
      for (range, r) in ← Automata.step q do
        if good.contains r then
          let cs := allowed[i]!.inter [range]
          unless cs.isEmpty do
            before := before.insert q
            left := cs ++ left
    let rest := Chars.ofRanges left
    if rest.isEmpty then return none
    if rest != allowed[i]! then allowed := allowed.set! i rest
    good := before
  return some allowed

/-- Narrow all rows until nothing changes. Returns a row for which there is no string, if there is
one. -/
def narrowAll (rows : Array Row) (users : Std.HashMap Nat (List Nat)) (start : List Nat)
    (allowed : Array Chars) : AutomataM (Except Nat (Array Chars)) := do
  let mut allowed := allowed
  let mut queue := start
  let mut waiting : Std.HashSet Nat := .ofList start
  while !queue.isEmpty do
    let j := queue.headD 0
    queue := queue.tail
    waiting := waiting.erase j
    if (← get).states.size > maxStates then return .ok allowed
    let some new ← narrow rows[j]! allowed | return .error j
    for i in rows[j]!.cells do
      if new[i]! != allowed[i]! then
        for u in users.getD i [] do
          if u != j && !waiting.contains u then
            waiting := waiting.insert u
            queue := queue ++ [u]
    allowed := new
  return .ok allowed

/-- The most cells to try values for. -/
def maxTried : Nat := 3000

/-- Choose a character for each cell of the rows. -/
partial def choose (rows : Array Row) (users : Std.HashMap Nat (List Nat)) (order : List Nat)
    (allowed : Array Chars) (used : Std.HashSet Nat) (fuel : Nat) :
    AutomataM (Option (Array Chars) × Nat) := do
  match order with
  | [] => return (some allowed, fuel)
  | i :: rest =>
    if allowed[i]!.single?.isSome then return ← choose rows users rest allowed used fuel
    let first := allowed[i]!.pick used i
    -- Other characters lead to other states only if they are in other ranges.
    let others := (allowed[i]!.take 8).map (·.1)
    let mut fuel := fuel
    for c in (first :: others).eraseDups do
      if fuel == 0 then return (none, 0)
      fuel := fuel - 1
      match ← narrowAll rows users (users.getD i []) (allowed.set! i [(c, c)]) with
      | .error _ => pure ()
      | .ok allowed =>
        let (found, left) ← choose rows users rest allowed (used.insert c) fuel
        fuel := left
        if found.isSome then return (found, fuel)
    return (none, fuel)

/-- Choose a string for a row whose cells are in no other one, from left to right. -/
def walk (row : Row) (allowed : Array Chars) (used : Std.HashSet Nat) :
    AutomataM (Array Chars × Std.HashSet Nat) := do
  -- The states from which the end can be reached.
  let start ← Automata.state row.regex
  let mut layers : Array (List Nat) := #[[start]]
  for i in row.cells do
    let mut seen : Std.HashSet Nat := {}
    let mut next := []
    for q in layers.back! do
      for (range, r) in ← Automata.step q do
        unless seen.contains r || (allowed[i]!.inter [range]).isEmpty do
          seen := seen.insert r
          next := r :: next
    layers := layers.push next
  let a ← get
  let mut good : Std.HashSet Nat := .ofList (layers.back!.filter a.nullable)
  let mut goods := [good]
  for k in (List.range row.cells.size).reverse do
    let mut before : Std.HashSet Nat := {}
    for q in layers[k]! do
      for (range, r) in ← Automata.step q do
        if good.contains r && !(allowed[row.cells[k]!]!.inter [range]).isEmpty then
          before := before.insert q
    good := before
    goods := good :: goods
  let mut (allowed, used) := (allowed, used)
  let mut q := start
  let mut left := goods.tail
  for i in row.cells do
    let next := left.headD {}
    left := left.tail
    let steps := (← Automata.step q).filter (next.contains ·.2)
    let options := Chars.ofRanges (steps.flatMap fun (range, _) => allowed[i]!.inter [range])
    let c := options.pick used i
    allowed := allowed.set! i [(c, c)]
    used := used.insert c
    q := ((steps.find? fun ((lo, hi), _) => lo ≤ c && c ≤ hi).map (·.2)).getD q
  return (allowed, used)

/-- The most positions to try for a difference between two strings. -/
def maxDifferences : Nat := 50

/-- What is left for the cells if two rows of them differ somewhere. Now they have the same characters. -/
def separate (rows : Array Row) (users : Std.HashMap Nat (List Nat)) (allowed : Array Chars)
    (character : Nat → Nat) (pairs : Array (Nat × Nat)) : AutomataM (Option (Array Chars)) := do
  let mut tries := 0
  for (i, j) in pairs do
    for (i, j) in if i == j then [] else [(i, j), (j, i)] do
      let c := character i
      let others := allowed[i]!.without c
      if tries < maxDifferences && !others.isEmpty then
        tries := tries + 1
        let start := (users.getD i [] ++ users.getD j []).eraseDups
        if let .ok all ← narrowAll rows users start ((allowed.set! i others).set! j [(c, c)]) then
          return some all
  return none

/-! ### Long strings

A string of thousands of characters has too many states, but its expression has a shortest string that
is easy to find. -/

/-- The least length for which this is tried first, and the greatest one. -/
def longWord : Nat := 64
def longestWord : Nat := 200000

/-- The most states to look at for a part of an expression. -/
def maxPart : Nat := 300

/-- A shortest string from a state, by breadth-first search. -/
def search (r : Regex) : AutomataM (Option Text) := do
  let start ← Automata.state r
  let mut seen : Std.HashSet Nat := {start}
  let mut layer : List (Nat × Text) := [(start, [])]
  while !layer.isEmpty do
    let mut next := []
    for (q, w) in layer do
      if (← get).nullable q then return some w.reverse
      for (range, r) in ← Automata.step q do
        unless seen.contains r do
          if seen.size > maxPart then return none
          seen := seen.insert r
          next := (r, Chars.pick [range] {} 0 :: w) :: next
    layer := next.reverse
  return none

/-- A string of the expression that is made of shortest ones for its parts. -/
def wordOf : Regex → AutomataM (Option Text)
  | .none => return none
  | .text s => return some s
  | .range lo hi => return if lo ≤ hi then some [Chars.pick [(lo, hi)] {} 0] else none
  | .append r s => do
    let some u ← wordOf r | return none
    let some w ← wordOf s | return none
    return some (u ++ w)
  | .union r s => do match ← wordOf r, ← wordOf s with
    | some u, some w => return some (if u.length ≤ w.length then u else w)
    | u, w => return u <|> w
  | .star _ => return some []
  | .loop lo hi r => do
    if hi < lo then return none
    if lo == 0 then return some []
    let some w ← wordOf r | return none
    return if lo * w.length ≤ longestWord then some (List.replicate lo w).flatten else none
  | r => search r

/-- Give each row such a string. If one has another length, return the row and that length. -/
def propose (rows : Array Row) (allowed : Array Chars) :
    AutomataM (Option (Array Chars) × Option (Nat × Nat)) := do
  let mut allowed := allowed
  for h : j in [0:rows.size] do
    let some w ← wordOf rows[j].regex | return (none, none)
    if w.length != rows[j].cells.size then return (none, some (j, w.length))
    for (c, i) in w.zip rows[j].cells.toList do
      unless allowed[i]!.has c do return (none, none)
      allowed := allowed.set! i [(c, c)]
  return (some allowed, none)

/-- Ask for a string of the length `n` for a row, if that is about a whole string and possible. -/
def ofLength (v : TextView) (c : Cells) (row : Row) (n : Nat) : Option TextNeed := do
  let m := v.lengthOf row.term
  guard ((c.row (v.root row.term)).size == row.cells.size && row.cells.size == m && m != n)
  -- The length can be a sum. Then change the first of its terms that can make the difference.
  let length ← v.graph.lengths.getD row.term none
  length.terms.findSome? fun (l, k) => do
    let ⟨lo, hi⟩ := v.doms[l]!.itv
    let wanted := v.value (.term l) + ((n : Int) - m)
    guard (k == 1 && lo.all (· ≤ wanted) && hi.all (wanted ≤ ·))
    return .split l (.num (if m < n then .atLeast wanted else .atMost wanted))

/-! ### Regular expressions for terms -/

/-- How many equations and parts to follow. -/
def maxForm : Nat := 40

/-- How many terms to look at for a form. -/
def maxTerms : Nat := 1000

/-- The codes that the cell allows for the node `n`. -/
def codesOf (v : TextView) (n : Nat) : Nat × Nat :=
  let itv := v.doms[n]!.itv
  ((itv.lo.getD 0).toNat, min (itv.hi.getD Text.maxChar).toNat Text.maxChar)

/-- What to say of a term. -/
structure Detail where
  /-- Codes have the value that the simplex gives them, and otherwise any that the cell allows. -/
  exact : Bool
  /-- The parts that a string is made of have the lengths that the simplex gives them. -/
  lengths : Bool
deriving Inhabited

/-- Where the part `r` of `t` is, which starts at `i`. If that is given from the end of the string, the axioms can
be about all lengths. -/
def placeOf (v : TextView) (t r i : Nat) : Location :=
  let start := v.graph.linears[i]!
  let k := (v.value start).toNat
  let length := (v.graph.lengths.getD t none).getD {}
  if !length.terms.isEmpty && (start.sub length).terms.isEmpty then
    .last (v.lengthOf t - k - v.lengthOf r)
  else .first k

/-- All that is known of a term. The state is how many more terms to look at. -/
partial def formOf (v : TextView) (detail : Detail) (t : Nat) (seen : List Nat) (depth : Nat) :
    StateM Nat Form := do
  let g := v.graph
  if (v.literalAt t).isSome then return .literal
  if (← get) == 0 then return .any
  modify (· - 1)
  let mut parts : List Form := []
  for n in g.uses.functions[t]! ++ g.uses.equations[t]! do
    if v.matters n then
      match g.nodes[n]! with
      | ⟨.text .toCode, _⟩ =>
        let value := v.value (.term n)
        if 0 ≤ value && v.lengthOf t == 1 then
          let (lo, hi) := if detail.exact then (value.toNat, value.toNat) else v.codesOf n
          if (lo, hi) != (0, Text.maxChar) then parts := .code n lo hi :: parts
      | ⟨.text .toInt, _⟩ =>
        if let some k := v.doms[n]!.point? then
          if 0 ≤ k then parts := .number n k.toNat :: parts
      | _ =>
        if let some b := v.truth n then
          if (factOf g.textTables t n).isSome then parts := .fact n b :: parts
  if let ⟨.text .append, [a, b]⟩ := g.nodes[t]! then
    let side (a : Nat) : StateM Nat Form := do
      let f ← v.formOf detail a [] depth
      let isMade := match g.nodes[a]! with
        | ⟨.text .append, _⟩ | ⟨.text (.literal _), _⟩ => true
        | _ => false
      if isMade || !detail.lengths then return f
      let n := v.lengthOf a
      return if f == .any then .within n n else .both f (.within n n)
    let f := .append (← side a) (← side b)
    if f != .append .any .any then parts := f :: parts
  if depth > 0 then
    for r in g.uses.functions[t]! do
      if let ⟨.text .substr, [s, i, _]⟩ := g.nodes[r]! then
        if s == t && v.matters r && v.lengthOf r > 0 then
          let f ← v.formOf detail r [] (depth - 1)
          let n := v.lengthOf r
          let f := if f == .any || !detail.lengths then f else .both f (.within n n)
          if f != .any then parts := .part r (v.placeOf t r i) f :: parts
    for (u, l) in v.neighbours t do
      if let .equation e := l then
        unless seen.contains u do
          let f ← v.formOf detail u (t :: seen) (depth - 1)
          if f != .any then parts := .equal e f :: parts
  match parts with
  | [] => return .any
  | f :: rest => return rest.foldl (fun g f => .both f g) f

/-- The most forms to try. -/
def maxWeaker : Nat := 300

/-- Leave out what is not needed for `isGood`. What is needed for a form is also needed for one that says
less, so each part is only tried once. The state is how many more forms to try. -/
partial def weaken (isGood : Form → AutomataM Bool) (form : Form) : AutomataM Form :=
  return (← (go id form).run maxWeaker).1
where
  attempt (f : Form) : StateT Nat AutomataM Bool := do
    if (← get) == 0 then return false
    modify (· - 1)
    isGood f
  /-- `whole` has the form around this part. -/
  go (whole : Form → Form) (form : Form) : StateT Nat AutomataM Form := do
    if form == .any then return .any
    if ← attempt (whole .any) then return .any
    match form with
    | .append f g =>
      let f ← go (whole <| .append · g) f
      return .append f (← go (whole <| .append f ·) g)
    | .both f g =>
      if ← attempt (whole f) then return ← go whole f
      if ← attempt (whole g) then return ← go whole g
      let f ← go (whole <| .both · g) f
      return .both f (← go (whole <| .both f ·) g)
    | .equal e f => return .equal e (← go (whole <| .equal e ·) f)
    | .part r p f =>
      let p ← if p != .inside && (← attempt (whole (.part r .inside f))) then pure .inside else pure p
      return .part r p (← go (whole <| .part r p ·) f)
    | f => return f

/-- The codes in a form. -/
def codesIn : Form → List (Nat × Nat × Nat)
  | .any | .literal | .fact .. | .number .. | .within .. => []
  | .code n lo hi => [(n, lo, hi)]
  | .append f g | .both f g => codesIn f ++ codesIn g
  | .equal _ f | .part _ _ f => codesIn f

/-- Another range for a code. -/
def withCode (n lo hi : Nat) : Form → Form
  | .code m a b => if m == n then .code n lo hi else .code m a b
  | .append f g => .append (withCode n lo hi f) (withCode n lo hi g)
  | .both f g => .both (withCode n lo hi f) (withCode n lo hi g)
  | .equal e f => .equal e (withCode n lo hi f)
  | .part r p f => .part r p (withCode n lo hi f)
  | f => f

/-- The ranges of lengths in a form. -/
def rangesIn : Form → List (Nat × Option Nat)
  | .within lo hi => [(lo, hi)]
  | .append f g | .both f g => rangesIn f ++ rangesIn g
  | .equal _ f | .part _ _ f => rangesIn f
  | _ => []

/-- The form with these ranges instead. -/
def withRanges (f : Form) (ranges : List (Nat × Option Nat)) : Form := (go f |>.run ranges).1
where
  go : Form → StateM (List (Nat × Option Nat)) Form
    | .within lo hi => modifyGet fun
      | (lo, hi) :: rest => (.within lo hi, rest)
      | [] => (.within lo hi, [])
    | .append f g => return .append (← go f) (← go g)
    | .both f g => return .both (← go f) (← go g)
    | .equal e f => return .equal e (← go f)
    | .part r p f => return .part r p (← go f)
    | f => return f

/-- Where characters start to differ for an expression. -/
def bounds : Regex → List Nat
  | .none => []
  | .text s => s.flatMap fun c => [c, c + 1]
  | .range lo hi => [lo, hi + 1]
  | .append r s | .union r s | .inter r s => bounds r ++ bounds s
  | .star r | .comp r | .loop _ _ r => bounds r

/-- The range of lengths around that of a term which the form rules out. -/
def ruledOut (v : TextView) (t : Nat) (f : Form) : AutomataM (Option (Nat × Option Nat)) := do
  let some (r, _) := f.regex v.graph.textTables t | return none
  Automata.gap r.simplify (v.lengthOf t)

/-- Larger ranges for the lengths of the parts, as far as the form still rules out the length of the
term. -/
def widen (form : Form) (ruledOut : Form → AutomataM (Option (Nat × Option Nat))) : AutomataM Form := do
  let mut ranges := (rangesIn form).toArray
  for k in [0:ranges.size] do
    let (lo, hi) := ranges[k]!
    let old := ranges
    let isGood (lo : Nat) (hi : Option Nat) : AutomataM Bool :=
      return (← ruledOut (withRanges form (old.set! k (lo, hi)).toList)).isSome
    let mut lo := lo
    if ← isGood 0 hi then lo := 0
    else
      let mut bad := 0
      for _ in [0:20] do
        if bad + 1 < lo then
          let m := (bad + lo) / 2
          if ← isGood m hi then lo := m else bad := m
    let mut hi := hi
    if let some h := hi then
      if ← isGood lo none then hi := none
      else
        -- First find a bound that is too large, and then the largest one that is not.
        let mut good := h
        let mut step := 1
        for _ in [0:20] do
          if ← isGood lo (some (good + step)) then
            good := good + step
            step := 2 * step
          else break
        while step > 1 do
          step := step / 2
          if ← isGood lo (some (good + step)) then good := good + step
        hi := some good
    ranges := ranges.set! k (lo, hi)
  return withRanges form ranges.toList

/-- An axiom that says that a term has another length, because of what is known of it. With lengths of parts,
it can also be one of these that is another one. -/
def explainLength (v : TextView) (t : Nat) (detail : Detail) : AutomataM (Option TextAxiom) := do
  let mut form := ((v.formOf detail t [] maxForm).run maxTerms).1
  if detail.lengths && (rangesIn form).isEmpty then return none
  -- The lengths of all parts say how long the string is, so the axiom does not have to.
  let ruledOut (f : Form) : AutomataM (Option (Nat × Option Nat)) := do
    let range ← v.ruledOut t f
    return if detail.lengths then range.filter (· == (0, none)) else range
  unless (← ruledOut form).isSome do return none
  form ← weaken (fun f => return (← ruledOut f).isSome) form
  form ← widen form ruledOut
  -- Codes can often be in a larger range.
  let some (r, _) := form.regex v.graph.textTables t | return none
  let marks := (0 :: (Text.maxChar + 1) :: bounds r).mergeSort.eraseDups.toArray
  for (n, lo, hi) in codesIn form do
    let mut (lo, hi) := (lo, hi)
    let lows := marks.filter (· ≤ lo)
    -- `lows[b]` is good, and all before `a` are not.
    let mut (a, b) := (0, lows.size)
    for _ in [0:20] do
      if a < b then
        let m := (a + b) / 2
        match ← ruledOut (withCode n lows[m]! hi form) with
        | some _ => b := m
        | none => a := m + 1
    if h : b < lows.size then lo := lows[b]
    let highs := (marks.filter (hi < ·)).map (· - 1)
    let mut (good, bad) := (0, highs.size)
    for _ in [0:20] do
      if good < bad then
        let m := (good + bad) / 2
        match ← ruledOut (withCode n lo highs[m]! form) with
        | some _ => good := m + 1
        | none => bad := m
    if good > 0 then hi := highs[good - 1]!
    form := withCode n lo hi form
  return (← ruledOut form).map fun (lo, hi) => .length t form lo hi

/-! ### All together -/

/-- A position in terms of the parts that a string is made of. -/
partial def locate (v : TextView) (c : Cells) (s k : Nat) (fuel : Nat := 50) : Linear := Id.run do
  let g := v.graph
  if fuel == 0 then return { const := k }
  let terms := v.classes.terms[v.root s]!
  for t in #[s] ++ terms do
    if v.matters t then
      if let ⟨.text .append, [a, b]⟩ := g.nodes[t]! then
        let n := v.lengthOf a
        if k < n then return v.locate c a k (fuel - 1)
        return ((g.lengths.getD a none).getD {}).add (v.locate c b (k - n) (fuel - 1))
  if k < v.lengthOf s && c.known[c.at_ (v.root s) k]!.isSome then
    for t in terms do
      for r in g.uses.functions[t]! do
        if let ⟨.text .substr, [u, i, _]⟩ := g.nodes[r]! then
          if u == t && v.matters r then
            let i' := (v.value g.linears[i]!).toNat
            if i' ≤ k && k < i' + v.lengthOf r && !g.linears[i]!.terms.isEmpty then
              return g.linears[i]!.add (v.locate c r (k - i') (fuel - 1))
  return { const := k }

/-- The position `p` for the search of the index `i`. -/
def place (v : TextView) (c : Cells) (i p : Nat) : Linear :=
  match v.graph.nodes[i]! with
  | ⟨_, [s, _, j]⟩ =>
    let start := v.graph.linears[j]!
    let place := v.locate c s p
    if place.terms.isEmpty && !start.terms.isEmpty then start.add { const := p - v.value start }
    else place
  | _ => { const := p }

/-- The strings at which other strings are, although the cell says that they are later or not there. -/
def occurrences (v : TextView) (c : Cells) : List TextNeed := Id.run do
  let g := v.graph
  let mut needs := []
  for i in g.ground do
    unless v.matters i do continue
    let ⟨.text .indexOf, [s, u, j]⟩ := g.nodes[i]! | continue
    let (n, m) := (v.lengthOf s, v.lengthOf u)
    let (k, j) := (v.value (.term i), v.value g.linears[j]!)
    unless 0 ≤ j && j + m ≤ n do continue
    let stop := if 0 ≤ k then k.toNat else n + 1 - m
    let (hay, needle) := (c.row (v.root s), c.row (v.root u))
    let same (a b : Nat) : Bool := a == b || match c.known[a]!, c.known[b]! with
      | some (x, _), some (y, _) => x == y
      | _, _ => false
    for p in [j.toNat:stop] do
      if (List.range m).all fun q => same hay[p + q]! needle[q]! then
        needs := .occurrence i (v.place c i p) :: needs
        break
  return needs

/-- What to do about a node that has another value for these words. -/
def correct (v : TextView) (c : Cells) (i : Nat) (value : Val) : List TextNeed :=
  match v.graph.nodes[i]!, value with
  | ⟨.text .indexOf, _⟩, .int k => if 0 ≤ k then [.occurrence i (v.place c i k.toNat)] else []
  | ⟨.text .toInt, _⟩, _ => [v.expansion i]
  | ⟨.text .replaceAll, _⟩, _ => [.expand i 0]
  | _, _ => []

/-- A shorter length to try for a string. The search looks at short strings first, for all of them, since a
problem can have models only for some lengths of one string, and simplex would never try those. -/
def shorter (v : TextView) (strings : Array Nat) : Option (Nat × Dom) := Id.run do
  let mut best : Option (Nat × Int × Int) := none
  for t in strings do
    if let some ⟨0, [(l, 1)]⟩ := v.graph.lengths.getD t none then
      let n := v.value (.term l)
      let goal := max 8 (2 * (v.doms[l]!.itv.lo).getD 0)
      if goal < n && best.all fun (_, m, _) => m < n then best := some (l, n, goal)
  return best.map fun (l, _, goal) => (l, .num (.atMost goal))

/-- How many other strings to look at for the reason of a conflict. -/
def maxOthers : Nat := 6

/-- The most characters to ask for at one time: as many as there are codes, so that this does not happen
often for a long string. -/
def maxCharacters (v : TextView) : Nat := max 8 v.codes.size

/-- The part of a string that has the character at the position `k` and is not made of others, and the
position there. -/
partial def atomAt (v : TextView) (t k : Nat) (fuel : Nat := 50) : Nat × Nat :=
  let made (u : Nat) : Option (Nat × Nat) := match v.graph.nodes[u]! with
    | ⟨.text .append, [a, b]⟩ => if v.matters u then some (a, b) else none
    | _ => none
  match if fuel == 0 then none else made t <|> v.classes.terms[v.root t]!.findSome? made with
  | some (a, b) =>
    let n := v.lengthOf a
    if k < n then v.atomAt a k (fuel - 1) else v.atomAt b (k - n) (fuel - 1)
  | none => (t, k)

/-- Whether there is a node for the code of the character of a string at a position. -/
def hasCode (v : TextView) (t k : Nat) : Bool :=
  let find (n : Node) : Option Nat := v.graph.index[n]?
  ((do find ⟨.text .toCode, [← find ⟨.text .substr, [t, ← find ⟨.int k, []⟩, ← find ⟨.int 1, []⟩]⟩]⟩) :
    Option Nat).isSome

/-- A place where the character of a cell is given, and which one it is. -/
def given (v : TextView) (t k : Nat) : Option Nat :=
  match v.literalAt t with
  | some s => s[k]?
  | none => if k == 0 then (v.codes.find? (·.2 == t)).map fun (n, _) => (v.value (.term n)).toNat
    else none

/-- From one place where a character is given to another one with the same character. -/
def hub (v : TextView) (c t k u j : Nat) : Option Hop :=
  let code (t : Nat) : Option Nat := (v.codes.find? (·.2 == t)).map (·.1)
  let run (s : Text) : Nat × Nat :=
    let (lo, hi) := rangeAround s k (· != c)
    ((lo.getD 0).toNat, (hi.getD (s.length - 1 : Nat)).toNat)
  match v.literalAt t, v.literalAt u with
  | some s, some _ => let (lo, hi) := run s; some (.same lo hi u j)
  | some s, none => let (lo, hi) := run s; (code u).map (.encode lo hi ·)
  | none, some _ => (code t).map (.decode · u j)
  | none, none => match code t, code u with
    | some n, some m => some (.codes n m)
    | _, _ => none

/-- The sides of a false equation have the same characters. Say where they differ, or why they do not
there. -/
def apart (v : TextView) (e : Nat) : List TextNeed :=
  let g := v.graph
  match g.nodes[e]! with
  | ⟨.eq, [a, b]⟩ => match g.index[(⟨.text .difference, [a, b]⟩ : Node)]? with
    | none => [.differ e]
    | some d =>
      let k := (v.value g.linears[d]!).toNat
      match v.path a k fun u j => u == b && j == k with
      | some (edges, _, _) => chain (.difference e d) edges .difference
      | none =>
        -- The character is given for both sides.
        let isGiven (u j : Nat) : Bool := (v.given u j).isSome
        match v.path a k isGiven, v.path b k isGiven with
        | some (first, t, i), some (_, u, j) =>
          match v.hub ((v.given t i).getD 0) t i u j, v.path u j fun w l => w == b && l == k with
          | some hop, some (second, _, _) =>
            chain (.difference e d) (first ++ [.inl hop] ++ second) .difference
          | _, _ => []
        | _, _ =>
          -- It was chosen.
          [v.atomAt a k, v.atomAt b k].filterMap fun (t, i) =>
            if (v.literalAt t).isSome || v.hasCode t i then none else some (.character t i)
  | _ => []

/-- An axiom for a string that has a length which its regular expressions rule out, alone or with what else is known
of the string. -/
def wrongLength (v : TextView) : Option TextAxiom := ((go v.graph.ground.toList).run {}).1
where
  go : List Nat → AutomataM (Option TextAxiom)
    | [] => return none
    | i :: rest => do
      let ⟨.text (.member _), [t]⟩ := v.graph.nodes[i]! | go rest
      let some b := v.truth i | go rest
      unless v.matters i do return ← go rest
      let form := .fact i b
      let some (lo, hi) ← v.ruledOut t form
        | if let some a ← v.explainLength t { exact := false, lengths := false } then return some a
          go rest
      return some (.length t form lo hi)

/-- Words for all strings, or what is missing for that. With `merge`, all expressions for a string are
looked at together. -/
partial def solve (v : TextView) (merge : Bool := true) : TextResult := Id.run do
  if let some (t, d) := v.violated then return .needs [.split t d]
  let g := v.graph
  let strings := v.strings
  if let some (t, d) := v.shorter strings then return .needs [.split t d]
  let cells ← match v.cells strings with
    | .ok c => pure c
    | .error [] => return .unknown "strings that are too long"
    | .error needs =>
      -- An operator can be taken apart many times. That is not needed if there is a simple conflict.
      if needs.any (· matches .expand ..) then
        if let some a := v.wrongLength then return .needs [.say a]
      return .needs needs
  -- Where strings that have to be different are the same.
  let mut different : List (Nat × Array (Nat × Nat)) := []
  for e in g.ground do
    let ⟨.eq, [a, b]⟩ := g.nodes[e]! | continue
    unless g.isText a && v.truth e == some false && v.matters e do continue
    if v.lengthOf a != v.lengthOf b then continue
    different := (e, (cells.row (v.root a)).zip (cells.row (v.root b))) :: different
  let same (known : Nat → Option Nat) (pairs : Array (Nat × Nat)) : Bool := pairs.all fun (i, j) =>
    i == j || (known i).isSome && known i == known j
  let known (i : Nat) : Option Nat := (cells.known[i]!).map (·.1)
  let isCode (i : Nat) : Bool := match cells.known[i]! with
    | some (_, .code _) => true
    | _ => false
  -- With other codes, they could be different. That is for later, when it is clear which ones are possible.
  let mut later := false
  for (e, pairs) in different.reverse do
    if same known pairs then
      if pairs.any fun (i, j) => i != j && (isCode i || isCode j) then later := true
      else return .needs (v.apart e)
  unless later do
    let there := v.occurrences cells
    unless there.isEmpty do return .needs there
  -- What is left for each cell.
  let rows := v.rowsOf cells merge
  let users : Std.HashMap Nat (List Nat) := rows.zipIdx.foldl (init := {}) fun m (row, j) =>
    row.cells.foldl (init := m) fun m i =>
      let js := m.getD i []
      if js.head? == some j then m else m.insert i (j :: js)
  let mut allowed := (Array.range cells.parent.size).map fun i => match cells.known[i]! with
    | some (_, .code _) | none => Chars.full
    | some (c, _) => [(c, c)]
  for (i, n) in cells.codes do
    let (lo, hi) := v.codesOf n
    allowed := allowed.modify i (Chars.inter [(lo, hi)])
  let explain (js : List Nat) (exact : Bool) (automata : Automata) : TextResult := Id.run do
    let mut automata := automata
    let mut asked : Std.HashSet (Nat × Bool) := {}
    for (lengths, j) in js.map (false, ·) ++ js.map (true, ·) do
      let row := rows[j]!
      -- What is known of one string is often enough. It can be one that this one is a part of.
      let inside : Std.HashSet Nat := .ofArray row.cells
      let others := strings.filter fun t => t != row.term && !(v.literalAt t).isSome &&
        !row.more.contains t && (cells.row (v.root t)).any inside.contains
      let others := (others.map fun t => (v.lengthOf t, t)).toList.mergeSort fun a b => a.1 ≥ b.1
      for t in row.term :: row.more ++ (others.map (·.2)).take maxOthers do
        unless asked.contains (t, lengths) do
          asked := asked.insert (t, lengths)
          let (a, next) := (v.explainLength t { exact, lengths }).run automata
          automata := next
          if let some a := a then return .needs [.say a]
    -- Otherwise, look at the characters.
    let mut needs := []
    for j in js do
      let row := rows[j]!
      let all := cells.row (v.root row.term)
      for k in [0:all.size] do
        if needs.length < v.maxCharacters && row.cells.contains all[k]! then
          let (t, i) := v.atomAt row.term k
          unless (v.literalAt t).isSome || v.hasCode t i do needs := .character t i :: needs
    if needs.isEmpty then return .unknown "regular expressions for several strings"
    return .needs needs
  -- For long strings, try the shortest ones that the expressions have before all others.
  let long := cells.codes.isEmpty && rows.any (·.cells.size ≥ longWord)
  let (proposed, wanted) := if long then ((propose rows allowed).run {}).1 else (none, none)
  if let some (j, n) := wanted then
    if let some need := v.ofLength cells rows[j]! n then return .needs [need]
  let complete (chosen : Array Chars) (used : Std.HashSet Nat) : Array Chars := Id.run do
    let mut (words, used) := (chosen, used)
    for i in [0:words.size] do
      if cells.find i == i && words[i]!.single?.isNone then
        let c := words[i]!.pick used i
        words := words.set! i [(c, c)]
        used := used.insert c
    return words
  let characterIn (words : Array Chars) (i : Nat) : Nat := (words[i]!.head?.map (·.1)).getD 0
  let equalIn (words : Array Chars) : Option (Nat × Array (Nat × Nat)) :=
    different.reverse.find? fun (_, pairs) => same (fun i => some (characterIn words i)) pairs
  let mut words := #[]
  if let some all := proposed then words := complete all {}
  else
      -- If there is no string for a row, that is easier to see for a short one.
    let every := (List.range rows.size).mergeSort fun j k => rows[j]!.cells.size ≤ rows[k]!.cells.size
    let mut failed := false
    let (narrowed, automata) := (narrowAll rows users every allowed).run {}
    match narrowed with
    | .ok all => allowed := all
    | .error j =>
      let answer := explain [j] false automata
      -- If all characters have codes, there is one string for which this cannot be.
      if !(answer matches .unknown _) then return answer
      failed := true
    if automata.states.size > maxStates then
      return if merge then v.solve false else .unknown "regular expressions with many states"
    -- The codes are numbers that the simplex has chosen.
    let otherCode (allowed : Array Chars) : Option TextNeed := cells.codes.findSome? fun (i, n) =>
      let value := (v.value (.term n)).toNat
      if allowed[i]!.has value then none
      else match allowed[i]!.find? (value < ·.1), allowed[i]!.reverse.find? (·.2 < value) with
        | some (lo, _), _ => some (.split n (.num (.atLeast lo)))
        | none, some (_, hi) => some (.split n (.num (.atMost hi)))
        | none, none => none
    if let some need := otherCode allowed then return .needs [need]
    -- With other codes, strings can be different that are the same with these.
    for (e, pairs) in different.reverse do
      if same known pairs then
        let (other, _) := (separate rows users allowed (fun i => (known i).getD 0) pairs).run automata
        if let some need := other.bind otherCode then return .needs [need]
        return .needs (v.apart e)
    let coded := (cells.codes.map (·.1)).eraseDups
    for i in coded do
      if let some c := known i then allowed := allowed.set! i [(c, c)]
    let (narrowed, automata) :=
      (narrowAll rows users (if failed then every
        else (coded.flatMap (users.getD · [])).eraseDups) allowed).run automata
    match narrowed with
    | .ok all => allowed := all
    | .error j => return explain [j] true automata
    -- Rows that have their cells alone come first.
    let used : Std.HashSet Nat := cells.known.foldl (init := {}) fun s x => match x with
      | some (c, _) => s.insert c
      | none => s
    let alone (j : Nat) : Bool :=
      let row := rows[j]!
      (Std.HashSet.ofArray row.cells).size == row.cells.size && row.cells.all fun i =>
        (users.getD i []).length ≤ 1 || allowed[i]!.single?.isSome
    let (single, shared) := (List.range rows.size).partition alone
    let fill (start : Array Chars) : AutomataM (Option (Array Chars)) := do
      let mut (allowed, used) := (start, used)
      for j in single do (allowed, used) ← walk rows[j]! allowed used
      let order := (shared.flatMap fun j => rows[j]!.cells.toList).eraseDups
      let (found, _) ← choose rows users order allowed used maxTried
      return found.map (complete · used)
    let (found, next) := (fill allowed).run automata
    let some all := found
      | return explain shared true next
    -- If strings are the same that must not be, there can be other characters for them.
    let repair : AutomataM (Array Chars) := do
      let mut (allowed, words) := (allowed, all)
      for _ in different do
        let some (_, pairs) := equalIn words | break
        let some other ← separate rows users allowed (characterIn words) pairs | break
        let some better ← fill other | break
        (allowed, words) := (other, better)
      return words
    words := (repair.run next).1
  let character := characterIn words
  if let some (e, _) := equalIn words then return .needs (v.apart e)
  let texts : Std.HashMap Nat Text := cells.rows.fold (init := {}) fun m r _ =>
    m.insert r ((cells.row r).toList.map character)
  -- Whether the operators have the values that the cell says.
  let mut needs := []
  let mut wrong := none
  for i in g.ground do
    unless v.matters i do continue
    let ⟨.text f, args⟩ := g.nodes[i]! | continue
    let valueAt (t : Nat) : Option Val :=
      if g.isText t then (texts[v.root t]?).map .text
      else if g.sorts[t]! == some .int then some (.int (v.value g.linears[t]!))
      else (v.truth t).map .bool
    let some vs := args.mapM valueAt | continue
    let some value := f.value vs | continue
    if let some expected := valueAt i then
      if expected != value then
        let new := v.correct cells i value
        if new.isEmpty then wrong := wrong <|> some f
        needs := new ++ needs
  unless needs.isEmpty do return .needs needs
  if let some f := wrong then return .unknown s!"the value of {reprStr f}"
  return .words texts

end TextView

end Eremos.Cover
