import Eremos.Circuit.Rows

/-!
# In which order to build a circuit

A `Planner` finds the steps for the terms that it is asked for, and adds terms that these need. None
of this is trusted, because the steps are checked. A wrong plan only loses a constraint, and then the
model that the search finds is wrong.
-/

namespace Eremos.Circuit

/-! ## Constants that others replace -/

/-- The nodes whose value is known and that no other known value implies. -/
def roots (t : Context) : Array Nat :=
  (Array.range t.problem.nodes.size).filter fun i =>
    match t.known.values[i]!, t.problem.nodes[i]!.op with
    | some true, .and | some false, .or | some _, .not | none, _ => false
    | _, _ => true

/-- For each constant, a node with the same value, and the equation that says so. -/
private def candidates (t : Context) (roots : Array Nat) : Array (Option (Nat × Nat)) := Id.run do
  let nodes := t.problem.nodes
  let isOpen (i : Nat) : Bool :=
    nodes[i]!.op matches .const .. | .apply .. && !t.isElement i && !t.isNumber i
  let mut replaced := Array.replicate nodes.size none
  for a in roots do
    if t.isTrue a then
      if let ⟨.eq, [i, j]⟩ := nodes[a]! then
        if isOpen i && replaced[i]!.isNone then replaced := replaced.set! i (some (j, a))
        else if isOpen j && replaced[j]!.isNone then replaced := replaced.set! j (some (i, a))
  return replaced

/-- The same, but without cycles. A cycle goes through a node that was to be replaced, and the last
one on it stays as it is. -/
partial def replacements (t : Context) (roots : Array Nat) : Array (Option (Nat × Nat)) := Id.run do
  let mut replaced := candidates t roots
  -- `0` for new nodes, `1` for those that wait for others, `2` for those that are done, and `3` for
  -- those that only have a value. If one of these is a root, what it says is still to be looked at.
  let mut state : ByteArray := ⟨Array.replicate t.problem.nodes.size 0⟩
  let mut stack : Array Nat := #[]
  for root in roots do
    stack := stack.push root
    while !stack.isEmpty do
      let i := stack.back!
      let isRoot := i == root && stack.size == 1
      match state.get! i, isRoot with
      | 0, _ | 3, true =>
        if t.known.values[i]!.isSome && !isRoot then
          state := state.set! i 3
          stack := stack.pop
        else
          state := state.set! i 1
          let needed := match replaced[i]! with
            | some (j, _) => [j]
            | none => t.problem.nodes[i]!.args
          if needed.any fun a => state.get! a == 1 then
            -- What waits for others above that node on the stack starts again.
            while (state.get! stack.back! != 1 || replaced[stack.back!]!.isNone) && stack.size > 1 do
              if state.get! stack.back! == 1 then state := state.set! stack.back! 0
              stack := stack.pop
            let c := stack.back!
            replaced := replaced.set! c none
            state := state.set! c 0
          else for a in needed do if state.get! a == 0 then stack := stack.push a
      | 1, _ =>
        state := state.set! i 2
        stack := stack.pop
      | _, _ => stack := stack.pop
  return replaced

/-! ## Comparisons of choices -/

/-- How many different sums an integer chooses between in the end, if it is a choice. -/
structure Leaves where
  all : Nat
  /-- Those that are not literals. -/
  sums : Nat
deriving Inhabited

/-- If a term has more leaves than this, comparisons are about the term. -/
def maxLeaves : Nat := 1000

/-- The same for leaves that are not literals. -/
def maxSums : Nat := 300

/-- If two terms are compared, how many pairs of leaves can be compared instead that are not both literals,
and how many without a literal. -/
def maxPairs : Nat × Nat := (1000, 32)

/-- The union of two sets as sorted lists. -/
private def union (xs ys : Array Nat) : Array Nat := Id.run do
  let mut zs := Array.mkEmpty (xs.size + ys.size)
  let mut j := 0
  for x in xs do
    while j < ys.size && ys[j]! < x do
      zs := zs.push ys[j]!
      j := j + 1
    if j < ys.size && ys[j]! == x then j := j + 1
    zs := zs.push x
  return zs ++ ys.extract j

/-- For each integer that is a choice, its leaves, or none if they are too many. -/
def leavesOf (t : Context) : Array (Option Leaves) := Id.run do
  -- Even numbers are for literals.
  let mut names : Std.HashMap Linear Nat := {}
  let mut sums : Array Linear := #[]
  let mut sets : Array (Option (Array Nat)) := Array.mkEmpty t.problem.nodes.size
  for h : i in [0:t.problem.nodes.size] do
    let mut set := none
    if let ⟨.ite, [_, x, y]⟩ := t.problem.nodes[i] then
      if t.sort i == some .int then
        let mut parts : Option (Array (Array Nat)) := some #[]
        for a in [x, y] do
          let sum := t.number a
          let single (sum : Linear) (names : Std.HashMap Linear Nat) (sums : Array Linear) :
              Nat × Std.HashMap Linear Nat × Array Linear :=
            match names[sum]? with
            | some k => (k, names, sums)
            | none =>
              let k := 2 * sums.size + (if sum.terms.isEmpty then 0 else 1)
              (k, names.insert sum k, sums.push sum)
          let inner : Option (Int × Option (Array Nat)) := match sum.terms with
            | [(u, c)] => if t.node u matches some ⟨.ite, _⟩ then some (c, sets.getD u none) else none
            | _ => none
          match inner with
          | none =>
            let (k, names', sums') := single sum names sums
            names := names'
            sums := sums'
            parts := parts.map (·.push #[k])
          | some (_, none) => parts := none
          | some (c, some below) =>
            if c == 1 && sum.const == 0 then parts := parts.map (·.push below)
            else
              let mut moved := #[]
              for l in below do
                let (k, names', sums') := single ((sums[l / 2]!.scale c).add { const := sum.const }) names sums
                names := names'
                sums := sums'
                moved := moved.push k
              parts := parts.map (·.push (moved.qsort (· < ·)))
        if let some #[xs, ys] := parts then
          let zs := union xs ys
          if zs.size ≤ maxLeaves && zs.countP (· % 2 == 1) ≤ maxSums then set := some zs
    sets := sets.push set
  return sets.map (·.map fun ks => { all := ks.size, sums := ks.countP (· % 2 == 1) })

/-- For each integer that has wires, how many bits it needs, or more. These are the choices between literals,
and multiples of these. -/
def widthsOf (t : Context) : Array (Option Nat) :=
  t.problem.nodes.size.fold (init := Array.mkEmpty t.problem.nodes.size) fun i _ widths =>
    let width (a : Nat) : Option Nat := widths.getD a none
    let isLiteral (a : Nat) : Bool := (t.number a).terms.isEmpty
    widths.push <| (match t.problem.nodes[i] with
      | ⟨.int k, []⟩ => some (widthOf k)
      | ⟨.ite, [_, a, b]⟩ => return max (← width a) (← width b)
      | ⟨.add, [a, b]⟩ => if isLiteral a || isLiteral b then return max (← width a) (← width b) + 1 else none
      | ⟨.mul, [a, b]⟩ => if isLiteral a || isLiteral b then return (← width a) + (← width b) else none
      | _ => none).filter (· ≤ maxWidth)

/-- Another way to say what a comparison of integers says. -/
inductive Pushed where
  | constant
  /-- Compare these terms, or a term with a number. -/
  | terms (x y : Nat)
  | upper (x : Nat) (k : Int)
  | lower (x : Nat) (k : Int)
  /-- Compare the terms of the first pair if `c` is true, and otherwise those of the second one. -/
  | choice (c : Nat) (u v : Nat × Nat)

/-! ## Steps -/

structure Planner where
  context : Context
  /-- The index of each node, if there are arrays or functions. -/
  index : Std.HashMap Node Nat := {}
  /-- For each node of the problem, another one that replaces it, and the equation that says so. -/
  replaced : Array (Option (Nat × Nat))
  /-- For each node, `1` if it waits for others, and `2` if it is done. -/
  state : ByteArray
  /-- What is known about the words of the problem. -/
  words : Words := {}
  /-- The first node for each polynomial with a width, and how it is that one. -/
  sameAs : Std.HashMap (Nat × Polynomial) (Nat × Multiplied) := {}
  /-- Numbers that have been looked at because sums are about them. -/
  seen : Std.HashSet Nat := {}
  steps : Array Step := #[]
  /-- Terms to look at that no other step needs. -/
  waiting : Array Nat := #[]
  /-- Nodes that apply a function or read an array of which nothing else is known. -/
  calls : Array Nat := #[]
  /-- Equations between arrays. -/
  equations : Array Nat := #[]
  /-- Terms that are an index of an array. -/
  indices : Array Nat := #[]
  /-- Arrays whose parts have been looked at. -/
  arrays : Std.HashSet Nat := {}
  /-- Terms of declared sorts. -/
  elements : Array Nat := #[]
  /-- Equations between terms of declared sorts. -/
  links : Array Nat := #[]
  /-- Nodes that say that terms are distinct. -/
  distincts : Array Nat := #[]
  /-- Nodes that say something about sums of numbers: comparisons, equations, choices and the like. -/
  sums : Array Nat := #[]
  /-- The leaves of choices between integers, for the nodes of the problem. -/
  leaves : Array (Option Leaves) := #[]
  /-- The integers that have wires, as `widthsOf` says. -/
  widths : Array (Option Nat) := #[]
  /-- Products of two integers that are not sums. Any other product is a sum of these. -/
  products : Array Nat := #[]
  /-- The node for each product of terms, and for each of these nodes the terms. -/
  monomials : Std.HashMap Monomial Nat := {}
  factors : Std.HashMap Nat Monomial := {}
  /-- For terms on the paths that explained why others are equal, up to three neighbors there. With
  three, different paths meet at the term. -/
  neighbors : Std.HashMap Nat (List Nat) := {}
  /-- How often a call was one of two that are not equal but should be. -/
  hits : Std.HashMap Nat Nat := {}
deriving Inhabited

namespace Planner

/-- `isOpen` says that there are arrays or functions. -/
def start (t : Context) (roots : Array Nat) (isOpen : Bool) : Planner where
  context := t
  index := if isOpen then t.problem.nodes.size.fold (init := {}) fun i h index =>
    index.insertIfNew t.problem.nodes[i] i else {}
  replaced := replacements t roots
  leaves := if isOpen then leavesOf t else #[]
  widths := if isOpen then widthsOf t else #[]
  state := ⟨Array.replicate t.problem.nodes.size 0⟩
  words := if t.sorts.any (· matches some (.word _)) then
      { ranges := rangesOf t.problem t.sorts, polynomials := polynomialsOf t.problem t.sorts
        uses := usesOf t.problem }
    else {}

/-- The index of a node, which is added if it is new. -/
def add (s : Planner) (n : Node) (sort : Srt) : Nat × Planner :=
  match s.index[n]? with
  | some i => (i, s)
  | none =>
    let { context, index, replaced, state, words, sameAs, seen, steps, waiting, calls, equations, indices, arrays,
          elements, links, distincts, sums := all, leaves, widths, products, monomials, factors, neighbors
          hits } := s
    let { problem, sorts, known, linears, sums, tables, root, index := places } := context
    let { nodes, asserts, patterns } := problem
    let { values, isRefuted } := known
    let i := nodes.size
    (i, {
      context := { problem := { nodes := nodes.push n, asserts, patterns }, sorts := sorts.push sort
                   known := { values := values.push none, isRefuted }, linears, sums, tables, root
                   index := places }
      index := index.insert n i, replaced := replaced.push none, state := state.push 0
      words, sameAs, seen, steps, waiting, calls, equations, indices, arrays, elements, links, distincts, sums := all
      leaves, widths, products, monomials, factors, neighbors, hits })

/-- A node that says that two terms are equal. -/
def equation (s : Planner) (x y : Nat) : Nat × Planner :=
  match s.index[(⟨.eq, [x, y]⟩ : Node)]?, s.index[(⟨.eq, [y, x]⟩ : Node)]? with
  | some e, some f => (min e f, s)
  | some e, none | none, some e => (e, s)
  | none, none => s.add ⟨.eq, [x, y]⟩ .bool

/-- A node that reads an array. -/
def read (s : Planner) (a i : Nat) : Nat × Planner :=
  match s.context.sort a with
  | some (.array _ e) => s.add ⟨.read, [a, i]⟩ e
  | _ => (0, s)

/-- If a node applies a function, its arguments are needed for the table of the function. -/
def visitCall (s : Planner) (i : Nat) : Planner :=
  match s.context.problem.nodes[i]! with
  | ⟨.apply .., args⟩ => { s with waiting := s.waiting ++ args.toArray, calls := s.calls.push i }
  | _ => s

/-- Look at a term of a declared sort. -/
def visitElement (s : Planner) (i : Nat) : Planner :=
  if s.state.get! i != 0 then s
  else
    let s := { s with state := s.state.set! i 2, elements := s.elements.push i }
    match s.context.problem.nodes[i]! with
    | ⟨.ite, args⟩ => { s with waiting := s.waiting ++ args.toArray }
    | _ => s.visitCall i

/-- The sum as a term. -/
def addLinear (s : Planner) (x : Linear) : Nat × Planner := Id.run do
  let (c, s') := s.add ⟨.int x.const, []⟩ .int
  let mut s := s'
  let mut sum := if x.const == 0 && !x.terms.isEmpty then none else some c
  for (t, c) in x.terms do
    let mut m := t
    if c != 1 then
      let (k, s') := s.add ⟨.int c, []⟩ .int
      let (n, s') := s'.add ⟨.mul, [k, t]⟩ .int
      s := s'
      m := n
    match sum with
    | none => sum := some m
    | some n =>
      let (n, s') := s.add ⟨.add, [n, m]⟩ .int
      s := s'
      sum := some n
  return (sum.getD c, s)

/-- The node for a product of terms. -/
def addMonomial (s : Planner) (m : Monomial) : Nat × Planner :=
  match m with
  | [] => s.add ⟨.int 1, []⟩ .int
  | t :: ts => ts.foldl (init := ((t, s), [t])) (fun ((i, s), m) t =>
      let m := m ++ [t]
      match s.monomials[m]? with
      | some i => ((i, s), m)
      | none =>
        let (i, s) := s.add ⟨.mul, [i, t]⟩ .int
        let { monomials, factors, .. } := s
        let s := { s with monomials := {}, factors := {} }
        -- It may be a term of the problem that was looked at before.
        ((i, { s with monomials := monomials.insert m i, factors := factors.insert i m
                      products := s.products.push i, waiting := s.waiting.push i }), m)) |>.1

/-- Look at a product of integers. If it is not the only one of its factors, or if these are sums, then an
equation says which sum of products it is. -/
def visitProduct (s : Planner) (i : Nat) : Planner :=
  if s.factors.contains i then s
  else match s.context.tables.get.polynomials[i]? with
    | none => s
    | some x =>
      if x == .term i then { s with products := s.products.push i }
      else
        let isAlone : Option Monomial := match x, s.context.problem.nodes[i]!.args with
          | [([t, u], 1)], [a, b] =>
            if (a == t && b == u || a == u && b == t) && !s.monomials.contains [t, u] then some [t, u] else none
          | _, _ => none
        match isAlone with
        | some m => { s with
            monomials := s.monomials.insert m i, factors := s.factors.insert i m, products := s.products.push i }
        | none => Id.run do
          let mut s := s
          let mut sum : Linear := {}
          for (m, c) in x do
            if m.isEmpty then sum := sum.add { const := c }
            else
              let (n, s') := s.addMonomial m
              s := s'
              sum := sum.add ((Linear.term n).scale c)
          if sum == .term i then return s
          let (n, s') := s.addLinear sum
          let (e, done) := s'.add ⟨.eq, [i, n]⟩ .bool
          return { done with waiting := done.waiting.push e }

/-- Look at a number. A remainder needs a term that says what it is. -/
def visitNumber (s : Planner) (i : Nat) : Planner :=
  if s.seen.contains i then s
  else
    let s := { s with seen := s.seen.insert i }
    let n := s.context.problem.nodes[i]!
    match n with
    | ⟨.mod k, [a]⟩ =>
      let (q, s) := s.add ⟨.div k, [a]⟩ .int
      let (c, s) := s.add ⟨.int (-k), []⟩ .int
      let (t, s) := s.add ⟨.mul, [c, q]⟩ .int
      let (t, s) := s.add ⟨.add, [a, t]⟩ .int
      let (e, s) := s.add ⟨.eq, [i, t]⟩ .bool
      { s with waiting := ((s.waiting.push a).push q).push e, sums := s.sums.push i }
    | ⟨.apply .., _⟩ => s.visitCall i
    | ⟨.ite, _⟩ | ⟨.div _, _⟩ | ⟨.floor, _⟩ | ⟨.add, _⟩ | ⟨.realAdd, _⟩ =>
      { s with waiting := s.waiting ++ n.args.toArray, sums := s.sums.push i }
    | ⟨.mul, _⟩ =>
      let isMultiple := n.args.any fun a => s.context.problem.nodes[a]!.op matches .int _
      let s := { s with waiting := s.waiting ++ n.args.toArray }
      if isMultiple then s else s.visitProduct i
    | _ => { s with waiting := s.waiting ++ n.args.toArray }

/-- Look at the terms in an array later, so that its value can be computed. -/
partial def visitArray (s : Planner) (a : Nat) : Planner :=
  if s.arrays.contains a then s
  else
    let s := { s with arrays := s.arrays.insert a }.visitCall a
    match s.replaced[a]!, s.context.problem.nodes[a]! with
    | some (b, _), _ => s.visitArray b
    | none, ⟨.write, [b, i, e]⟩ =>
      { s with waiting := (s.waiting.push i).push e, indices := s.indices.push i }.visitArray b
    | none, ⟨.ite, [c, x, y]⟩ => ({ s with waiting := s.waiting.push c }.visitArray x).visitArray y
    | none, _ => s

/-- Whether a number has wires. -/
def isBounded (s : Planner) (i : Nat) : Bool :=
  if h : i < s.widths.size then s.widths[i].isSome
  else match s.context.problem.nodes[i]! with
    | ⟨.int k, _⟩ => widthOf k ≤ maxWidth
    | _ => false

/-- A comparison of a choice with few leaves is a choice between comparisons, so it says nothing about
numbers if the leaves are literals. -/
def pushed (s : Planner) (i : Nat) : Option Pushed := do
  let t := s.context
  let (isEquation, d) ← t.comparison i
  let [x, y] := t.problem.nodes[i]!.args | none
  let isLiteral (x : Nat) : Bool := t.problem.nodes[x]!.op matches .int _
  let leaves (x : Nat) : Option Leaves := s.leaves.getD x none
  match d.terms with
  | [] => return .constant
  | [(u, c)] =>
    if c.natAbs == 1 && (leaves u).isSome && !(x == u && isLiteral y || y == u && isLiteral x) then
      return if c == 1 || isEquation then .upper u (-c * d.const) else .lower u d.const
  | [(u, c), (v, e)] =>
    if d.const == 0 && c + e == 0 && c.natAbs == 1 && ((leaves u).isSome || (leaves v).isSome) &&
        !(x == u && y == v || x == v && y == u) then
      return if c == 1 then .terms u v else .terms v u
  | _ => pure ()
  -- Circuits compare numbers that have wires.
  guard !(s.isBounded x && s.isBounded y)
  let (m, n) := (leaves x, leaves y)
  guard (m.isSome || n.isSome)
  -- If one of two leaves is not a literal, comparing them says something about numbers.
  unless isLiteral x || isLiteral y do
    let count (l : Option Leaves) : Nat × Nat := l.elim (1, 1) fun l => (l.sums, l.all)
    let ((a, b), (c, d)) := (count m, count n)
    guard (a * c ≤ maxPairs.2 && a * d + c * b ≤ maxPairs.1)
  let z := if m.isSome then x else y
  let [c, a, b] := t.problem.nodes[z]!.args | none
  return if m.isSome then .choice c (a, y) (b, y) else .choice c (x, a) (x, b)

/-- A node that compares two terms in the same way as `i` does. -/
private def compareAs (s : Planner) (i x y : Nat) : Nat × Planner :=
  match s.context.problem.nodes[i]!.op with
  | .eq => s.equation x y
  | op => s.add ⟨op, [x, y]⟩ .bool

/-- How to build the node `i` as another way to say it. -/
private def push (s : Planner) (i : Nat) : Pushed → Step × List Nat × Planner
  | .constant => (.constant i, [], s)
  | .terms x y =>
    let (j, s) := s.compareAs i x y
    (.same i j .rearranged, [j], s)
  | .upper x k =>
    let (k, s) := s.add ⟨.int k, []⟩ .int
    let (j, s) := s.compareAs i x k
    (.same i j .rearranged, [j], s)
  | .lower x k =>
    let (k, s) := s.add ⟨.int k, []⟩ .int
    let (j, s) := s.compareAs i k x
    (.same i j .rearranged, [j], s)
  | .choice c (x, y) (u, v) =>
    -- The order of the arguments has to be the same.
    let op := s.context.problem.nodes[i]!.op
    let (j, s) := s.add ⟨op, [x, y]⟩ .bool
    let (k, s) := s.add ⟨op, [u, v]⟩ .bool
    (.choice i c j k, [c, j, k], s)

/-- The sum of rows, one after the other. -/
def addRows (s : Planner) (w : Nat) (rows : Array Row) : Option Nat × Planner :=
  rows.foldl (init := (none, s)) fun (sum, s) r =>
    let (x, s) := match r.term with
      | none => s.add ⟨.word w r.shift, []⟩ (.word w)
      | some i =>
        if r.shift == 0 then (i, s)
        else
          let (k, s) := s.add ⟨.word w r.shift, []⟩ (.word w)
          s.add ⟨.wordBinary .shl w, [i, k]⟩ (.word w)
    match sum with
    | none => (some x, s)
    | some y =>
      let (x, s) := s.add ⟨.wordBinary .add w, [y, x]⟩ (.word w)
      (some x, s)

/-- What rows are more than others, as a term. -/
def subtractRows (s : Planner) (w : Nat) (plus minus : Array Row) : Nat × Planner :=
  match s.addRows w plus with
  | (none, s) => match s.addRows w minus with
    | (none, s) => s.add ⟨.word w 0, []⟩ (.word w)
    | (some y, s) => s.add ⟨.wordUnary .neg w, [y]⟩ (.word w)
  | (some x, s) => match s.addRows w minus with
    | (none, s) => (x, s)
    | (some y, s) =>
      let (x, s) := match Node.word? (s.context.node x) with
        | some k => s.add ⟨.word w (2 ^ w - 1 - k), []⟩ (.word w)
        | none => s.add ⟨.wordUnary .not w, [x]⟩ (.word w)
      let (z, s) := s.add ⟨.wordBinary .add w, [x, y]⟩ (.word w)
      s.add ⟨.wordUnary .not w, [z]⟩ (.word w)

/-- A term that is done, or that `i` needs anyway, and that is the same polynomial as `i`. -/
def sameWord (s : Planner) (i : Nat) : Option (Step × List Nat) × Planner := Id.run do
  let some (.word w) := s.context.sort i | return (none, s)
  let forms := (s.words.polynomials.getD i {}).list
  let n := s.words.polynomials.size
  for x in forms do
    let found : Option (Nat × Multiplied) := match x.value, s.sameAs[(w, x.value)]? with
      | [([j], 1)], _ => if j < n then some (j, { x with terms := [j] }) else none
      | _, some (j, y) => if s.state.get! j == 2 then some (j, y) else none
      | _, none => none
    let some (j, y) := found | continue
    -- Now the powers of two need nodes.
    let (terms, t) := (x.terms ++ y.terms).foldl (init := ([], s)) fun (terms, s) k =>
      if k < n then (k :: terms, s)
      else
        let (o, s) := s.add ⟨.word w 1, []⟩ (.word w)
        let (k, s) := s.add ⟨.wordBinary .shl w, [o, k - n]⟩ (.word w)
        (k :: terms, s)
    let why := Why.multiplied terms (max x.depth y.depth)
    if why.holds t.context i j then return (some (.same i j why, [j]), t)
  return (none, forms.foldl (init := s) fun s x =>
    { s with sameAs := s.sameAs.insertIfNew (w, x.value) (i, x) })

/-- A term or an equation that says the same as the node `i` and needs fewer gates, with the reason. -/
def simpler (s : Planner) (i : Nat) : Option (Step × List Nat × Planner) :=
  if i ≥ s.words.uses.size then none
  else
    let t := s.context
    let isAlone (a : Nat) : Bool := s.words.uses.getD a 2 ≤ 1
    let levels (f : Flat) (plus minus : Array Row) : Nat := max f.depth (plus.size + minus.size + 4) + 1
    match t.problem.nodes[i]!, t.sort i with
    | ⟨.wordBinary .add _, _⟩, some (.word w) | ⟨.wordBinary .mul _, _⟩, some (.word w)
    | ⟨.wordUnary .neg _, _⟩, some (.word w) =>
      let f := ({} : Flat).addNode t s.words s.replaced w true true 0 i 1
      let (plus, minus) := rowsOf s.words w f.sum
      let ((a, x), (b, y)) := (costOf w plus, costOf w minus)
      let last := if minus.isEmpty then 0 else if plus.isEmpty then 4 * w else (Range.add w (0, w) b).2
      if x + y + last < f.saved && a.1 ≤ w then
        let (j, s) := s.subtractRows w plus minus
        let why := Why.summed f.terms (levels f plus minus)
        if why.holds s.context i j then some (.same i j why, [j], s) else none
      else none
    | ⟨.eq, [x, y]⟩, _ => match t.sort x with
      | some (.word w) =>
        -- Then the two get the same wires.
        let forms (a : Nat) : List Polynomial := (s.words.polynomials.getD a {}).list.map (·.value)
        if (forms x).any (forms y).contains then none else
        let f := ({} : Flat).addNode t s.words s.replaced w false (isAlone x) 0 x 1
        let f := f.addNode t s.words s.replaced w false (isAlone y) 0 y (-1)
        let (plus, minus) := rowsOf s.words w f.sum
        if (costOf w plus).2 + (costOf w minus).2 < f.saved then
          let (u, s) := s.subtractRows w plus #[]
          let (v, s) := s.subtractRows w minus #[]
          let (j, s) := s.add ⟨.eq, [u, v]⟩ .bool
          let why := Why.balanced f.terms (levels f plus minus)
          if why.holds s.context i j then some (.same i j why, [j], s) else none
        else none
      | _ => none
    | _, _ => none

/-- How to build a node, and which others that needs. -/
def rule (s : Planner) (i : Nat) : Step × List Nat × Planner :=
  match s.replaced[i]!, s.context.problem.nodes[i]! with
  | some (j, e), _ => (.same i j (.equation e), [j], s.visitCall i)
  | none, ⟨.read, [a, k]⟩ =>
    match s.replaced[a]!, s.context.problem.nodes[a]! with
    | some (b, e), _ =>
      let (r, s) := s.read b k
      (.same i r (.through e), [r], s)
    | none, ⟨.write, [b, l, e]⟩ =>
      if s.context.areEqual k l then (.same i e .written, [e], s)
      else
        let (r, s) := s.read b k
        if s.context.areDifferent k l then (.same i r .kept, [r], s)
        else
          let (c, s) := s.equation k l
          (.choice i c e r, [c, e, r], s)
    | none, ⟨.ite, [c, u, v]⟩ =>
      let (x, s) := s.read u k
      let (y, s) := s.read v k
      (.choice i c x y, [c, x, y], s)
    | none, _ =>
      let s := s.visitArray a
      (.node i, [], { s with
        waiting := s.waiting.push k, calls := s.calls.push i, indices := s.indices.push k })
  | none, ⟨.apply .., _⟩ => (.node i, [], s.visitCall i)
  | none, ⟨.difference, _⟩ => (.node i, [], { s with indices := s.indices.push i })
  | none, ⟨.eq, [x, y]⟩ =>
    if s.context.sort x matches some (.array ..) then
      (.node i, [], { (s.visitArray x).visitArray y with equations := s.equations.push i })
    else if s.context.isElement x then
      let (e, s) := s.equation x y
      if e != i then (.same i e .mirrored, [e], s) else
      (.node i, [], { s with links := s.links.push i, waiting := (s.waiting.push x).push y })
    else if let some way := s.pushed i then s.push i way
    else if s.isBounded x && s.isBounded y then (.node i, [x, y], s)
    else if s.context.isNumber x then
      let (e, s) := s.equation x y
      if e != i then (.same i e .mirrored, [e], s) else
      -- Two numbers are equal if none is less.
      let op : Op := if s.context.sort x == some .real then .realLe else .le
      let (j, s) := s.add ⟨op, [x, y]⟩ .bool
      let (k, s) := s.add ⟨op, [y, x]⟩ .bool
      (.node i, [], { s with
        sums := s.sums.push i, waiting := (((s.waiting.push x).push y).push j).push k })
    else (s.simpler i).getD (.node i, [x, y], s)
  | none, ⟨.le, [x, y]⟩ | none, ⟨.realLe, [x, y]⟩ =>
    if let some way := s.pushed i then s.push i way
    else if s.isBounded x && s.isBounded y then (.node i, [x, y], s)
    else (.node i, [], { s with sums := s.sums.push i, waiting := (s.waiting.push x).push y })
  | none, ⟨.distinct, args⟩ =>
    (.node i, [], { s with distincts := s.distincts.push i, waiting := s.waiting ++ args.toArray })
  | none, n => match s.sameWord i with
    | (some (step, needed), s) => (step, needed, s)
    | (none, s) => (s.simpler i).getD (.node i, n.args, s)

/-- Whether a term has wires. -/
def hasWires (t : Context) (i : Nat) : Bool := t.sort i matches some .bool | some (.word _)

/-- Plan the steps for a node and what it needs. A known value is only used below the root. -/
partial def visit (s : Planner) (root : Nat) : Planner := Id.run do
  let mut s := s
  let mut stack : Array (Nat × Option Step) := #[(root, none)]
  while !stack.isEmpty do
    let (i, step) := stack.back!
    stack := stack.pop
    match step with
    | some step => s := { s with steps := s.steps.push step, state := s.state.set! i 2 }
    | none =>
      if s.state.get! i != 0 && !(s.state.get! i == 3 && i == root) ||
          !(hasWires s.context i || s.isBounded i) then
        continue
      if s.context.known.values[i]!.isSome && i != root then
        s := { s with steps := s.steps.push (.known i), state := s.state.set! i 3 }
      else
        let (step, needed, s') := s.rule i
        s := { s' with state := s'.state.set! i 1 }
        stack := stack.push (i, some step)
        for a in needed do if s.state.get! a == 0 then stack := stack.push (a, none)
  return s

/-- Ask whether an integer is at most the one before `x`, which is its value but not an integer. -/
def split (s : Planner) (t : Nat) (x : Rat) : Planner :=
  let (k, s) := s.add ⟨.int x.floor, []⟩ .int
  let (e, s) := s.add ⟨.le, [t, k]⟩ .bool
  { s with waiting := s.waiting.push e }

/-- Plan the steps for all terms that wait. -/
partial def visitAll (s : Planner) : Planner :=
  if s.waiting.isEmpty then s
  else
    let i := s.waiting.back!
    let s := { s with waiting := s.waiting.pop }
    (if s.context.isElement i then s.visitElement i
      else if s.context.isNumber i then s.visitNumber i else s.visit i).visitAll

end Planner

/-- A plan for a problem. -/
def plan (t : Context) (isOpen : Bool) : Planner :=
  let roots := roots t
  (roots.foldl (init := Planner.start t roots isOpen) fun s i => s.visit i).visitAll

end Eremos.Circuit
