import Eremos.Circuit.Steps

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

/-! ## Steps -/

structure Planner where
  context : Context
  /-- The index of each node, if there are arrays or functions. -/
  index : Std.HashMap Node Nat := {}
  /-- For each node of the problem, another one that replaces it, and the equation that says so. -/
  replaced : Array (Option (Nat × Nat))
  /-- For each node, `1` if it waits for others, and `2` if it is done. -/
  state : ByteArray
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
  state := ⟨Array.replicate t.problem.nodes.size 0⟩

/-- The index of a node, which is added if it is new. -/
def add (s : Planner) (n : Node) (sort : Srt) : Nat × Planner :=
  match s.index[n]? with
  | some i => (i, s)
  | none =>
    let { context, index, replaced, state, steps, waiting, calls, equations, indices, arrays,
          elements, links, distincts, sums := all, products, monomials, factors, neighbors, hits } := s
    let { problem, sorts, known, sums, tables, root, index := places } := context
    let { nodes, asserts, patterns } := problem
    let { values, isRefuted } := known
    let i := nodes.size
    (i, {
      context := { problem := { nodes := nodes.push n, asserts, patterns }, sorts := sorts.push sort
                   known := { values := values.push none, isRefuted }, sums, tables, root
                   index := places }
      index := index.insert n i, replaced := replaced.push none, state := state.push 0
      steps, waiting, calls, equations, indices, arrays, elements, links, distincts, sums := all
      products, monomials, factors, neighbors, hits })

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
  if s.state.get! i != 0 then s
  else
    let s := { s with state := s.state.set! i 2 }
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
    else if s.context.isNumber x then
      -- Two numbers are equal if none is less.
      let op : Op := if s.context.sort x == some .real then .realLe else .le
      let (j, s) := s.add ⟨op, [x, y]⟩ .bool
      let (k, s) := s.add ⟨op, [y, x]⟩ .bool
      (.node i, [], { s with
        sums := s.sums.push i, waiting := (((s.waiting.push x).push y).push j).push k })
    else (.node i, [x, y], s)
  | none, ⟨.le, [x, y]⟩ | none, ⟨.realLe, [x, y]⟩ =>
    (.node i, [], { s with sums := s.sums.push i, waiting := (s.waiting.push x).push y })
  | none, ⟨.distinct, args⟩ =>
    (.node i, [], { s with distincts := s.distincts.push i, waiting := s.waiting ++ args.toArray })
  | none, n => (.node i, n.args, s)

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
      if s.state.get! i != 0 && !(s.state.get! i == 3 && i == root) || !hasWires s.context i then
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
