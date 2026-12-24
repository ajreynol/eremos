import Eremos.Cover.Graph

/-!
# From a cell to a model

When nothing more follows in a cell and nothing is left to split on, its terms get values:

* **A number** has the value that the arithmetic suggests.
* **Each class of a declared sort** gets a value of its own.
* **A class of a datatype** gets what its constructor builds, or else a value that no other
  class has.
* **A function** gets a row in its table for each application. The terms are evaluated in
  order, so the rows always agree with the values of the arguments.

If the terms do not get the values that they have in the cell, `Build.wrong` says where.
Nothing here is proven: the solver evaluates the problem again in the model.
-/

namespace Eremos.Cover

/-! ## Values of a sort -/

/-- What is needed to count through the values of datatypes. -/
structure Supply where
  /-- A small value of each datatype. -/
  first : Std.HashMap Datatype Val := {}
  /-- The number of values of each datatype that has finitely many. -/
  sizes : Std.HashMap Datatype Nat := {}
  /-- For the others, a constructor and a field that have infinitely many. -/
  wide : Std.HashMap Datatype (Nat × Nat) := {}

namespace Supply

def firstOf (s : Supply) : Srt → Option Val
  | .datatype d => s.first[d]?
  | t => t.default

/-- The number of values of a sort, or `none` if there are infinitely many. It is only right for
datatypes that are known. -/
def sizeOf (s : Supply) : Srt → Option Nat
  | .bool => some 2
  | .word w => some (2 ^ w)
  | .int | .declared _ => none
  | .datatype d => s.sizes[d]?

/-- Different values of a sort for different numbers, as long as there are any. -/
partial def nth (s : Supply) (t : Srt) (n : Nat) : Option Val :=
  match t with
  | .bool => if n < 2 then some (.bool (n == 1)) else none
  | .int => some (.int n)
  | .word w => if n < 2 ^ w then some (.word w (.ofNat w n)) else none
  | .declared id => some (.element id n)
  | .datatype d =>
    match s.wide[d]? with
    | some (c, k) => do
      if n = 0 then s.first[d]? else
      let fields ← (← d.fields c).zipIdx.mapM fun (t, j) =>
        if j = k then s.nth t (n - 1) else s.firstOf t
      return .built d c fields
    | none => Id.run do
      let mut n := n
      for c in [0:d.size] do
        let some ts := d.fields c | continue
        let count := ts.foldl (fun k t => k * (s.sizeOf t).getD 1) 1
        if n < count then
          let mut fields := []
          for t in ts do
            let size := (s.sizeOf t).getD 1
            let some v := s.nth t (n % size) | return none
            fields := v :: fields
            n := n / size
          return some (.built d c fields.reverse)
        n := n - count
      return none

/-- Take note of a datatype and of all those that its fields have. -/
partial def add (s : Supply) (d : Datatype) : Supply := Id.run do
  if s.first.contains d then return s
  let mut found : Std.HashMap Datatype (Array (List Srt)) := {}
  let mut order := #[]
  let mut todo := [d]
  while !todo.isEmpty do
    let e := todo.headD d
    todo := todo.tail
    if found.contains e || s.first.contains e then continue
    let fields := (Array.range e.size).map fun c => (e.fields c).getD []
    found := found.insert e fields
    order := order.push e
    for ts in fields do
      for t in ts do
        if let .datatype e := t then todo := e :: todo
  let mut s := s
  -- Each round finds the values and the sizes that need one step more.
  for _ in [0:order.size + 1] do
    let before := s
    for e in order do
      let fields := found.getD e #[]
      if !s.first.contains e then
        for c in [0:fields.size] do
          if let some vs := fields[c]!.mapM before.firstOf then
            s := { s with first := s.first.insert e (.built e c vs) }
            break
      if !s.sizes.contains e then
        let known := fields.all (·.all fun
          | .datatype e => before.sizes.contains e
          | t => (before.sizeOf t).isSome)
        if known then
          let size := fields.foldl (init := 0) fun n ts =>
            n + ts.foldl (fun k t => k * (before.sizeOf t).getD 1) 1
          s := { s with sizes := s.sizes.insert e size }
  -- What has infinitely many values is above a sort that does, or contains itself.
  for _ in [0:2] do
    for _ in [0:order.size] do
      for e in order do
        if s.sizes.contains e || s.wide.contains e then continue
        let fields := found.getD e #[]
        for c in [0:fields.size] do
          let place := fields[c]!.findIdx? fun
            | .datatype e => s.wide.contains e
            | t => (s.sizeOf t).isNone
          if let some k := place then
            s := { s with wide := s.wide.insert e (c, k) }
            break
    for e in order do
      if s.sizes.contains e || s.wide.contains e then continue
      let fields := found.getD e #[]
      for c in [0:fields.size] do
        let place := fields[c]!.findIdx? fun
          | .datatype e => !s.sizes.contains e
          | _ => false
        if let some k := place then
          s := { s with wide := s.wide.insert e (c, k) }
          break
  return s

end Supply

/-! ## Values of terms -/

/-- What a cell says about its terms. -/
structure Sketch where
  graph : Graph
  doms : Array Dom
  /-- A term of the class of each term. -/
  root : Array Nat
  /-- The terms of a class, by its root. -/
  terms : Array (Array Nat)
  /-- An application of a constructor in a class, by its root. -/
  built : Array (Option Nat)
  phase : Nat → Bool
  /-- The number for a term that has not a single one. -/
  number : Nat → Dom → Int

/-- A term that does not get the value that it has in the cell. -/
inductive Wrong where
  /-- Its operator gives another one. -/
  | value (i : Nat)
  /-- Its function already has another one, because the values of `a` and `b` are equal. -/
  | equal (a b : Nat)

structure Build where
  supply : Supply := {}
  /-- The values of classes, by their roots. -/
  classes : Std.HashMap Nat Val := {}
  /-- Classes that contain the one that is looked at. -/
  above : Std.HashSet Nat := {}
  /-- The values of datatypes that some class has. -/
  used : Std.HashSet Val := {}
  /-- The number of the last value that was tried for each sort. -/
  count : Std.HashMap Srt Nat := {}
  tables : Std.HashMap Symbol Table := {}
  /-- The application that each row is from. -/
  rows : Std.HashMap (Symbol × List Val) Nat := {}
  values : Array (Option Val) := #[]
  wrong : List Wrong := []

abbrev BuildM := ReaderT Sketch (StateM Build)

/-- The most values to try for one class. -/
def maxTries : Nat := 10000

/-- A value of a datatype that no class has, built by a constructor that `allowed` has, with those
fields that are known. If there is none, any value. -/
def fresh (d : Datatype) (allowed : Nat → Bool) (known : Nat → Nat → Option Val) : BuildM (Option Val) := do
  modify fun b => { b with supply := b.supply.add d }
  let b ← get
  let supply := b.supply
  let start := b.count.getD (.datatype d) 0
  let mut any := none
  let ways := (List.range d.size).filterMap fun c =>
    if allowed c then
      (d.fields c).map fun ts =>
        let free := ts.zipIdx.filter fun (_, k) => (known c k).isNone
        (c, ts, free, (free.find? fun (t, _) => (supply.sizeOf t).isNone).map (·.2))
    else none
  for n in [0:maxTries] do
    let mut more := false
    for (c, ts, free, wide) in ways do
      let mut rest := n
      let mut chosen : List (Nat × Option Val) := []
      match wide with
      | some k => chosen := free.map fun (t, j) => (j, if j = k then supply.nth t (start + n) else supply.firstOf t)
      | none =>
        for (t, j) in free do
          let size := (supply.sizeOf t).getD 1
          chosen := (j, supply.nth t (rest % size)) :: chosen
          rest := rest / size
        if rest != 0 then continue
      more := true
      let fields := (List.range ts.length).mapM fun k => known c k <|> (chosen.lookup k).join
      let some fields := fields | continue
      let v := .built d c fields
      if !b.used.contains v then
        modify fun b => { b with count := b.count.insert (.datatype d) (start + n) }
        return some v
      if any.isNone then any := some v
    if !more then break
  return any

/-- The value of a term, from what the cell says about its class. -/
partial def valueOf (t : Nat) : BuildM (Option Val) := do
  let cell ← read
  let d := cell.doms.getD t .any
  match cell.graph.sorts[t]! with
  | none => return none
  | some .bool => return some (.bool ((d.point?.map (· != 0)).getD (cell.phase t)))
  | some .int => return some (.int ((d.point?).getD (cell.number t d)))
  | some (.word w) => return some (.word w (.ofInt w ((d.point?).getD (cell.number t d))))
  | some (.declared s) =>
    let r := cell.root[t]!
    if let some v := (← get).classes[r]? then return v
    modifyGet fun b =>
      let n := b.count.getD (.declared s) 0
      let v := .element s n
      (some v, { b with
        classes := b.classes.insert r v, count := b.count.insert (.declared s) (n + 1) })
  | some (.datatype e) =>
    let r := cell.root[t]!
    if let some v := (← get).classes[r]? then return v
    -- A value cannot contain itself.
    if (← get).above.contains r then return none
    modify fun b => { b with above := b.above.insert r }
    let v ← match cell.built[r]! with
      | some k =>
        let c := match cell.graph.nodes[k]!.op with
          | .construct _ c => c
          | _ => 0
        let fields ← cell.graph.nodes[k]!.args.mapM valueOf
        pure ((fields.mapM id).map (.built e c))
      | none =>
        -- The fields for which there is a selector, if it is for the constructor that is chosen.
        let mut known : List ((Nat × Nat) × Option Val) := []
        for u in cell.terms[r]! do
          for i in cell.graph.uses.functions[u]! do
            if let .select _ c k := cell.graph.nodes[i]!.op then
              if (known.lookup (c, k)).isNone then
                known := ((c, k), ← valueOf i) :: known
        let allowed (c : Nat) : Bool := match d with
          | .oneOf _ set => set.testBit c
          | _ => true
        fresh e allowed fun c k => (known.lookup (c, k)).join
    modify fun b => { b with
      above := b.above.erase r
      classes := match v with
        | some v => b.classes.insert r v
        | none => b.classes
      used := match v with
        | some v => b.used.insert v
        | none => b.used }
    return v

/-! ## Tables -/

/-- The value of a function for some arguments: that of the row, or else that of the node `i`, for
which there is a new row. -/
def call (f : Symbol) (i : Nat) (args : List Val) : BuildM (Option Val) := do
  if let some v := ((← get).tables[f]?).bind (·.rows[args]?) then return v
  let v ← valueOf i
  if let some v := v then
    modify fun b => { b with
      rows := b.rows.insert (f, args) i
      tables := b.tables.alter f fun
        | some t => some { t with rows := t.rows.insert args v }
        | none => some { rows := ({} : Std.HashMap (List Val) Val).insert args v, default := v } }
  return v

/-- The symbol that gives a node its value, if it is up to the model. -/
def symbolOf (op : Op) (args : List Val) : Option Symbol :=
  match op, args with
  | .apply f ps s, _ => some ⟨f, ps, s⟩
  | .quotient, [_, .int 0] => some .quotient
  | .remainder, [_, .int 0] => some .remainder
  | .select d c k, [.built _ c' _] =>
    if c' = c then none else ((d.fields c).bind (·[k]?)).map (.select d c k)
  | _, _ => none

/-- Give a ground node its value, after its arguments. -/
def evaluateNode (i : Nat) : BuildM (Option Val) := do
  let cell ← read
  let n := cell.graph.nodes[i]!
  let values := (← get).values
  let some args := n.args.mapM fun a => values[a]!.map (·, a) | return none
  let vs := args.map (·.1)
  match n.op with
  | .const x s =>
    let v ← valueOf i
    if let some v := v then
      modify fun b => { b with tables := b.tables.insert ⟨x, [], s⟩ { default := v } }
    return v
  | op =>
    match symbolOf op vs with
    | some f =>
      -- Division by `0` is a function of the first argument.
      let vs := vs.take f.params.length
      let v ← call f i vs
      if cell.graph.member[i]! then
        if let some j := (← get).rows[(f, vs)]? then
          if cell.root[i]! != cell.root[j]! && v != (← valueOf i) then
            let pairs := n.args.zip cell.graph.nodes[j]!.args
            if let some (a, b) := pairs.find? fun (a, b) => cell.root[a]! != cell.root[b]! then
              modify fun b' => { b' with wrong := .equal a b :: b'.wrong }
      return v
    | none =>
      let v := op.eval {} vs
      let d := cell.doms.getD i .any
      let fits := match v with
        | some (.bool b) => d.point?.all (· == if b then 1 else 0)
        | some (.int n) => d.has n
        | some (.word _ x) => d.has x.toNat
        | _ => true
      unless fits do modify fun b => { b with wrong := .value i :: b.wrong }
      return v

/-- Build a model. The first node that is wrong is the first in `wrong`. -/
def Sketch.build (cell : Sketch) : Build := Id.run do
  let run : BuildM Unit := do
    for i in cell.graph.ground do
      let v ← evaluateNode i
      modify fun b => { b with values := b.values.set! i v }
    modify fun b => { b with wrong := b.wrong.reverse }
  return ((run.run cell).run { values := Array.replicate cell.graph.nodes.size none }).2

def Build.model (b : Build) : Model := { tables := b.tables }

end Eremos.Cover
