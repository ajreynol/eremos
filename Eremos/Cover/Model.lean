import Eremos.Cover.Graph

/-!
# From a cell to a model

When nothing more follows in a cell and nothing is left to split on, its terms get values:

* **A number** has the value that the arithmetic suggests.
* **Each class of a declared sort** gets a value of its own.
* **A class of a datatype** gets what its constructor builds, or else a value that no other
  class has.
* **A class of arrays** gets the elements that are read from it. The search asks for those before
  and after writing, so arrays that are written only have to agree on the element everywhere else.
  That is the default of the sort.
* **A class of sets** gets the elements that are said to be in it.
* **A function** gets a row in its table for each application. The terms are evaluated in
  order, so the rows always agree with the values of the arguments.

If the terms do not get the values that they have in the cell, `Build.wrong` says where.

If there are quantifiers, then what the model says of all other values matters too. The declared
sorts get no more values than their terms have, and the default of a table is the value that it
has most often. So is the element of an array everywhere else.

Nothing here is proven: the solver evaluates the problem again in the model, or checks a
certificate.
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

/-- The sort of what is in an array, or in the arrays in it. -/
def core : Srt → Srt
  | .array _ t => core t
  | .set t => core t
  | t => t

namespace Supply

def firstOf (s : Supply) : Srt → Option Val
  | .datatype d => s.first[d]?
  | .array i t => (s.firstOf t).map (.array i)
  | .set t => some (.set (.nothing t))
  | t => t.default

/-- The number of values that `nth` has for a sort, or `none` if there are infinitely many. It is
only right for datatypes that are known. -/
def sizeOf (s : Supply) : Srt → Option Nat
  | .bool => some 2
  | .word w => some (2 ^ w)
  | .int | .real | .string | .declared _ => none
  | .datatype d => s.sizes[d]?
  | .array _ t => s.sizeOf t
  -- Large numbers are as good as infinitely many.
  | .set t => (s.sizeOf t).bind fun n => if n ≤ 16 then some (2 ^ n) else none

/-- Different strings for different numbers, the short ones first. -/
partial def textOf (n : Nat) : Text :=
  if n = 0 then [] else textOf ((n - 1) / 26) ++ [97 + (n - 1) % 26]

/-- Different values of a sort for different numbers, as long as there are any. -/
partial def nth (s : Supply) (t : Srt) (n : Nat) : Option Val :=
  match t with
  | .bool => if n < 2 then some (.bool (n == 1)) else none
  | .int => some (.int n)
  | .real => some (.real n)
  | .string => some (.text (textOf n))
  | .word w => if n < 2 ^ w then some (.word w (.ofNat w n)) else none
  | .declared id => some (.element id n)
  | .array i t => do (← s.firstOf (.array i t)).write (← s.nth i 0) (← s.nth t n)
  -- The set has an element for each bit of the number that is one.
  | .set t => do
    let bits := (List.range (n.log2 + 1)).filter n.testBit
    .set <$> bits.foldlM (fun a k => do a.write (← s.nth t k) (.bool true)) (.nothing t)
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
        if let .datatype e := core t then todo := e :: todo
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
        let known := fields.all (·.all fun t => (before.sizeOf t).isSome)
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
          let place := fields[c]!.findIdx? fun t => match core t with
            | .datatype e => s.wide.contains e
            | t => (s.sizeOf t).isNone
          if let some k := place then
            s := { s with wide := s.wide.insert e (c, k) }
            break
    for e in order do
      if s.sizes.contains e || s.wide.contains e then continue
      let fields := found.getD e #[]
      for c in [0:fields.size] do
        let place := fields[c]!.findIdx? fun t => match core t with
          | .datatype e => !s.sizes.contains e
          | _ => false
        if let some k := place then
          s := { s with wide := s.wide.insert e (c, k) }
          break
  return s

/-- Take note of the datatype that the values of a sort are made of, if there is one. -/
def addSort (s : Supply) (t : Srt) : Supply :=
  match core t with
  | .datatype d => s.add d
  | _ => s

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
  /-- The same for a real number. -/
  real : Nat → Dom → Rat
  /-- Whether the value of a term matters. -/
  matters : Nat → Bool := fun _ => true
  /-- Whether arrays have the element that they have most often at all other indices. -/
  usual : Bool := false
  /-- The words for strings, by the roots of their classes. -/
  texts : Std.HashMap Nat Text := {}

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
  /-- How far apart the numbers of values of datatypes are that are chosen freely. If that is more
  than how deep the terms are, then nothing that is built from one is another one. -/
  spacing : Nat := 0
  tables : Std.HashMap Symbol Table := {}
  /-- For the root of a class of arrays, one that it is related to by writing. -/
  families : Std.HashMap Nat Nat := {}
  /-- The nodes that read the arrays of a family. -/
  reads : Std.HashMap Nat (Array Nat) := {}
  /-- The element that the arrays of a family have everywhere else. -/
  bases : Std.HashMap Nat Val := {}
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
  let start := b.count.getD (.datatype d) b.spacing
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
        modify fun b => { b with
          count := b.count.insert (.datatype d) (start + n + b.spacing) }
        return some v
      if any.isNone then any := some v
    if !more then break
  return any

/-- The class that stands for all that are related to one by writing. -/
partial def Build.family (b : Build) (r : Nat) : Nat :=
  match b.families[r]? with
  | some q => b.family q
  | none => r

/-- Find out which arrays are related, and what is read from them. -/
def Build.relate (b : Build) (cell : Sketch) : Build := Id.run do
  let g := cell.graph
  if g.uses.reads.isEmpty && g.uses.writes.isEmpty then return b
  let mut b := b
  for w in g.uses.writes do
    if let a :: _ := g.nodes[w]!.args then
      if cell.matters w then
        let (x, y) := (b.family cell.root[a]!, b.family cell.root[w]!)
        if x != y then b := { b with families := b.families.insert (max x y) (min x y) }
  for i in g.uses.reads do
    if let a :: _ := g.nodes[i]!.args then
      if cell.matters i then
        let r := b.family cell.root[a]!
        b := { b with reads := b.reads.insert r ((b.reads.getD r #[]).push i) }
  for (r, v) in b.classes do
    if let some d := v.base then b := { b with bases := b.bases.insert (b.family r) d }
  return b

/-- The value that comes most often. Of several, the last one. -/
def commonest (values : List Val) : Option Val := Id.run do
  let mut (best, most) := (none, 0)
  let mut counts : Std.HashMap Val Nat := {}
  for v in values do
    let n := counts.getD v 0 + 1
    counts := counts.insert v n
    if n ≥ most then (best, most) := (some v, n)
  return best

mutual

/-- The element that an array with the elements `t` has where nothing says what it is. -/
partial def baseOf (r : Nat) (s t : Srt) : BuildM (Option Val) := do
  let b ← get
  let r := b.family r
  if let some v := b.bases[r]? then return v
  let usual ←
    if (← read).usual && s matches .int | .real then
      pure (commonest ((← (b.reads.getD r #[]).toList.mapM valueOf).filterMap id))
    else pure none
  modify fun b => { b with supply := b.supply.addSort t }
  let base := usual <|> (← get).supply.firstOf t
  if let some v := base then modify fun b => { b with bases := b.bases.insert r v }
  return base

/-- The value of a term, from what the cell says about its class. -/
partial def valueOf (t : Nat) : BuildM (Option Val) := do
  let cell ← read
  let d := cell.doms.getD t .any
  match cell.graph.sorts[t]! with
  | none => return none
  | some .bool => return some (.bool ((d.point?.map (· != 0)).getD (cell.phase t)))
  | some .int => return some (.int ((d.point?).getD (cell.number t d)))
  | some .real => return some (.real (cell.real t d))
  | some (.word w) => return some (.word w (.ofInt w ((d.point?).getD (cell.number t d))))
  | some .string =>
    let r := cell.root[t]!
    if let some v := (← get).classes[r]? then return v
    let literal := cell.terms[r]!.findSome? fun u => match cell.graph.nodes[u]!.op with
      | .text (.literal s) => some (Val.text s)
      | _ => none
    modifyGet fun b =>
      let n := b.count.getD .string 0
      let v := (cell.texts[r]?.map Val.text <|> literal).getD (.text (Supply.textOf n))
      (some v, { b with
        classes := b.classes.insert r v, count := b.count.insert .string (n + 1) })
  | some (.declared s) =>
    let r := cell.root[t]!
    if let some v := (← get).classes[r]? then return v
    modifyGet fun b =>
      let n := b.count.getD (.declared s) 0
      let v := .element s n
      (some v, { b with
        classes := b.classes.insert r v, count := b.count.insert (.declared s) (n + 1) })
  | some (.array s e) =>
    let r := cell.root[t]!
    if let some v := (← get).classes[r]? then return v
    let mut array := (← baseOf r s e).map (.array s)
    -- The index and the element of each term that reads the array, by the value of the index.
    let mut rows : Std.HashMap Val (Nat × Nat) := {}
    for u in cell.terms[r]! do
      for i in cell.graph.uses.functions[u]! do
        let ⟨.read, [a, j]⟩ := cell.graph.nodes[i]! | continue
        if a != u || !cell.matters i then continue
        let some x ← valueOf j | return none
        match rows[x]? with
        | some (k, i') =>
          if cell.root[i]! != cell.root[i']! && (← valueOf i) != (← valueOf i') then
            modify fun b => { b with wrong := .equal j k :: b.wrong }
        | none =>
          let some y ← valueOf i | return none
          rows := rows.insert x (j, i)
          array := array.bind (·.write x y)
    if let some v := array then modify fun b => { b with classes := b.classes.insert r v }
    return array
  | some (.set s) =>
    let r := cell.root[t]!
    if let some v := (← get).classes[r]? then return v
    let mut array := some (Val.nothing s)
    let mut rows : Std.HashMap Val (Nat × Nat) := {}
    for u in cell.terms[r]! do
      for i in cell.graph.uses.functions[u]! do
        let ⟨.member, [a, j]⟩ := cell.graph.nodes[i]! | continue
        if a != u || !cell.matters i then continue
        let some x ← valueOf j | return none
        match rows[x]? with
        | some (k, i') =>
          if cell.root[i]! != cell.root[i']! && (← valueOf i) != (← valueOf i') then
            modify fun b => { b with wrong := .equal j k :: b.wrong }
        | none =>
          let some y ← valueOf i | return none
          rows := rows.insert x (j, i)
          array := array.bind (·.write x y)
    let v := array.map .set
    if let some v := v then modify fun b => { b with classes := b.classes.insert r v }
    return v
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

end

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
  | .realDiv, [_, .real 0] => some .ratio
  | .select d c k, [.built _ c' _] =>
    if c' = c then none else ((d.fields c).bind (·[k]?)).map (.select d c k)
  | _, _ => none

/-- The value of a node, if it does not take those of all arguments to know it. -/
def evaluateEarly (op : Op) (args : List (Option Val)) : Option Val :=
  match op, args with
  | .and, [some (.bool false), _] | .and, [_, some (.bool false)] => some (.bool false)
  | .or, [some (.bool true), _] | .or, [_, some (.bool true)] => some (.bool true)
  | .ite, [some (.bool c), u, v] => if c then u else v
  | _, _ => none

/-- Give a ground node its value, after its arguments. -/
def evaluateNode (i : Nat) : BuildM (Option Val) := do
  let cell ← read
  if let some v := cell.graph.value i then return v
  let n := cell.graph.nodes[i]!
  let values := (← get).values
  if n.op matches .forall .. then return cell.doms[i]!.point?.map (.bool <| · != 0)
  if n.op matches .witness .. | .difference then return (← valueOf i)
  if let some v := evaluateEarly n.op (n.args.map (values[·]!)) then return v
  let some args := n.args.mapM fun a => values[a]!.map (·, a) | return none
  let vs := args.map (·.1)
  match n.op with
  | .const x s =>
    let v ← valueOf i
    if let some v := v then
      modify fun b => { b with tables := b.tables.insert ⟨x, [], s⟩ { default := v } }
    return v
  | op =>
    match if cell.graph.model.isSome then none else symbolOf op vs with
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
      let v := op.eval (cell.graph.model.getD {}) vs
      let d := cell.doms.getD i .any
      let fits := match v with
        | some (.bool b) => d.point?.all (· == if b then 1 else 0)
        | some (.int n) => d.has n
        | some (.word _ x) => d.has x.toNat
        | _ => true
      -- The class of a field has another value if the term would have to contain itself.
      let fits ← if n.op matches .select .. then pure (fits && v == (← valueOf i)) else pure fits
      unless fits do modify fun b => { b with wrong := .value i :: b.wrong }
      return v

/-- The most by which values are spaced apart. -/
def maxSpacing : Nat := 50

/-- How deep each term that a constructor builds is, and `0` for the others. -/
def depths (g : Graph) : Std.HashMap Nat Nat :=
  g.uses.datatypes.foldl (init := {}) fun depths (i, _) => match g.nodes[i]! with
    | ⟨.construct .., args⟩ => depths.insert i (args.foldl (fun n a => max n (depths.getD a 0)) 0 + 1)
    | _ => depths

/-- Build a model with this spacing. -/
def Sketch.buildWith (cell : Sketch) (spacing : Nat) : Build := Id.run do
  let run : BuildM Unit := do
    -- What constructors build from literals alone comes first, since no other value can be the same.
    let mut closed : Std.HashSet Nat := {}
    for (i, _) in cell.graph.uses.datatypes do
      let ⟨.construct .., args⟩ := cell.graph.nodes[i]! | continue
      let literal (a : Nat) : Bool := closed.contains a ||
        cell.graph.nodes[a]!.op matches .int _ | .real _ | .word .. | .bool _
      if args.all literal then
        closed := closed.insert i
        let _ ← valueOf i
    for i in cell.graph.ground do
      unless cell.matters i do continue
      let v ← evaluateNode i
      modify fun b => { b with values := b.values.set! i v }
    modify fun b => { b with wrong := b.wrong.reverse }
  let mut b : Build := { values := Array.replicate cell.graph.nodes.size none, spacing }
  if cell.graph.model.isSome then
    -- The classes of terms with values have these.
    for i in cell.graph.ground do
      let some v := cell.graph.value i | continue
      match v with
      | .element s n => b := { b with
          classes := b.classes.insert cell.root[i]! v
          count := b.count.insert (.declared s) (max (n + 1) (b.count.getD (.declared s) 0)) }
      | .built .. => b := { b with
          classes := b.classes.insert cell.root[i]! v, used := b.used.insert v }
      | .array .. | .updated .. | .set _ => b := { b with classes := b.classes.insert cell.root[i]! v }
      | _ => pure ()
  return ((run.run cell).run (b.relate cell)).2

/-- Build a model. The first node that is wrong is the first in `wrong`. -/
def Sketch.build (cell : Sketch) : Build := Id.run do
  let b := cell.buildWith 0
  if b.wrong.isEmpty || cell.graph.uses.structural.isEmpty then return b
  let depth := (depths cell.graph).fold (fun n _ k => max n k) 0
  if depth > maxSpacing then return b
  let c := cell.buildWith (depth + 1)
  return if c.wrong.isEmpty then c else b

/-- The value of a term, or any if it does not matter. -/
def valueOrAny (b : Build) (supply : Supply) (g : Graph) (i : Nat) : Option Val :=
  b.values.getD i none <|> g.sorts[i]!.bind supply.firstOf

/-- The arrays that a value consists of. -/
partial def arraysIn : Val → List Val
  | .array s e => .array s e :: arraysIn e
  | .updated i e r => .updated i e r :: (arraysIn i ++ arraysIn e ++ (arraysIn r).tail)
  | .built _ _ us => us.flatMap arraysIn
  | .set a => a.entries.flatMap fun (x, _) => arraysIn x
  | _ => []

/-- For each declared sort with values in this one, a number that is greater than theirs. -/
partial def sizesIn (sizes : Std.HashMap Nat Nat) : Val → Std.HashMap Nat Nat
  | .element s n => if sizes.getD s 0 > n then sizes else sizes.insert s (n + 1)
  | .array _ e => sizesIn sizes e
  | .updated i e r => sizesIn (sizesIn (sizesIn sizes i) e) r
  | .built _ _ us => us.foldl sizesIn sizes
  | .set a => sizesIn sizes a
  | _ => sizes

/-- The model, with a table for each symbol that the graph has. With `finite`, the declared sorts
only have the values that some term has, and each array that a term has as its value gets a name. -/
def Build.model (b : Build) (g : Graph) (finite : Bool := false) : Model := Id.run do
  let mut (tables, supply) := (b.tables, b.supply)
  if finite then
    for (f, t) in b.tables do
      if !f.params.isEmpty then
        let rows := t.rows.toList.map fun (key, v) => (b.rows.getD (f, key) 0, v)
        let rows := rows.mergeSort fun x y => x.1 ≤ y.1
        tables := tables.insert f { t with default := (commonest (rows.map (·.2))).getD t.default }
  for (op, _) in g.heads do
    let symbol : Option Symbol := match op with
      | .const x s => some ⟨x, [], s⟩
      | .apply f ps s => some ⟨f, ps, s⟩
      | _ => none
    let some f := symbol | continue
    if tables.contains f then continue
    supply := supply.addSort f.result
    if let some v := supply.firstOf f.result then tables := tables.insert f { default := v }
  if !finite then return { tables }
  let mut sizes : Std.HashMap Nat Nat := {}
  for s in g.sorts do
    if let some (.declared s) := s then
      if !sizes.contains s then sizes := sizes.insert s (max 1 (b.count.getD (.declared s) 0))
  for i in g.ground do
    if g.sorts[i]! matches some (.array ..) | some (.set _) then
      for v in (valueOrAny b supply g i).elim [] arraysIn do
        tables := tables.insertIfNew (Symbol.array v) { default := v }
  -- Some sorts are only those of fields and elements.
  for (_, t) in tables do
    sizes := t.rows.fold (fun sizes _ v => sizesIn sizes v) (sizesIn sizes t.default)
  for (s, n) in sizes do
    for j in [0:n] do tables := tables.insert (Symbol.element s j) { default := .element s j }
  return { tables, sizes }

/-- The graph as one about a model, in which nothing is known of its quantifiers. `values` has the
values of the terms that the model says nothing about. -/
def Graph.given (g : Graph) (m : Model) (values : Array (Option Val)) : Graph := Id.run do
  let all := Id.run do
    let mut all : Array (Option Val) := Array.mkEmpty g.nodes.size
    for n in g.nodes do
      let v := Problem.lift (n.op.eval m) (n.args.map fun a => all[a]!)
      let v := match n.op with
        | .witness _ s => values.getD all.size none <|> s.default
        | .const .. => values.getD all.size none <|> v
        | _ => v
      all := all.push v
    return all
  let mut elements := {}
  for i in g.ground do
    if let some (.element s n) := all[i]! then elements := elements.insertIfNew (.element s n) i
  return { g with
    model := some m, values := all, elements, told := {}, tests := {}, choices := {}, loose := true
    instances := {}, shared := {}, bits := {}, positions := {}, synthetic := {}, roots := #[]
    said := {}, clauses := #[], stated := 0, defined := {}, unfolded := {}, after := {}
    asked := {}, same := {}, overlaps := {}, compared := {}, kept := {}, wanted := #[]
    pending := #[], current := 0 }

end Eremos.Cover
