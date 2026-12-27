import Eremos.Cover.Model

/-!
# From a counterexample to an instance

A counterexample gives the variables of a quantifier values for which the body is false in the
current model. An instance with these values rules out this model, but there can be infinitely
many like it. So the terms for the variables should say where the values come from:

* **An argument of a function** is the term from which the function has its value there. If that is
  the value for all others, then it is any argument of the function that makes the body false too.
* **An integer** is the greatest lower bound that the counterexample has for it, as a term, plus a
  small constant. The facts that made the body false hold for that too, and there are finitely
  many such terms. This is quantifier elimination as in Cooper's method, but only for the case
  that the counterexample is in.
* **A real number** is the closest bound too, if it may be equal to it. Otherwise it is the middle
  between the closest bounds, or `1` away from the only one. This is quantifier elimination as in
  Ferrante and Rackoff's method, again only for one case.
* **An array** is an element of another array if the body writes it there and the result has to be
  equal to a term. Otherwise it is any array with the elements changed that the counterexample looks
  at.
* **Any other value** is that of some term that has it, or of one whose value also makes the body
  false, or a literal.

Nothing here is proven: every instance follows from its quantifier.
-/

namespace Eremos.Cover

/-- A sum that is not negative in the counterexample, or that is `0`, or positive if `strict`.
Only facts about real numbers are strict. -/
structure Fact where
  sum : Linear
  equal : Bool := false
  strict : Bool := false
deriving Inhabited

/-- What is known of the counterexample. -/
structure Counter where
  graph : Graph
  doms : Array Dom
  /-- The terms that matter for it. -/
  marks : Array Nat
  /-- The values there. -/
  values : Array (Option Val)
  /-- The nodes up to here are those of the graph in which an instance is needed. -/
  size : Nat

namespace Counter

def numberAt (c : Counter) (i : Nat) : Int := match c.values.getD i none <|> c.graph.value i with
  | some (.int n) => n
  | some (.word _ x) => x.toNat
  | some (.bool b) => if b then 1 else 0
  | _ => 0

def valueOf (c : Counter) (x : Linear) : Int :=
  x.terms.foldl (fun n (t, k) => n + k * c.numberAt t) x.const

/-- Whether a term is one that an instance can use, or a constant in this model. -/
def isKnown (c : Counter) (t : Nat) : Bool := (c.graph.value t).isSome

/-- The facts that made the bodies false, about integers. -/
def facts (c : Counter) : List Fact := Id.run do
  let mut found := []
  for i in c.marks do
    if c.isKnown i then continue
    let some truth := c.doms[i]!.point? | continue
    match c.graph.nodes[i]! with
    | ⟨.le, [a, b]⟩ =>
      let x := c.graph.linears[b]!.sub c.graph.linears[a]!
      found := { sum := if truth != 0 then x else (x.scale (-1)).add { const := -1 } } :: found
    | ⟨.eq, [a, b]⟩ =>
      if c.graph.sorts[a]! != some .int then continue
      let x := c.graph.linears[b]!.sub c.graph.linears[a]!
      if truth != 0 then found := { sum := x, equal := true } :: found
      else
        let x := if c.valueOf x < 0 then x.scale (-1) else x
        found := { sum := x.add { const := -1 } } :: found
    | _ => pure ()
  return found

/-- The value of a number, which can be real. -/
def realAt (c : Counter) (i : Nat) : Rat := match c.values.getD i none <|> c.graph.value i with
  | some (.real q) => q
  | _ => c.numberAt i

def realOf (c : Counter) (x : Linear) : Rat :=
  x.terms.foldl (fun q (t, k) => q + k * c.realAt t) x.const

/-- The facts that made the bodies false, about real numbers. -/
def realFacts (c : Counter) : List Fact := Id.run do
  let mut found := []
  for i in c.marks do
    if c.isKnown i then continue
    let some truth := c.doms[i]!.point? | continue
    let difference (a b : Nat) : Linear :=
      (c.graph.quotients[b]!.add (c.graph.quotients[a]!.scale (-1))).sum
    match c.graph.nodes[i]! with
    | ⟨.realLe, [a, b]⟩ =>
      let x := difference a b
      found := (if truth != 0 then { sum := x } else { sum := x.scale (-1), strict := true }) :: found
    | ⟨.eq, [a, b]⟩ =>
      if c.graph.sorts[a]! != some .real then continue
      let x := difference a b
      if truth != 0 then found := { sum := x, equal := true } :: found
      else found := { sum := if c.realOf x < 0 then x.scale (-1) else x, strict := true } :: found
    | _ => pure ()
  return found

/-- Terms of a fact that all stand for integers make it one about integers. -/
def round (c : Counter) (f : Fact) : Fact ⊕ Fact :=
  if f.sum.isInteger c.graph.sorts then
    .inl { sum := if f.strict then f.sum.add { const := -1 } else f.sum, equal := f.equal }
  else .inr f

/-- The most terms to replace in one fact. -/
def maxReplaced : Nat := 100

/-- A fact about variables and known terms alone, the number that the variables must keep their
values modulo, and the terms that must keep their values altogether. -/
def simplify (c : Counter) (vars : List Nat) (f : Fact) (modulus : Int) :
    Fact × Int × List Nat := Id.run do
  let mut (x, modulus, fixed) := (f.sum, modulus, [])
  for _ in [0:maxReplaced] do
    let next := x.terms.find? fun (t, _) =>
      !vars.contains t && !(c.isKnown t && t < c.size)
    let some (t, k) := next | break
    let without := x.sub ((Linear.term t).scale k)
    let value : Linear := { const := k * c.numberAt t }
    match c.graph.nodes[t]! with
    | ⟨.mod m, [_]⟩ =>
      if !c.isKnown t then modulus := modulus.lcm m
      x := without.add value
    | ⟨.div m, [a]⟩ =>
      if c.isKnown t then x := without.add value
      else
        -- `|m| * (a div m) = sign m * (a - a mod m)`
        modulus := modulus.lcm m
        let a := c.graph.linears[a]!
        let exact := a.sub { const := c.valueOf a % m }
        x := (without.scale m.natAbs).add (exact.scale (k * m.sign))
    | ⟨.ite, [b, u, v]⟩ =>
      if c.isKnown t then x := without.add value
      else x := without.add (c.graph.linears[if c.numberAt b != 0 then u else v]!.scale k)
    | _ =>
      unless c.isKnown t do fixed := t :: fixed
      x := without.add value
  return ({ f with sum := x }, modulus, fixed)

/-- A fact about real numbers with variables and known terms alone, and the terms that must keep
their values. -/
def simplifyReal (c : Counter) (vars : List Nat) (f : Fact) : Fact × List Nat := Id.run do
  let mut (x, fixed) := (f.sum, [])
  for _ in [0:maxReplaced] do
    let next := x.terms.find? fun (t, _) =>
      !vars.contains t && !(c.isKnown t && t < c.size)
    let some (t, k) := next | break
    let without := x.sub ((Linear.term t).scale k)
    let y : Quotient ← match c.graph.nodes[t]!, c.isKnown t with
      | ⟨.ite, [b, u, v]⟩, false =>
        pure c.graph.quotients[if c.numberAt b != 0 then u else v]!
      | _, known =>
        unless known do fixed := t :: fixed
        pure (.const (c.realAt t))
    x := (without.scale y.den).add (y.sum.scale k)
  return ({ f with sum := x }, fixed)

/-- What a variable becomes: a sum divided by a number. -/
structure Solution where
  var : Nat
  sum : Linear
  divisor : Int := 1

/-- Eliminate integer variables one after the other. The solution of each can have those after it.
The variables keep their values modulo `modulus`. -/
def eliminate (c : Counter) : List Nat → List Fact → (modulus : Int) → List Solution
  | [], _, _ => []
  | v :: vars, facts, modulus =>
    let coefficient (x : Linear) : Int := (x.terms.lookup v).getD 0
    let rest (x : Linear) : Linear := x.sub ((Linear.term v).scale (coefficient x))
    let here := facts.filter (coefficient ·.sum != 0)
    let others := facts.filter (coefficient ·.sum == 0)
    -- The best fact, and what `k * v` is because of it, with `k > 0`.
    let solve (x : Linear) : Int × Linear :=
      let k := coefficient x
      if k > 0 then (k, (rest x).scale (-1)) else (-k, rest x)
    let equations := here.filter (·.equal)
    let smallest := equations.foldl (init := none) fun (best : Option Fact) f =>
      if best.all fun b => (coefficient f.sum).natAbs < (coefficient b.sum).natAbs then some f else best
    let closest (lower : Bool) : Option (Int × Linear) :=
      here.foldl (init := none) fun best f =>
        if (coefficient f.sum > 0) != lower then best
        else
          let (k, x) := solve f.sum
          let better := best.all fun (l, y) =>
            if lower then c.valueOf y * k < c.valueOf x * l else c.valueOf x * l < c.valueOf y * k
          if better then some (k, x) else best
    let value := c.numberAt v
    let (k, sum) : Int × Linear := match smallest with
      | some f => solve f.sum
      | none => match closest true, closest false with
        | some (k, x), _ => (k, x.add { const := (k * value - c.valueOf x) % (k * modulus) })
        | none, some (k, x) => (k, x.sub { const := (c.valueOf x - k * value) % (k * modulus) })
        | none, none => (1, { const := value % modulus })
    let replaced := here.map fun f =>
      { f with sum := ((rest f.sum).scale k).add (sum.scale (coefficient f.sum)) }
    { var := v, sum, divisor := k } :: eliminate c vars (replaced ++ others) (k * modulus)

/-- Eliminate real variables one after the other. Also returns the facts that this leaves. -/
def eliminateReal (c : Counter) : List Nat → List Fact → List Solution × List Fact
  | [], facts => ([], facts)
  | v :: vars, facts =>
    let coefficient (x : Linear) : Int := (x.terms.lookup v).getD 0
    let rest (x : Linear) : Linear := x.sub ((Linear.term v).scale (coefficient x))
    let here := facts.filter (coefficient ·.sum != 0)
    let others := facts.filter (coefficient ·.sum == 0)
    -- What `k * v` is or is compared with because of a fact, with `k > 0`.
    let solve (x : Linear) : Nat × Linear :=
      let k := coefficient x
      (k.natAbs, if k > 0 then (rest x).scale (-1) else rest x)
    let closest (lower : Bool) : Option (Nat × Linear × Rat × Bool) :=
      here.foldl (init := none) fun best f =>
        if (coefficient f.sum > 0) != lower then best
        else
          let (k, x) := solve f.sum
          let q := c.realOf x / k
          let better := best.all fun (_, _, r, strict) =>
            (if lower then r < q else q < r) || (q == r && f.strict && !strict)
          if better then some (k, x, q, f.strict) else best
    let (k, sum) : Nat × Linear := match here.find? (·.equal) with
      | some f => solve f.sum
      | none => match closest true, closest false with
        | some (k, x, _, false), _ | _, some (k, x, _, false) => (k, x)
        | some (k, x, _), some (l, y, _) => (2 * k * l, (x.scale l).add (y.scale k))
        | some (k, x, _), none => (k, x.add { const := k })
        | none, some (k, x, _) => (k, x.sub { const := k })
        | none, none => (1, {})
    let replaced := here.map fun f =>
      { f with sum := ((rest f.sum).scale k).add (sum.scale (coefficient f.sum)) }
    let (solutions, facts) := eliminateReal c vars (replaced ++ others)
    ({ var := v, sum, divisor := k } :: solutions, facts)

/-- The arguments of functions and of products that a fact needs. They keep their values. -/
partial def variablesOf (c : Counter) (vars : List Nat) (t : Nat) : List Nat :=
  if c.isKnown t then []
  else if vars.contains t then [t]
  else c.graph.nodes[t]!.args.flatMap (c.variablesOf vars)

/-- Whether two nodes apply the same function, or read arrays that have the same value. -/
def alike (c : Counter) (i j : Nat) : Bool :=
  c.graph.head[j]! == c.graph.head[i]! && match c.graph.nodes[i]!, c.graph.nodes[j]! with
    | ⟨.read, a :: _⟩, ⟨.read, b :: _⟩
    | ⟨.member, a :: _⟩, ⟨.member, b :: _⟩ => a == b || c.isKnown a && c.graph.value a == c.graph.value b
    | _, _ => true

/-- The term from which a function has its value in the model for the value of `v`. Reading an
array is such a function too. -/
def argument (c : Counter) (v : Nat) : Option Nat :=
  c.graph.uses.functions[v]!.findSome? fun i =>
    let n := c.graph.nodes[i]!
    if n.op matches .apply .. | .read | .member then
      (n.args.idxOf? v).bind fun k => c.graph.uses.applications.findSome? fun j =>
        if j < c.size && c.alike i j then do
          let t ← c.graph.nodes[j]!.args[k]?
          let u ← c.graph.value t
          if some u == c.values.getD v none then some t else none
        else none
    else none

/-- The terms at the places of the functions where `v` is an argument. -/
def arguments (c : Counter) (v : Nat) : List Nat :=
  c.graph.uses.functions[v]!.toList.flatMap fun i =>
    let n := c.graph.nodes[i]!
    if n.op matches .apply .. | .read | .member then
      match n.args.idxOf? v with
      | some k => c.graph.uses.applications.toList.filterMap fun j =>
        if j < c.size && c.alike i j then c.graph.nodes[j]!.args[k]? else none
      | none => []
    else []

/-- Any term with the value of `v`: one that has to be equal to it, or else the first one. Terms of
the problem say more than those that instances have made up. -/
def anyWith (c : Counter) (v : Nat) (value : Val) : Option Nat :=
  let g := c.graph
  let good (old : Bool) (t : Nat) : Bool :=
    t < c.size && g.sorts[t]! == g.sorts[v]! && g.value t == some value &&
      (!old || g.generation[t]! == 0)
  let equal (old : Bool) := g.uses.equations[v]!.findSome? fun e =>
    if c.doms[e]!.itv.isTrue then g.nodes[e]!.args.find? (good old) else none
  equal true <|> g.ground.find? (good true) <|> equal false <|> g.ground.find? (good false)

/-- The value of a term of a quantifier's body, for these values of the variables. -/
partial def evaluate (g : Graph) (env : List ((Nat × Srt) × Val)) (a : Nat) :
    StateM (Std.HashMap Nat (Option Val)) (Option Val) := do
  if !g.isOpen a then return g.value a
  if let some v := (← get)[a]? then return v
  let n := g.nodes[a]!
  let v ← match n.op with
    | .var l s => pure (env.lookup (l, s))
    | op =>
      let args ← n.args.mapM (evaluate g env)
      pure (evaluateEarly op args <|> Problem.lift (op.eval (g.model.getD {})) args)
  modify (·.insert a v)
  return v

/-- The most terms to try for a variable. -/
def maxChoices : Nat := 100

/-- How often to go through the variables. A term can become possible because of another one. -/
def maxPasses : Nat := 3

/-- Terms whose values make the body false too. For arguments of functions, these are other
arguments, and for bit-vectors, whose order instances could not follow, they are terms of the body
or of the cell. `vars` has the values of the counterexample. -/
def improve (c : Counter) (q : Nat) (vars : List (Nat × Option Val)) (relevant : List Nat) :
    Std.HashMap Nat Nat := Id.run do
  let g := c.graph
  let (bound, body) := g.variables q
  if bound.length != vars.length then return {}
  let isWord (v : Nat) : Bool := g.sorts[v]! matches some (.word _)
  let choices := vars.map fun (v, _) =>
    if isWord v || (c.argument v).isNone then c.arguments v else []
  if choices.all (·.isEmpty) && !vars.any (isWord ·.1) then return {}
  let inside := (g.below body).toList.filter fun t => t < c.size && !g.isOpen t
  -- A variable without a value can have any.
  let mut env := (bound.zip vars).filterMap fun (x, (_, v)) => (v <|> x.2.default).map (x, ·)
  let isFalse (env : List ((Nat × Srt) × Val)) : Bool :=
    ((evaluate g env body).run {}).1 == some (.bool false)
  if !isFalse env then return {}
  let mut chosen : Std.HashMap Nat Nat := {}
  for _ in [0:maxPasses] do
    let before := chosen.size
    for ((x, (v, _)), others) in (bound.zip vars).zip choices do
      if chosen.contains v then continue
      let mut tried : Std.HashSet Val := {}
      let terms := if isWord v then others ++ inside ++ relevant else others
      for t in terms.filter (g.sorts[·]! == some x.2) do
        let some u := g.value t | continue
        if tried.contains u then continue
        if tried.size ≥ maxChoices then break
        tried := tried.insert u
        let env' := env.map fun (y, w) => (y, if y == x then u else w)
        if isFalse env' then
          env := env'
          chosen := chosen.insert v t
          break
    if chosen.size == before || chosen.size == vars.length then break
  return chosen

/-- An element that has to be the array `v`, because of an equation between a term and what the array
was written into: the array and the index. -/
def written (c : Counter) (v : Nat) (value : Val) : Option (Nat × Nat) :=
  let g := c.graph
  let isTerm (t : Nat) : Bool := t < c.size && c.isKnown t
  let rec reaches (w : Nat) : Nat → Nat → Bool
    | 0, _ => false
    | n + 1, t => t == w || match g.nodes[t]! with
      | ⟨.write, a :: _⟩ => reaches w n a
      | _ => false
  g.uses.writes.findSome? fun w => match g.nodes[w]! with
    | ⟨.write, [_, i, e]⟩ =>
      if e != v || !isTerm i then none
      else c.marks.findSome? fun q =>
        if !c.doms[q]!.itv.isTrue then none
        else match g.nodes[q]! with
          | ⟨.eq, [x, y]⟩ => [(x, y), (y, x)].findSome? fun (x, y) => do
            if !isTerm y || !(g.sorts[y]! matches some (.array ..)) then none
            if !reaches w maxPieces x then none
            let element ← (← g.value y).read (← g.value i)
            if element == value then some (y, i) else none
          | _ => none
    | _ => none

/-- A term for an array `v` with this value if it is `exact`, and otherwise only with its elements
where the counterexample looks. Other elements would bring in numbers that mean nothing. -/
partial def arrayTerm (c : Counter) (v : Nat) (value : Val) (exact : Bool) :
    GraphM (Option Nat) := do
  let g := c.graph
  if let some (a, i) := c.written v value then return some (← Graph.add ⟨.read, [a, i]⟩)
  -- The indices that the counterexample looks at, each with the node that has the element.
  let looks := c.marks.toList.filterMap fun r => match g.nodes[r]! with
    | ⟨.read, [a, i]⟩ =>
      if c.values[a]! == some value || g.value a == some value then
        (c.values[i]! <|> g.value i).map fun x => (x, i, r)
      else none
    | _ => none
  -- The array to start with has the same elements elsewhere, if there is one.
  let differences (x : Val) : List Val :=
    let indices := looks.map (·.1) ++
      if exact && x.base == value.base then (x.entries ++ value.entries).map (·.1) else []
    (indices.filter fun i => x.read i != value.read i).eraseDups
  let arrays := g.ground.toList.filterMap fun t =>
    if t < c.size && g.sorts[t]! == some value.srt then
      (g.value t).map fun x => (t, if !exact || x.base == value.base then 0 else 1, differences x)
    else none
  let better (a b : Nat × Nat × List Val) : Bool :=
    a.2.1 < b.2.1 || a.2.1 == b.2.1 && a.2.2.length < b.2.2.length
  let best := arrays.foldl (init := none) fun best a => if best.all (better a) then some a else best
  let (start, _, indices) ← match best with
    | some b => pure b
    | none => pure (← Graph.anyOf value.srt, 1, (looks.map (·.1)).eraseDups)
  if indices.length > maxPieces then return none
  let mut term := start
  for i in indices do
    let some x := value.read i | return none
    let look := looks.find? (·.1 == i)
    let index ← match look with
      | some (_, j, _) => if j < c.size then pure (some j) else Graph.nodeOf i
      | none => Graph.nodeOf i
    let element ← match look.bind fun (_, _, r) => c.anyWith r x, x with
      | some t, _ => pure (some t)
      | none, .array .. | none, .updated .. => match look with
        | some (_, _, r) => c.arrayTerm r x exact
        | none => Graph.nodeOf x
      | none, _ => Graph.nodeOf x
    let (some index, some element) := (index, element) | return none
    term ← Graph.add ⟨.write, [term, index, element]⟩
  return some term

/-- A term for a set with this value if it is `exact`, and otherwise only with its elements where the
counterexample looks. -/
def setTerm (c : Counter) (value : Val) (exact : Bool) : GraphM (Option Nat) := do
  let g := c.graph
  let .set s := value.srt | return none
  let looks := c.marks.toList.filterMap fun r => match g.nodes[r]! with
    | ⟨.member, [a, i]⟩ =>
      if c.values[a]! == some value || g.value a == some value then
        (c.values[i]! <|> g.value i).map fun x => (x, i)
      else none
    | _ => none
  let has (x i : Val) : Bool := x.contents.read i == some (.bool true)
  let listed (x : Val) : List Val := if exact then x.contents.entries.map (·.1) else []
  -- The set to start with is the one that differs least.
  let mut (start, rest) := (none, (looks.map (·.1) ++ listed value).filter (has value) |>.eraseDups)
  for t in g.ground do
    if t < c.size && g.sorts[t]! == some (.set s) then
      if let some x := g.value t then
        let differences := (looks.map (·.1) ++ listed value ++ listed x).filter fun i =>
          has x i != has value i
        let differences := differences.eraseDups
        if differences.length < rest.length || start.isNone && differences.length == rest.length then
          (start, rest) := (some t, differences)
  if rest.length > maxPieces then return none
  let mut term := start
  for i in rest do
    let known := (looks.find? (·.1 == i)).map (·.2)
    let index ← match known.filter (· < c.size), ← Graph.nodeOf i with
      | some j, _ | none, some j => pure j
      -- No term has this element, so any other one is as good.
      | none, none => Graph.anyOf s
    let one ← Graph.add ⟨.singleton, [index]⟩
    term ← match term with
      | none => pure (some one)
      | some t => some <$> Graph.add ⟨.setOp (if has value i then .union else .minus), [t, one]⟩
  match term with
  | some t => return some t
  | none => some <$> Graph.add ⟨.emptySet s, []⟩

end Counter

/-- Terms for the variables `vars` of a quantifier, given a counterexample: those that say where
the values are from, or if `exact`, terms with exactly these values. Adds what they need to the
graph in which the instance is. Some terms are chosen already. -/
def Counter.terms (c : Counter) (vars : List Nat) (exact : Bool) (chosen : Std.HashMap Nat Nat) :
    GraphM (Option (List Nat)) := do
  let sorts := c.graph.sorts
  let mut done := if exact then {} else chosen
  let isInt (v : Nat) : Bool := c.graph.sorts[v]! == some .int
  let isReal (v : Nat) : Bool := c.graph.sorts[v]! == some .real
  let numbers := vars.filter fun v => isInt v || isReal v
  let split (facts : List Fact) : List Fact × List Fact := (facts.map c.round).partitionMap id
  let (rounded, reals) := split c.realFacts
  let simple := (c.facts ++ rounded).foldl (init := ([], 1, [])) fun (facts, modulus, fixed) f =>
    let (f, modulus, more) := c.simplify (vars.filter isInt) f modulus
    (f :: facts, modulus, more ++ fixed)
  let (facts, modulus, fixed) := simple
  let reals := reals.map (c.simplifyReal numbers)
  let applied := c.marks.toList.filter fun i =>
    !c.isKnown i && c.graph.nodes[i]!.op.isFunction
  let fixed := (reals.flatMap (·.2) ++ fixed ++ applied).flatMap (c.variablesOf numbers)
  -- Real variables come first. That can leave facts about integers.
  let (solutions, others) := c.eliminateReal
    (vars.filter fun v => isReal v && !exact && !done.contains v && !fixed.contains v)
    (reals.map (·.1))
  let (rounded, mixed) := split others
  let facts := rounded ++ facts
  let mut left := []
  for v in vars do
    if done.contains v || solutions.any (·.var == v) then continue
    let isLeft := isInt v && !exact && !fixed.contains v && modulus.natAbs ≤ 4294967295
    if isLeft then left := v :: left
    else
      let t ← match c.values.getD v none with
        | some value =>
          let search := !(sorts[v]! matches some .bool) && !(numbers.contains v && !exact)
          match c.argument v <|> (if search then c.anyWith v value else none) with
          | some t => pure t
          | none =>
            let found ← match value with
              | .array .. | .updated .. => c.arrayTerm v value exact
              | .set _ => c.setTerm value exact
              | _ => pure none
            if let some t := found then pure t
            else
              let some t ← Graph.nodeOf value | return none
              pure t
        | none =>
          -- The value does not matter here, but a function can have others elsewhere.
          let some s := sorts[v]! | return none
          -- No new term, since that could make the sort larger.
          match c.arguments v with
          | t :: _ => pure t
          | [] => match c.graph.ground.find? fun t => t < c.size && sorts[t]! == some s with
            | some t => pure t
            | none => Graph.anyOf s
      done := done.insert v t
  -- Those that keep their values are constants for the others.
  let known := done
  let settle (x : Linear) : Linear :=
    x.terms.foldl (init := { const := x.const }) fun x (t, k) =>
      if known.contains t then x.add { const := k * c.numberAt t }
      else x.add ((Linear.term t).scale k)
  let mut facts := facts.map fun f => { f with sum := settle f.sum }
  -- An integer is at most a real number if it is at most that number rounded down. The rounded
  -- number is a new term, which gets the next index in the counterexample.
  let mut c := { c with values :=
    c.values ++ Array.replicate (c.graph.nodes.size - c.values.size) none }
  if !left.isEmpty then
    for f in mixed do
      let (ints, reals) := f.sum.terms.partition fun (t, _) =>
        (sorts[t]!).any Srt.isNumber && !done.contains t
      if ints.isEmpty then continue
      -- `ints + rest > 0` says that `-ints ≤ -⌊-rest⌋ - 1`.
      let sign : Int := if f.strict then -1 else 1
      let rest := (⟨f.sum.const, reals⟩ : Linear).scale sign
      let t ← Graph.add ⟨.floor, [← Graph.addQuotient rest.const
        (rest.terms.map fun (t, k) => (done.getD t t, k)) 1]⟩
      let i := c.values.size
      done := done.insert i t
      let ints : Linear := { const := if f.strict then -1 else 0, terms := ints }
      let fact : Fact := { equal := f.equal, sum := ints.add ((Linear.term i).scale sign) }
      facts := fact :: facts
      c := { c with values := c.values.push (some (.int (c.realOf rest).floor)) }
  for s in (c.eliminate left facts modulus).reverse do
    let mut sum : Linear := { const := s.sum.const }
    for (t, k) in s.sum.terms do sum := sum.add ((Linear.term (done.getD t t)).scale k)
    let t ← Graph.addLinear sum
    let t ← if s.divisor == (1 : Int) then pure t else Graph.add ⟨.div s.divisor, [t]⟩
    done := done.insert s.var t
  for s in solutions.reverse do
    let terms := s.sum.terms.map fun (t, k) => (done.getD t t, k)
    done := done.insert s.var (← Graph.addQuotient s.sum.const terms s.divisor)
  return vars.mapM (done[·]?)

end Eremos.Cover
