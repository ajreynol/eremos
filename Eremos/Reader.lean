import Init.Internal.Order.MonadTail
import Std.Data.HashMap
import Std.Data.TreeMap
import Eremos.Problem
import Eremos.Sexp

/-!
# Reading terms

Turns s-expressions into nodes. Equal nodes are stored once, and a `let` binds a
name to a node, so sharing in the input is kept.

**This file is trusted.** The theorems say that Eremos answers correctly for the
`Problem` it is given. That this is the problem in the input is up to the code
below, which is tested and not proven.

Operators that `Op` does not have are expressed through the ones it has:
`a < b` becomes `¬ (b ≤ a)`, for example. An operator or a sort that Eremos does
not know is `Failure.unsupported`, which leads to the answer `unknown`.
-/

namespace Eremos

inductive Failure where
  /-- The input is not SMT-LIB. -/
  | malformed (message : String)
  /-- The input may be SMT-LIB, but Eremos does not handle it. -/
  | unsupported (message : String)

/-- What a name or an argument stands for. Regular expressions are not terms, but parts of the
operators on strings. -/
inductive Item where
  | term (node : Nat)
  | regex (r : Regex)
deriving Inhabited

/-- What a name means outside of any `let`. -/
inductive Global where
  | const (srt : Srt)
  /-- A declared function with at least one parameter. -/
  | declared (params : List Srt) (result : Srt)
  /-- A defined constant or a term with a `:named` attribute. -/
  | term (node : Nat)
  /-- A defined regular expression. -/
  | regex (r : Regex)
  /-- A defined function with parameters. `Builder.scopes` has at the index `scope` what the names
  in its body stand for, which later declarations do not change. -/
  | function (params : List (String × Srt)) (result : Srt) (body : Sexp) (scope : Nat)
  /-- The constructor with index `c` of a datatype, which has so many fields. -/
  | constructor (d : Datatype) (c arity : Nat)
  | selector (d : Datatype) (c field : Nat)

/-- What the names stand for that `let`, a quantifier or a definition binds. -/
structure Locals where
  names : Std.TreeMap String Item := {}
  /-- How many variables the quantifiers around a term bind. -/
  depth : Nat := 0

/-- What all names stand for at some place in a script. -/
structure Names where
  globals : Std.TreeMap String Global := {}
  sortNames : Std.TreeMap String Srt := {}

structure Builder where
  nodes : Array Node := #[]
  sorts : Array Srt := #[]
  /-- The index of every node. -/
  index : Std.HashMap Node Nat := {}
  globals : Std.TreeMap String Global := {}
  /-- The declared and defined sorts, whose names are independent of those of terms. -/
  sortNames : Std.TreeMap String Srt := {}
  /-- How many fields the declaration of each datatype has, with those of the datatypes of
  other blocks inside. -/
  datatypeSizes : Std.HashMap String Nat := {}
  /-- How many sorts have been declared, including those that `pop` has removed. -/
  declaredSorts : Nat := 0
  /-- The patterns of quantifiers, as in `Problem`. -/
  patterns : Array (Nat × List Nat) := #[]
  /-- Results of calls to defined functions, keyed by name, arguments and depth.
  Quantifiers in the body bind variables from that depth on. Valid for the current `globals`. -/
  calls : Std.HashMap (String × List Nat × Nat) Nat := {}
  /-- What names stood for where each function with parameters was defined. -/
  scopes : Array Names := #[]
  /-- If the body of a definition is read only to check it: the sorts of the nodes that names can
  stand for. This builder does not have these nodes, so that nothing has to be copied. Functions
  that the body calls are not expanded, because their bodies have been checked. -/
  checking : Option (Array Srt) := none
  /-- Whether `1` is a real number, as in a logic that has no integers. -/
  realNumerals : Bool := false

abbrev ReadM := StateT Builder (Except Failure)

namespace Reader

def malformed (message : String) : ReadM α := throw (.malformed message)
def unsupported (message : String) : ReadM α := throw (.unsupported message)

/-! ## Building nodes -/

/-- The index of a node, which is added if it is new. `name` is for an error message. -/
def mk (op : Op) (args : List Nat) (name : String) : ReadM Nat := do
  let b ← get
  if let some i := b.index[(⟨op, args⟩ : Node)]? then return i
  match (args.mapM (b.sorts[·]?)).bind op.sort with
  | none => malformed s!"the arguments of {name} have the wrong sorts"
  | some s =>
    modifyGet fun b =>
      let i := b.nodes.size
      (i, { b with
        nodes := b.nodes.push ⟨op, args⟩, sorts := b.sorts.push s
        index := b.index.insert ⟨op, args⟩ i })

def mkInt (n : Int) : ReadM Nat := mk (.int n) [] "a numeral"
def mkReal (q : Rat) : ReadM Nat := mk (.real q) [] "a decimal"
def mkNot (a : Nat) (name : String) : ReadM Nat := mk .not [a] name

/-- The integer that a node is, if it is a literal. -/
def literal? (a : Nat) : ReadM (Option Int) := do
  match (← get).nodes[a]? with
  | some ⟨.int n, _⟩ => return some n
  | _ => return none

/-- The number that a node is, if it is a literal for a real number. -/
def realLiteral? (a : Nat) : ReadM (Option Rat) := do
  match (← get).nodes[a]? with
  | some ⟨.real q, _⟩ => return some q
  | _ => return none

def isReal (a : Nat) : ReadM Bool := return (← get).sorts[a]? == some .real

/-- An integer as a real number. -/
def mkToReal (a : Nat) (name : String) : ReadM Nat := do
  if ← isReal a then return a
  if let some n ← literal? a then mkReal n else mk .toReal [a] name

/-- If some of the arguments are real numbers, then integers among them stand for real ones. -/
def mixed (args : List Nat) (name : String) : ReadM (List Nat) := do
  let sorts := (← get).sorts
  if args.any (sorts[·]? == some .real) && args.any (sorts[·]? == some .int) then
    args.mapM fun a => if sorts[a]? == some .int then mkToReal a name else return a
  else return args

/-- An operator that integers and real numbers have, applied to two arguments of one sort. -/
def mkNumeric (int real : Op) (name : String) (a b : Nat) : ReadM Nat := do
  mk (if ← isReal a then real else int) [a, b] name

def mkAdd (name : String) := mkNumeric .add .realAdd name
def mkMul (name : String) := mkNumeric .mul .realMul name
def mkLe (name : String) := mkNumeric .le .realLe name

/-- SMT-LIB has no negative literals, so `(- 5)` is read as one. -/
def mkNeg (a : Nat) : ReadM Nat := do
  if let some n ← literal? a then mkInt (-n)
  else if let some q ← realLiteral? a then mkReal (-q)
  else mkMul "-" (← if ← isReal a then mkReal (-1) else mkInt (-1)) a

def mkSub (a b : Nat) : ReadM Nat := do mkAdd "-" a (← mkNeg b)

def mkLt (a b : Nat) (name : String) : ReadM Nat := do mkNot (← mkLe name b a) name

/-- Division of real numbers. By a literal other than `0`, it is a product, and SMT-LIB writes
fractions as quotients of literals. -/
def mkRatio (name : String) (a b : Nat) : ReadM Nat := do
  match ← realLiteral? a, ← realLiteral? b with
  | some x, some y => if y = 0 then mk .realDiv [a, b] name else mkReal (x / y)
  | none, some y => if y = 0 then mk .realDiv [a, b] name else mkMul name (← mkReal y⁻¹) a
  | _, none => mk .realDiv [a, b] name

/-- `div` and `mod`, which have operators of their own for a literal other than `0`. -/
def mkDivMod (byLiteral : Int → Op) (byTerm : Op) (name : String) (a b : Nat) : ReadM Nat := do
  match ← literal? b with
  | some k => if k = 0 then mk byTerm [a, b] name else mk (byLiteral k) [a] name
  | none => mk byTerm [a, b] name

/-- Combine terms from the left: `f (f a b) c`. -/
def leftAssoc (f : Nat → Nat → ReadM Nat) : List Nat → ReadM Nat
  | [] => malformed "an operator has no arguments"
  | a :: as => as.foldlM f a

def conjunction (as : List Nat) : ReadM Nat :=
  if as.isEmpty then mk (.bool true) [] "true" else leftAssoc (fun a b => mk .and [a, b] "and") as

/-- `f a b ∧ f b c ∧ …` -/
def chain (f : Nat → Nat → ReadM Nat) (as : List Nat) : ReadM Nat := do
  conjunction (← (as.zip as.tail).mapM fun (a, b) => f a b)

/-! ### Bit-vectors

SMT-LIB defines most operators on bit-vectors as abbreviations of a few others. They are
read as what they abbreviate. -/

/-- The width of a bit-vector. -/
def widthOf (a : Nat) (name : String) : ReadM Nat := do
  match (← get).sorts[a]? with
  | some (.word w) => return w
  | _ => malformed s!"the arguments of {name} have the wrong sorts"

/-- The widest bit-vectors that are read. Wider ones could need more memory than there
is, for a script of a few characters. -/
def maxWidth : Nat := 1000000

def checkWidth (w : Nat) : ReadM Unit := do
  if w = 0 then malformed "a bit-vector of width 0"
  if w > maxWidth then unsupported s!"a bit-vector of width {w}"

def mkWord (w n : Nat) : ReadM Nat := do
  checkWidth w
  mk (.word w n) [] "a bit-vector"

def mkUnary (f : WordUnary) (name : String) (a : Nat) : ReadM Nat := do
  mk (.wordUnary f (← widthOf a name)) [a] name

def mkBinary (f : WordBinary) (name : String) (a b : Nat) : ReadM Nat := do
  mk (.wordBinary f (← widthOf a name)) [a, b] name

/-- `a ≤ b` without signs: not `b < a`. -/
def mkWordLe (name : String) (a b : Nat) : ReadM Nat := do
  mkNot (← mk .wordLt [b, a] name) name

/-- The highest bit, as a bit-vector of width 1. -/
def mkSign (name : String) (a : Nat) : ReadM Nat := do
  let w ← widthOf a name
  mk (.extract (w - 1) (w - 1)) [a] name

/-- Whether a bit-vector is negative as a number with a sign. -/
def mkNegative (name : String) (a : Nat) : ReadM Nat := do
  mk .eq [← mkSign name a, ← mkWord 1 1] name

/-- `a < b` with signs: `a` is negative and `b` is not, or the signs are equal and
`a < b` without them. -/
def mkSignedLt (name : String) (a b : Nat) : ReadM Nat := do
  let low ← mk .wordLt [a, b] name
  let (s, t) := (← mkSign name a, ← mkSign name b)
  let first ← mk .and [← mkNegative name a, ← mk .eq [t, ← mkWord 1 0] name] name
  mk .or [first, ← mk .and [← mk .eq [s, t] name, low] name] name

def mkSignedLe (name : String) (a b : Nat) : ReadM Nat := do
  mkNot (← mkSignedLt name b a) name

/-- The absolute value, without a sign. -/
def mkMagnitude (name : String) (a : Nat) : ReadM Nat := do
  mk .ite [← mkNegative name a, ← mkUnary .neg name a, a] name

/-- Shift, and fill with the highest bit. -/
def mkArithmeticShift (name : String) (a b : Nat) : ReadM Nat := do
  let negative ← mkNegative name a
  let filled ← mkUnary .not name (← mkBinary .lshr name (← mkUnary .not name a) b)
  mk .ite [negative, filled, ← mkBinary .lshr name a b] name

/-- The quotient has a sign if the signs of the arguments differ. -/
def mkSignedDiv (name : String) (a b : Nat) : ReadM Nat := do
  let q ← mkBinary .udiv name (← mkMagnitude name a) (← mkMagnitude name b)
  let same ← mk .eq [← mkNegative name a, ← mkNegative name b] name
  mk .ite [same, q, ← mkUnary .neg name q] name

/-- The remainder has the sign of `a`. -/
def mkSignedRem (name : String) (a b : Nat) : ReadM Nat := do
  let m ← mkBinary .urem name (← mkMagnitude name a) (← mkMagnitude name b)
  mk .ite [← mkNegative name a, ← mkUnary .neg name m, m] name

/-- The remainder has the sign of `b`. -/
def mkSignedMod (name : String) (a b : Nat) : ReadM Nat := do
  let m ← mkBinary .urem name (← mkMagnitude name a) (← mkMagnitude name b)
  let minus ← mkUnary .neg name m
  let (s, t) := (← mkNegative name a, ← mkNegative name b)
  let divides ← mk .eq [m, ← mkWord (← widthOf a name) 0] name
  let differ ← mk .ite [s, ← mkBinary .add name minus b, ← mkBinary .add name m b] name
  let same ← mk .ite [s, minus, m] name
  mk .ite [divides, m, ← mk .ite [← mk .eq [s, t] name, same, differ] name] name

/-- Repeat a bit-vector `n + 1` times. -/
def mkRepeat (name : String) (a : Nat) : Nat → ReadM Nat
  | 0 => return a
  | n + 1 => do
    let rest ← mkRepeat name a n
    mk (.concat (← widthOf rest name)) [a, rest] name

/-- The low `k` bits moved above the others. -/
def mkRotate (name : String) (a k : Nat) : ReadM Nat := do
  let w ← widthOf a name
  if k = 0 then return a
  let (low, high) := (← mk (.extract (k - 1) 0) [a] name, ← mk (.extract (w - 1) k) [a] name)
  mk (.concat (w - k)) [low, high] name

/-! ### Strings -/

/-- The value of a node, if it is a literal that operators on strings can have as an argument. -/
def simpleLiteral? (a : Nat) : ReadM (Option Val) := do
  match (← get).nodes[a]? with
  | some ⟨.int n, _⟩ => return some (.int n)
  | some ⟨.text (.literal s), _⟩ => return some (.text s)
  | _ => return none

def mkText (s : Text) : ReadM Nat := do
  unless s.valid do malformed "a character that SMT-LIB does not have"
  mk (.text (.literal s)) [] "a string"

/-- An operator on strings. If the arguments are literals, then so is the result. -/
def mkTextOp (f : TextOp) (name : String) (args : List Nat) : ReadM Nat := do
  if let some vs := (← args.mapM simpleLiteral?).mapM id then
    match f.eval vs with
    | some (.text s) => return ← mkText s
    | some (.int n) => return ← mkInt n
    | some (.bool b) => return ← mk (.bool b) [] name
    | _ => pure ()
  mk (.text f) args name

/-- `s` is what `t` starts with. -/
def mkPrefix (name : String) (s t : Nat) : ReadM Nat := do
  mk .eq [s, ← mkTextOp .substr name [t, ← mkInt 0, ← mkTextOp .length name [s]]] name

def mkSuffix (name : String) (s t : Nat) : ReadM Nat := do
  let n ← mkTextOp .length name [s]
  let i ← mkSub (← mkTextOp .length name [t]) n
  mk .eq [s, ← mkTextOp .substr name [t, i, n]] name

/-- The expression for the characters from the only one of `s` to that of `t`. -/
def mkRange (s t : Text) : Regex :=
  match s, t with
  | [c], [d] => .range c d
  | _, _ => .none

/-- The operators on strings and regular expressions, whose names are also free in other scripts. -/
def textOperators : List (String × Nat × Option Nat) :=
  [("str.++", 1, none), ("str.len", 1, some 1), ("str.<", 2, none), ("str.<=", 2, none),
    ("str.at", 2, some 2), ("str.substr", 3, some 3), ("str.prefixof", 2, some 2),
    ("str.suffixof", 2, some 2), ("str.contains", 2, some 2), ("str.indexof", 3, some 3),
    ("str.replace", 3, some 3), ("str.replace_all", 3, some 3), ("str.is_digit", 1, some 1),
    ("str.to_code", 1, some 1), ("str.from_code", 1, some 1), ("str.to_int", 1, some 1),
    ("str.from_int", 1, some 1), ("str.to_re", 1, some 1), ("str.in_re", 2, some 2),
    ("str.replace_re", 3, some 3), ("str.replace_re_all", 3, some 3),
    ("str.indexof_re", 3, some 3), ("re.++", 1, none),
    ("re.union", 1, none), ("re.inter", 1, none), ("re.diff", 2, none), ("re.*", 1, some 1),
    ("re.+", 1, some 1), ("re.opt", 1, some 1), ("re.comp", 1, some 1), ("re.range", 2, some 2)]

/-- The regular expressions that have a name. -/
def textConstant? : String → Option Regex
  | "re.none" => some .none
  | "re.all" => some .all
  | "re.allchar" => some .char
  | _ => none

/-- Apply an operator to arguments of which some can be regular expressions. -/
def applyTextOperator (op : String) (args : List Item) : ReadM Item := do
  let term (i : ReadM Nat) : ReadM Item := return .term (← i)
  let regexes : Option (List Regex) := args.mapM fun
    | .regex r => some r
    | .term _ => none
  let terms : Option (List Nat) := args.mapM fun
    | .term i => some i
    | .regex _ => none
  let left (f : Regex → Regex → Regex) : List Regex → ReadM Item
    | [] => malformed s!"{op} has no arguments"
    | r :: rs => return .regex (rs.foldl f r)
  match op, args, terms, regexes with
  | "str.++", _, some as, _ => term (leftAssoc (fun a b => mkTextOp .append op [a, b]) as)
  | "str.len", _, some as, _ => term (mkTextOp .length op as)
  | "str.<", _, some as, _ => term (chain (fun a b => mkTextOp .less op [a, b]) as)
  | "str.<=", _, some as, _ => term (chain (fun a b => do
      mk .or [← mk .eq [a, b] op, ← mkTextOp .less op [a, b]] op) as)
  | "str.at", _, some as, _ => term do mkTextOp .substr op (as ++ [← mkInt 1])
  | "str.substr", _, some as, _ => term (mkTextOp .substr op as)
  | "str.prefixof", _, some [a, b], _ => term (mkPrefix op a b)
  | "str.suffixof", _, some [a, b], _ => term (mkSuffix op a b)
  | "str.contains", _, some as, _ => term (mkTextOp .contains op as)
  | "str.indexof", _, some as, _ => term (mkTextOp .indexOf op as)
  | "str.replace", _, some as, _ => term (mkTextOp .replace op as)
  | "str.replace_all", _, some as, _ => term (mkTextOp .replaceAll op as)
  | "str.is_digit", _, some as, _ => term do
    let c ← mkTextOp .toCode op as
    mk .and [← mkLe op (← mkInt 48) c, ← mkLe op c (← mkInt 57)] op
  | "str.to_code", _, some as, _ => term (mkTextOp .toCode op as)
  | "str.from_code", _, some as, _ => term (mkTextOp .ofCode op as)
  | "str.to_int", _, some as, _ => term (mkTextOp .toInt op as)
  | "str.from_int", _, some as, _ => term (mkTextOp .ofInt op as)
  | "str.to_re", _, some [a], _ => match ← simpleLiteral? a with
    | some (.text s) => return .regex (.text s)
    | _ => constantOnly a
  | "re.range", _, some [a, b], _ => match ← simpleLiteral? a, ← simpleLiteral? b with
    | some (.text s), some (.text t) => return .regex (mkRange s t)
    | some (.text _), _ => constantOnly b
    | _, _ => constantOnly a
  | "str.in_re", [.term a, .regex r], _, _ => term (mkTextOp (.member r) op [a])
  | "str.indexof_re", [.term a, .regex r, .term i], _, _ => term (mkTextOp (.indexIn r) op [a, i])
  | "str.replace_re", [.term a, .regex r, .term b], _, _ => term (mkTextOp (.replaceIn r) op [a, b])
  | "str.replace_re_all", [.term a, .regex r, .term b], _, _ =>
    term (mkTextOp (.replaceAllIn r) op [a, b])
  | "re.++", _, _, some rs => left .append rs
  | "re.union", _, _, some rs => left .union rs
  | "re.inter", _, _, some rs => left .inter rs
  | "re.diff", _, _, some rs => left (fun r s => .inter r (.comp s)) rs
  | "re.*", _, _, some [r] => return .regex (.star r)
  | "re.+", _, _, some [r] => return .regex (.append r (.star r))
  | "re.opt", _, _, some [r] => return .regex (.union r (.text []))
  | "re.comp", _, _, some [r] => return .regex (.comp r)
  | "=", _, _, some rs => term (chainOf (fun r s => mkSame r s) rs)
  | "distinct", [.regex r, .regex s], _, _ => term do mkNot (← mkSame r s) op
  | "distinct", _, _, some _ | "ite", _, _, _ => unsupported s!"{op} with regular expressions"
  | _, _, _, _ => malformed s!"the arguments of {op} have the wrong sorts"
where
  constantOnly (a : Nat) : ReadM Item := do
    if (← get).sorts[a]? != some .string then malformed s!"the arguments of {op} have the wrong sorts"
    unsupported "a regular expression that depends on a term"
  mkSame (r s : Regex) : ReadM Nat :=
    if r = s then mk (.bool true) [] op else mk (.text (.same r s)) [] op
  chainOf (f : Regex → Regex → ReadM Nat) (rs : List Regex) : ReadM Nat := do
    conjunction (← (rs.zip rs.tail).mapM fun (r, s) => f r s)

/-- Apply an operator with indices, such as `(_ extract 7 0)`, to one argument. -/
def applyIndexed (name : String) (indices : List Nat) (a : Nat) : ReadM Nat := do
  match name, indices with
  | "divisible", [n] =>
    if n = 0 then malformed "divisible by 0"
    mk .eq [← mk (.mod n) [a] name, ← mkInt 0] name
  | "extract", [h, l] => mk (.extract h l) [a] name
  | "zero_extend", [k] =>
    checkWidth (k + (← widthOf a name))
    mk (.zeroExtend k) [a] name
  | "sign_extend", [k] =>
    let w ← widthOf a name
    checkWidth (k + w)
    mk (.signExtend w k) [a] name
  | "repeat", [k] =>
    checkWidth (k * (← widthOf a name))
    mkRepeat name a (k - 1)
  | "rotate_left", [k] =>
    let w ← widthOf a name
    mkRotate name a ((w - k % w) % w)
  | "rotate_right", [k] => mkRotate name a (k % (← widthOf a name))
  | "int_to_bv", [w] | "int2bv", [w] =>
    checkWidth w
    mk (.intToWord w) [a] name
  | _, _ => unsupported s!"the operator {name} with {indices.length} indices"

/-! ### Operators -/

/-- Say for each pair of terms whether they are distinct. -/
def mkDistinct (as : List Nat) : ReadM Nat := do
  let rec go : List Nat → ReadM (List Nat)
    | [] => return []
    | a :: as => do
      let here ← as.mapM fun b => do mkNot (← mk .eq [a, b] "distinct") "distinct"
      return here ++ (← go as)
  conjunction (← go as)

/-- From this number of terms on, `distinct` can be one node. -/
def manyTerms : Nat := 10

/-- Say with one node whether terms are distinct, because a problem can have thousands of names that are.
That is for terms of a declared sort and for many numbers. For other sorts, the search needs the equations. -/
def mkAllDistinct (as : List Nat) : ReadM Nat := do
  let isWhole := match (← get).sorts[as.headD 0]? with
    | some (.declared _) => true
    | some .int | some .real => as.length ≥ manyTerms
    | _ => false
  if isWhole then mk .distinct as "distinct" else mkDistinct as

/-- The operators, each with the least and the greatest number of arguments. -/
def operators : List (String × Nat × Option Nat) :=
  [("not", 1, some 1), ("=>", 2, none), ("and", 1, none), ("or", 1, none), ("xor", 2, none),
    ("=", 2, none), ("distinct", 2, none), ("ite", 3, some 3), ("+", 2, none), ("-", 1, none),
    ("*", 2, none), ("div", 2, none), ("mod", 2, some 2), ("abs", 1, some 1), ("<=", 2, none),
    ("<", 2, none), (">=", 2, none), (">", 2, none)]

/-- The operators on bit-vectors. A script that does not use bit-vectors may give these
names another meaning. -/
def wordOperators : List (String × Nat × Option Nat) :=
  [("concat", 2, none), ("bvnot", 1, some 1), ("bvneg", 1, some 1), ("bvand", 2, none),
    ("bvor", 2, none), ("bvxor", 2, none), ("bvadd", 2, none), ("bvmul", 2, none),
    ("bvnand", 2, some 2), ("bvnor", 2, some 2), ("bvxnor", 2, some 2), ("bvcomp", 2, some 2),
    ("bvsub", 2, some 2), ("bvudiv", 2, some 2), ("bvurem", 2, some 2), ("bvsdiv", 2, some 2),
    ("bvsrem", 2, some 2), ("bvsmod", 2, some 2), ("bvshl", 2, some 2), ("bvlshr", 2, some 2),
    ("bvashr", 2, some 2), ("bvult", 2, some 2), ("bvule", 2, some 2), ("bvugt", 2, some 2),
    ("bvuge", 2, some 2), ("bvslt", 2, some 2), ("bvsle", 2, some 2), ("bvsgt", 2, some 2),
    ("bvsge", 2, some 2), ("ubv_to_int", 1, some 1), ("sbv_to_int", 1, some 1)]

/-- The operators on real numbers, whose names are also free in other scripts. -/
def realOperators : List (String × Nat × Option Nat) :=
  [("/", 2, none), ("to_real", 1, some 1), ("to_int", 1, some 1), ("is_int", 1, some 1)]

/-- The operators on arrays, whose names are also free in other scripts. -/
def arrayOperators : List (String × Nat × Option Nat) :=
  [("select", 2, some 2), ("store", 3, some 3)]

/-- The operators on finite sets, whose names are also free in other scripts. SMT-LIB has no such
theory. These are the names and the sorts that cvc5 has. -/
def setOperators : List (String × Nat × Option Nat) :=
  [("set.singleton", 1, some 1), ("set.union", 2, none), ("set.inter", 2, none), ("set.minus", 2, none),
    ("set.member", 2, some 2), ("set.subset", 2, some 2), ("set.insert", 2, none),
    ("set.is_empty", 1, some 1), ("set.is_singleton", 1, some 1)]

/-- The sort of the elements of a set. -/
def elementsOf (a : Nat) (name : String) : ReadM Srt := do
  match (← get).sorts[a]? with
  | some (.set s) => return s
  | _ => malformed s!"the arguments of {name} have the wrong sorts"

/-- Names that belong to SMT-LIB's core and integers, and cannot be declared. -/
def isTheorySymbol (s : String) : Bool :=
  s == "true" || s == "false" || operators.any (·.1 == s)

/-- Apply an operator to a number of arguments that `operators`, `realOperators`, `arrayOperators`,
`setOperators` or `wordOperators` allows. -/
def applyOperator (op : String) (args : List Nat) : ReadM Nat := do
  -- An index and an element of an array have nothing to do with each other.
  match op, ← if (arrayOperators ++ setOperators).any (·.1 == op) then pure args else mixed args op with
  | "not", [a] => mkNot a op
  | "=>", as =>
    match as.reverse with
    | [] => malformed "=> has no arguments"
    | last :: init => init.foldlM (fun r a => do mk .or [← mkNot a op, r] op) last
  | "and", [a] => mk .and [a, a] op
  | "and", as => leftAssoc (fun a b => mk .and [a, b] op) as
  | "or", [a] => mk .or [a, a] op
  | "or", as => leftAssoc (fun a b => mk .or [a, b] op) as
  | "xor", as => leftAssoc (fun a b => do
      -- The sorts must be `Bool`, which `=` does not check.
      let _ ← mk .and [a, b] op
      mkNot (← mk .eq [a, b] op) op) as
  | "=", as => chain (fun a b => mk .eq [a, b] op) as
  | "distinct", as => mkDistinct as
  | "ite", [c, a, b] => mk .ite [c, a, b] op
  | "+", as => leftAssoc (mkAdd op) as
  | "-", [a] => mkNeg a
  | "-", as => leftAssoc mkSub as
  | "*", as => leftAssoc (mkMul op) as
  | "div", as => leftAssoc (mkDivMod .div .quotient op) as
  | "mod", [a, b] => mkDivMod .mod .remainder op a b
  | "abs", [a] => do
    let positive ← mkLe op (← if ← isReal a then mkReal 0 else mkInt 0) a
    mk .ite [positive, a, ← mkNeg a] op
  | "/", as => do leftAssoc (mkRatio op) (← as.mapM (mkToReal · op))
  | "to_real", [a] => mkToReal a op
  | "to_int", [a] => mk .floor [a] op
  | "is_int", [a] => do mk .eq [← mk .toReal [← mk .floor [a] op] op, a] op
  | "<=", as => chain (mkLe op) as
  | "<", as => chain (fun a b => mkLt a b op) as
  | ">=", as => chain (fun a b => mkLe op b a) as
  | ">", as => chain (fun a b => mkLt b a op) as
  | "select", [a, i] => mk .read [a, i] op
  | "store", [a, i, e] => mk .write [a, i, e] op
  | "set.singleton", [a] => mk .singleton [a] op
  | "set.union", as => leftAssoc (fun a b => mk (.setOp .union) [a, b] op) as
  | "set.inter", as => leftAssoc (fun a b => mk (.setOp .inter) [a, b] op) as
  | "set.minus", as => leftAssoc (fun a b => mk (.setOp .minus) [a, b] op) as
  | "set.member", [x, a] => mk .member [a, x] op
  -- As in Logos, `a` is a subset of `b` if `a ∩ b` is `a`.
  | "set.subset", [a, b] => do mk .eq [← mk (.setOp .inter) [a, b] op, a] op
  | "set.insert", as =>
    match as.reverse with
    | [] => malformed "set.insert has no arguments"
    | last :: init => init.foldlM (fun a x => do mk (.setOp .union) [← mk .singleton [x] op, a] op) last
  | "set.is_empty", [a] => do mk .eq [a, ← mk (.emptySet (← elementsOf a op)) [] op] op
  | "set.is_singleton", [a] => do mk (.isSingleton (← elementsOf a op)) [a] op
  | "concat", as => leftAssoc (fun a b => do mk (.concat (← widthOf b op)) [a, b] op) as
  | "bvnot", [a] => mkUnary .not op a
  | "bvneg", [a] => mkUnary .neg op a
  | "bvand", as => leftAssoc (mkBinary .and op) as
  | "bvor", as => leftAssoc (mkBinary .or op) as
  | "bvxor", as => leftAssoc (mkBinary .xor op) as
  | "bvadd", as => leftAssoc (mkBinary .add op) as
  | "bvmul", as => leftAssoc (mkBinary .mul op) as
  | "bvnand", [a, b] => do mkUnary .not op (← mkBinary .and op a b)
  | "bvnor", [a, b] => do mkUnary .not op (← mkBinary .or op a b)
  | "bvxnor", [a, b] => do mkUnary .not op (← mkBinary .xor op a b)
  | "bvcomp", [a, b] => do
    let _ ← widthOf a op
    mk .ite [← mk .eq [a, b] op, ← mkWord 1 1, ← mkWord 1 0] op
  | "bvsub", [a, b] => do mkBinary .add op a (← mkUnary .neg op b)
  | "bvudiv", [a, b] => mkBinary .udiv op a b
  | "bvurem", [a, b] => mkBinary .urem op a b
  | "bvsdiv", [a, b] => mkSignedDiv op a b
  | "bvsrem", [a, b] => mkSignedRem op a b
  | "bvsmod", [a, b] => mkSignedMod op a b
  | "bvshl", [a, b] => mkBinary .shl op a b
  | "bvlshr", [a, b] => mkBinary .lshr op a b
  | "bvashr", [a, b] => mkArithmeticShift op a b
  | "bvult", [a, b] => mk .wordLt [a, b] op
  | "bvule", [a, b] => mkWordLe op a b
  | "bvugt", [a, b] => mk .wordLt [b, a] op
  | "bvuge", [a, b] => mkWordLe op b a
  | "bvslt", [a, b] => mkSignedLt op a b
  | "bvsle", [a, b] => mkSignedLe op a b
  | "bvsgt", [a, b] => mkSignedLt op b a
  | "bvsge", [a, b] => mkSignedLe op b a
  | "ubv_to_int", [a] => mk .wordToInt [a] op
  | "sbv_to_int", [a] => do
    let n ← mk .wordToInt [a] op
    let below ← mkSub n (← mkInt (2 ^ (← widthOf a op)))
    mk .ite [← mkNegative op a, below, n] op
  | _, _ => malformed s!"wrong number of arguments for {op}"

/-! ## Reading terms -/

/-- The most arrays in a sort. With `define-sort`, a short script can have a sort that contains
exponentially many. -/
def maxArrays : Nat := 1000

/-- What is left of a number after taking one away for each array or set in a sort. -/
def withoutArrays (n : Nat) : Srt → Nat
  | .array s t => match n with
    | 0 => 0
    | n + 1 => withoutArrays (withoutArrays n s) t
  | .set s => match n with
    | 0 => 0
    | n + 1 => withoutArrays n s
  | _ => n

def readSort : Sexp → ReadM Srt
  | .symbol "Bool" => return .bool
  | .symbol "Int" => return .int
  | .symbol "Real" => return .real
  | .symbol "String" => return .string
  | .symbol s => do
    match (← get).sortNames[s]? with
    | some srt => return srt
    | none => unsupported s!"the sort {s}"
  | .list [.reserved "_", .symbol "BitVec", .numeral w] => do
    checkWidth w
    return .word w
  | .list [.symbol "Array", s, t] => do
    let srt := .array (← readSort s) (← readSort t)
    if withoutArrays maxArrays srt == 0 then unsupported "a sort with too many arrays"
    return srt
  | .list [.symbol "Set", s] => do
    let srt := .set (← readSort s)
    if withoutArrays maxArrays srt == 0 then unsupported "a sort with too many sets"
    return srt
  | .list (_ :: _) => unsupported "a sort with arguments"
  | _ => malformed "expected a sort"

/-- What is left to do while reading a term. Finished terms wait on a separate
stack, so the depth of a term is bounded by memory only. -/
inductive Task where
  | read (t : Sexp) (locals : Locals)
  | operator (op : String) (arity : Nat)
  /-- Apply an operator on strings, or one on any sort to regular expressions. -/
  | textOperator (op : String) (arity : Nat)
  | indexed (op : String) (indices : List Nat)
  /-- Apply an operator that needs no translation. `name` is for an error message. -/
  | node (op : Op) (name : String) (arity : Nat)
  /-- Check the sort of a term. -/
  | sort (srt : Srt)
  | call (f : String) (params : List (String × Srt)) (result : Srt) (body : Sexp) (scope : Nat)
    (depth : Nat)
  /-- Bind variables from level `depth` on. The results are the body, and then the terms of
  each pattern. -/
  | quantify (exist : Bool) (depth : Nat) (sorts : List Srt) (patterns : List Nat)
  /-- Check the sort of a call's result and remember it. From here on, names stand for `names`. -/
  | return (f : String) (args : List Nat) (depth : Nat) (result : Srt) (names : Names)
  | bind (names : List String) (body : Sexp) (locals : Locals)
  | name (s : String)
  /-- Say whether terms are distinct, with one node if there can be one. -/
  | distinct (arity : Nat)

/-- Whether a name can be declared, defined or used for a `:named` term. -/
def checkFresh (s : String) : ReadM Unit := do
  -- Logos uses functions with such names for selectors of the wrong constructor and for
  -- division by `0`.
  if s.startsWith "@wrong_apply_sel_" || s == "@div_by_zero" || s == "@mod_by_zero" ||
      s == "@qdiv_by_zero" then
    unsupported s!"the reserved name {Sexp.quote s}"
  if isTheorySymbol s then malformed s!"{Sexp.quote s} is a symbol of the theory"
  if (← get).globals.contains s then malformed s!"{Sexp.quote s} is already declared"

def addGlobal (s : String) (g : Global) : ReadM Unit :=
  modify fun b => { b with globals := b.globals.insert s g }

/-- The name given by the attributes of a term, if any. -/
def readAttributes : List Sexp → ReadM (Option String)
  | [] => return none
  | .keyword ":named" :: .symbol s :: rest => do
    if (← readAttributes rest).isSome then malformed "a term has two names"
    return some s
  | .keyword ":named" :: _ => malformed ":named needs a symbol"
  | .keyword _ :: .keyword k :: rest => readAttributes (.keyword k :: rest)
  | .keyword _ :: _ :: rest => readAttributes rest
  | [.keyword _] => return none
  | _ => malformed "expected an attribute"

/-- The bindings of a `let`. -/
def readBindings (bindings : List Sexp) : ReadM (List (String × Sexp)) := do
  let bindings ← bindings.mapM fun
    | .list [.symbol x, t] => return (x, t)
    | _ => malformed "expected a binding in let"
  if bindings.isEmpty then malformed "a let binds nothing"
  checkDuplicates (bindings.map (·.1))
  return bindings
where
  checkDuplicates (names : List String) : ReadM Unit := do
    let mut seen : Std.TreeSet String := {}
    for x in names do
      if seen.contains x then malformed s!"{Sexp.quote x} is bound twice"
      seen := seen.insert x

/-- The width and the value of `#b…` and `#x…`. -/
def parseBits (text : String) : Option (Nat × Nat) :=
  let digits (base bits : Nat) (ds : List Char) : Option (Nat × Nat) := do
    guard (!ds.isEmpty)
    let n ← ds.foldlM (init := 0) fun n d =>
      let k := if d.isDigit then d.toNat - '0'.toNat
        else if 'a' ≤ d ∧ d ≤ 'f' then d.toNat - 'a'.toNat + 10
        else if 'A' ≤ d ∧ d ≤ 'F' then d.toNat - 'A'.toNat + 10
        else base
      if k < base then some (base * n + k) else none
    return (bits * ds.length, n)
  match text.toList with
  | '#' :: 'b' :: ds => digits 2 1 ds
  | '#' :: 'x' :: ds => digits 16 4 ds
  | _ => none

/-- The value of a decimal, such as `12.50`. -/
def parseDecimal (text : String) : Option Rat := do
  let [whole, part] := text.splitOn "." | none
  guard (!whole.isEmpty && !part.isEmpty)
  return mkRat ((← (whole ++ part).toNat?) : Nat) (10 ^ part.length)

/-- Take off the attributes of a quantifier's body, and return its patterns. -/
def splitPatterns : Sexp → Sexp × List (List Sexp)
  | .list (.reserved "!" :: t :: attributes) =>
    let rec go : List Sexp → List (List Sexp)
      | .keyword ":pattern" :: .list ts :: rest => ts :: go rest
      | _ :: rest => go rest
      | [] => []
    let named := attributes.any (· matches .keyword ":named")
    if named then (.list (.reserved "!" :: t :: attributes), []) else (t, go attributes)
  | t => (t, [])

/-- The code points of a string literal, in which `\u{…}` and `\udddd` stand for characters. -/
def parseText (s : String) : ReadM Text := do
  go s.toList []
where
  digit (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - 48)
    else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
    else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
    else none
  number (ds : List Char) : Option Nat :=
    if ds.isEmpty then none else ds.foldlM (fun n d => (digit d).map (16 * n + ·)) 0
  /-- The code point that these characters start with, and how many of them are its code. -/
  code? : List Char → Option (Nat × Nat)
    | '\\' :: 'u' :: '{' :: cs => do
      let ds := (cs.take 6).takeWhile (· != '}')
      guard (ds.length ≤ 5 && cs[ds.length]? == some '}')
      let n ← number ds
      guard (n ≤ Text.maxChar)
      return (n, ds.length + 4)
    | '\\' :: 'u' :: cs => do
      guard (4 ≤ cs.length)
      return (← number (cs.take 4), 6)
    | _ => none
  /-- `skip` characters belong to the last code. -/
  go (cs : List Char) (done : List Nat) (skip : Nat := 0) : ReadM Text := do
    match cs, skip with
    | [], _ => return done.reverse
    | _ :: cs, k + 1 => go cs done k
    | c :: cs, 0 =>
      match code? (c :: cs) with
      | some (n, k) => go cs (n :: done) (k - 1)
      | none =>
        unless c.toNat < 127 && (32 ≤ c.toNat || c.isWhitespace) do
          unsupported "a character in a string that SMT-LIB writes with a code"
        go cs (c.toNat :: done)

/-- The tasks that read one term. -/
def start (t : Sexp) (locals : Locals) : ReadM (Sum Item (List Task)) := do
  let node (i : ReadM Nat) : ReadM (Sum Item (List Task)) := return .inl (.term (← i))
  let apply (args : List Sexp) (task : Task) : ReadM (Sum Item (List Task)) :=
    return .inr (args.map (.read · locals) ++ [task])
  match t with
  | .numeral n => node (do if (← get).realNumerals then mkReal n else mkInt n)
  | .symbol s =>
    if let some i := locals.names[s]? then return .inl i
    match (← get).globals[s]? with
    | some (.const srt) => node (mk (.const s srt) [] s)
    | some (.term i) => match (← get).checking with
      | none => return .inl (.term i)
      | some sorts => node (mk (.const s!"@{i}" (sorts.getD i .bool)) [] s)
    | some (.regex r) => return .inl (.regex r)
    | some (.constructor d c 0) => node (mk (.construct d c) [] s)
    | some (.function ..) | some (.declared ..) | some (.constructor ..) | some (.selector ..) =>
      malformed s!"{Sexp.quote s} needs arguments"
    | none =>
      if s == "true" then return ← node (mk (.bool true) [] s)
      if s == "false" then return ← node (mk (.bool false) [] s)
      if let some r := textConstant? s then return .inl (.regex r)
      if isTheorySymbol s then malformed s!"{s} needs arguments"
      unsupported s!"{Sexp.quote s} is not declared, or not known to Eremos"
  | .string s => node (do mkText (← parseText s))
  | .other text =>
    match parseBits text, parseDecimal text with
    | some (w, n), _ => node (mkWord w n)
    | none, some q => node (mkReal q)
    | none, none => unsupported s!"the constant {text}"
  | .list [.reserved "_", .symbol f, .numeral w] =>
    -- `String.toNat?` accepts underscores between digits.
    match f.dropPrefix? "bv" |>.bind fun n => if n.any (· == '_') then none else n.toNat? with
    | some n =>
      checkWidth w
      if n ≥ 2 ^ w then malformed s!"{n} needs more than {w} bits"
      node (mkWord w n)
    | none => unsupported s!"a term that starts with (_ {f}"
  | .list [.reserved "_", .symbol "char", .other text] =>
    match parseBits text with
    | some (_, n) => node (mkText [n])
    | none => malformed s!"{text} is not a character"
  | .reserved w => malformed s!"unexpected {w}"
  | .keyword k => malformed s!"unexpected {k}"
  | .list [.reserved "let", .list bindings, body] =>
    let bindings ← readBindings bindings
    apply (bindings.map (·.2)) (.bind (bindings.map (·.1)) body locals)
  | .list (.reserved "!" :: t :: attributes) =>
    if attributes.isEmpty then malformed "! without attributes"
    match ← readAttributes attributes with
    | none => return .inr [.read t locals]
    | some s =>
      unless locals.names.isEmpty && locals.depth == 0 do
        unsupported ":named inside let, a quantifier or a definition"
      return .inr [.read t locals, .name s]
  | .list [.reserved w, .list variables, body] =>
    unless w == "forall" || w == "exists" do malformed s!"unexpected {w}"
    if variables.isEmpty then malformed s!"{w} binds nothing"
    let mut inner := locals
    let mut sorts := []
    for x in variables do
      match x with
      | .list [.symbol x, srt] =>
        let srt ← readSort srt
        let i ← mk (.var inner.depth srt) [] x
        inner := { names := inner.names.insert x (.term i), depth := inner.depth + 1 }
        sorts := srt :: sorts
      | _ => malformed "expected a variable with its sort"
    let (body, patterns) := splitPatterns body
    let task := .quantify (w == "exists") locals.depth sorts.reverse (patterns.map (·.length))
    return .inr ((body :: patterns.flatten).map (.read · inner) ++ [task])
  | .list [.reserved "as", .symbol s, srt] =>
    let srt ← readSort srt
    if s == "set.empty" && !(← get).globals.contains s then
      let .set element := srt | malformed "set.empty needs the sort of a set"
      return ← node (mk (.emptySet element) [] s)
    return .inr [.read (.symbol s) locals, .sort srt]
  | .list (.reserved w :: _) =>
    if w == "_" || w == "as" || w == "match" then unsupported s!"a term that starts with {w}"
    malformed s!"unexpected {w}"
  | .list (.list [.reserved "_", .symbol "is", .symbol f] :: args) =>
    let some (.constructor d c _) := (← get).globals[f]? |
      malformed s!"{Sexp.quote f} is not a constructor"
    if args.length ≠ 1 then malformed "wrong number of arguments for is"
    apply args (.node (.test d c) "is" 1)
  | .list (.list (.reserved "_" :: .symbol f :: indices) :: args) =>
    let indices ← indices.mapM fun
      | .numeral n => return n
      | _ => unsupported s!"an index of {f} that is not a numeral"
    unless ["divisible", "extract", "zero_extend", "sign_extend", "repeat", "rotate_left",
        "rotate_right", "int_to_bv", "int2bv", "re.^", "re.loop"].contains f do
      unsupported s!"the operator {f} with indices"
    if args.length ≠ 1 then malformed s!"wrong number of arguments for {f}"
    apply args (.indexed f indices)
  | .list (.list (.reserved w :: _) :: _) =>
    if w == "_" || w == "as" then unsupported s!"a function that starts with {w}"
    malformed s!"unexpected {w}"
  | .list (.symbol f :: args) =>
    if args.isEmpty then malformed s!"{Sexp.quote f} is applied to nothing"
    if locals.names.contains f then malformed s!"{Sexp.quote f} is not a function"
    match (← get).globals[f]? with
    | some (.function params result body scope) =>
      if args.length ≠ params.length then
        malformed s!"wrong number of arguments for {Sexp.quote f}"
      if (← get).checking.isSome then
        apply args (.node (.apply f (params.map (·.2)) result) (Sexp.quote f) params.length)
      else apply args (.call f params result body scope locals.depth)
    | some (.declared params result) =>
      if args.length ≠ params.length then
        malformed s!"wrong number of arguments for {Sexp.quote f}"
      apply args (.node (.apply f params result) (Sexp.quote f) params.length)
    | some (.constructor d c arity) =>
      if args.length ≠ arity then malformed s!"wrong number of arguments for {Sexp.quote f}"
      apply args (.node (.construct d c) (Sexp.quote f) arity)
    | some (.selector d c k) =>
      if args.length ≠ 1 then malformed s!"wrong number of arguments for {Sexp.quote f}"
      apply args (.node (.select d c k) (Sexp.quote f) 1)
    | some _ => malformed s!"{Sexp.quote f} is not a function"
    | none =>
      -- An older way to write `(_ is C)`.
      if f.startsWith "is-" then
        if let some (.constructor d c _) := (← get).globals[(f.drop 3).toString]? then
          if args.length ≠ 1 then malformed s!"wrong number of arguments for {Sexp.quote f}"
          return ← apply args (.node (.test d c) (Sexp.quote f) 1)
      let inTexts := textOperators.find? (·.1 == f)
      match inTexts <|>
          (operators ++ realOperators ++ arrayOperators ++ setOperators ++ wordOperators).find?
            (·.1 == f) with
      | none => unsupported s!"{Sexp.quote f} is not declared, or not known to Eremos"
      | some (_, least, greatest) =>
        if args.length < least || greatest.any (args.length > ·) then
          malformed s!"wrong number of arguments for {f}"
        -- Below a quantifier, the search for instances looks at the equations.
        if f == "distinct" && args.length ≥ manyTerms && locals.depth == 0 then
          return ← apply args (.distinct args.length)
        apply args (if inTexts.isSome then .textOperator f args.length else .operator f args.length)
  | .list _ => malformed "expected a term"

/-- Take the results for `n` arguments, which are in reverse. -/
def popItems (n : Nat) (done : List Item) : List Item × List Item :=
  ((done.take n).reverse, done.drop n)

/-- The same for arguments that have to be terms. -/
def popArgs (n : Nat) (done : List Item) : ReadM (List Nat × List Item) := do
  let (args, done) := popItems n done
  let args ← args.mapM fun
    | .term i => return i
    | .regex _ => malformed "a regular expression where a term is expected"
  return (args, done)

/-- Let names stand for what they did at the definition of a function. Returns what they stood for
before. -/
def enter (scope : Nat) : ReadM Names :=
  modifyGet fun b =>
    let before : Names := { globals := b.globals, sortNames := b.sortNames }
    let names := b.scopes[scope]?.getD before
    (before, { b with globals := names.globals, sortNames := names.sortNames })

-- Lets `partial_fixpoint` see tail calls after a `←`. Unlike `partial`, it gives equations, so that
-- something can be proven about these functions.
attribute [local partial_fixpoint_monotone] Lean.Order.MonadTail.monotone_bind_right

/-- Do the tasks. `done` has the terms that are read, the last one first. -/
def run : List Task → (done : List Item) → ReadM Item
  | [], [i] => return i
  | [], _ => malformed "expected a term"
  | .read t locals :: tasks, done => do
    match ← start t locals with
    | .inl i => run tasks (i :: done)
    | .inr new => run (new ++ tasks) done
  | .operator op arity :: tasks, done => do
    if (done.take arity).any (· matches .regex _) then
      let (args, done) := popItems arity done
      run tasks ((← applyTextOperator op args) :: done)
    else
      let (args, done) ← popArgs arity done
      run tasks (.term (← applyOperator op args) :: done)
  | .textOperator op arity :: tasks, done => do
    let (args, done) := popItems arity done
    run tasks ((← applyTextOperator op args) :: done)
  | .indexed op indices :: tasks, done => do
    match done, op, indices with
    | .regex r :: done, "re.^", [n] => run tasks (.regex (.loop n n r) :: done)
    | .regex r :: done, "re.loop", [lo, hi] => run tasks (.regex (.loop lo hi r) :: done)
    | _, _, _ =>
      let (args, done) ← popArgs 1 done
      run tasks (.term (← applyIndexed op indices (args.headD 0)) :: done)
  | .node op name arity :: tasks, done => do
    let (args, done) ← popArgs arity done
    run tasks (.term (← mk op args name) :: done)
  | .distinct arity :: tasks, done => do
    let (args, done) ← popArgs arity done
    run tasks (.term (← mkAllDistinct (← mixed args "distinct")) :: done)
  | .sort srt :: tasks, done => do
    let (args, _) ← popArgs 1 done
    if (← get).sorts[args.headD 0]? != some srt then malformed "a term has the wrong sort"
    run tasks done
  | .call f params result body scope depth :: tasks, done => do
    let (args, done) ← popArgs params.length done
    let b ← get
    for (_, srt) in params, a in args do
      if b.sorts[a]? != some srt then
        malformed s!"the arguments of {Sexp.quote f} have the wrong sorts"
    if let some i := b.calls[(f, args, depth)]? then run tasks (.term i :: done)
    else
      let locals := { names := .ofList ((params.map (·.1)).zip (args.map Item.term)), depth }
      let names ← enter scope
      run (.read body locals :: .return f args depth result names :: tasks) done
  | .return f args depth result names :: tasks, done => do
    modify fun b => { b with globals := names.globals, sortNames := names.sortNames }
    if let i :: _ := (← popArgs 1 done).1 then
      if (← get).sorts[i]? != some result then
        malformed s!"the definition of {Sexp.quote f} has the wrong sort"
      modify fun b => { b with calls := b.calls.insert (f, args, depth) i }
    run tasks done
  | .bind names body locals :: tasks, done => do
    let (values, done) := popItems names.length done
    let names := (names.zip values).foldl (fun l (x, i) => l.insert x i) locals.names
    run (.read body { locals with names } :: tasks) done
  | .quantify exist depth sorts patterns :: tasks, done => do
    let (terms, done) ← popArgs patterns.sum done
    let (body, done) ← popArgs 1 done
    let body := body.headD 0
    let name := if exist then "exists" else "forall"
    let mut i ← if exist then mkNot body name else pure body
    for (s, k) in sorts.zipIdx.reverse do i ← mk (.forall (depth + k) s) [i] name
    let mut terms := terms
    for n in patterns do
      let pattern := (i, terms.take n)
      terms := terms.drop n
      unless n == 0 || (← get).patterns.contains pattern do
        modify fun b => { b with patterns := b.patterns.push pattern }
    if exist then i ← mkNot i name
    run tasks (.term i :: done)
  | .name s :: tasks, done => do
    checkFresh s
    if let i :: _ := done then
      addGlobal s (match i with
        | .term i => .term i
        | .regex r => .regex r)
    run tasks done
partial_fixpoint

/-- Read a term. -/
def runTerm (tasks : List Task) : ReadM Nat := do
  match ← run tasks [] with
  | .term i => return i
  | .regex _ => malformed "a regular expression where a term is expected"

/-- Read a regular expression. -/
def readRegex (t : Sexp) : ReadM Regex := do
  match ← run [.read t {}] [] with
  | .regex r => return r
  | .term _ => malformed "expected a regular expression"

/-- Read a term of the given sort. -/
def readTerm (t : Sexp) (srt : Srt) : ReadM Nat := do
  let i ← runTerm [.read t {}]
  if (← get).sorts[i]? != some srt then malformed "a term has the wrong sort"
  return i

/-- Read a term that has to be true. -/
def readAssertion : Sexp → ReadM Nat
  | .list (.symbol "distinct" :: t :: u :: v :: ts) =>
    let ts := t :: u :: v :: ts
    runTerm (ts.map (.read · {}) ++ [.distinct ts.length])
  | t => readTerm t .bool

/-! ## Declarations -/

def declare (s : String) (params : List Sexp) (srt : Sexp) : ReadM Unit := do
  checkFresh s
  let params ← params.mapM readSort
  let result ← readSort srt
  addGlobal s (if params.isEmpty then .const result else .declared params result)

/-- Declare a regular expression that a later assertion says is equal to `t`. That assertion reads
as true then. -/
def declareRegex (s : String) (t : Option Sexp) : ReadM Unit := do
  checkFresh s
  match t with
  | some t => addGlobal s (.regex (← readRegex t))
  | none => unsupported "a regular expression that is not known"

def checkFreshSort (s : String) : ReadM Unit := do
  if ["Bool", "Int", "Real", "BitVec", "Array", "String", "RegLan"].contains s then
    malformed s!"{s} is a sort of the theory"
  if (← get).sortNames.contains s then malformed s!"the sort {Sexp.quote s} is already declared"

def addSort (s : String) (srt : Srt) : ReadM Unit := do
  checkFreshSort s
  modify fun b => { b with sortNames := b.sortNames.insert s srt }

def declareSort (s : String) : ReadM Unit := do
  let id := (← get).declaredSorts
  addSort s (.declared id)
  modify fun b => { b with declaredSorts := id + 1 }

/-! ### Datatypes -/

/-- A declared constructor: its name, and the names and sorts of its fields. -/
structure Declared where
  name : String
  fields : List (String × Field)

/-- The most fields that the declaration of a datatype can have, with those of datatypes of
other blocks inside, which are counted each time that they are used. -/
def maxFields : Nat := 1000000

/-- The constructors of a datatype in a block that declares the names `inner`. -/
def readConstructors (inner : List String) : Sexp → ReadM (List Declared)
  | .list (.reserved "par" :: _) => unsupported "datatypes with parameters"
  | .list [] => malformed "a datatype without constructors"
  | .list constructors => constructors.mapM fun
    | .list (.symbol c :: fields) => do
      let fields ← fields.mapM fun
        | .list [.symbol s, srt] => return (s, ← readField srt)
        | _ => malformed s!"expected a field of {Sexp.quote c}"
      return { name := c, fields }
    | _ => malformed "expected a constructor"
  | _ => malformed "expected the constructors of a datatype"
where
  readField (srt : Sexp) : ReadM Field := do
    if let .symbol s := srt then
      if inner.contains s then return .inner s
    return fieldOf (← readSort srt)
  fieldOf : Srt → Field
    | .bool => .bool
    | .int => .int
    | .real => .real
    | .string => .string
    | .word w => .word w
    | .declared id => .declared id
    | .datatype d => .outer d.name d.block
    | .array s t => .array (fieldOf s) (fieldOf t)
    | .set s => .set (fieldOf s)

/-- Put datatypes in an order in which each has a constructor whose fields refer only to
later ones. -/
def orderBlock (datatypes : List (String × List Declared)) : ReadM (List (String × List Declared)) := do
  let mut left := datatypes
  let mut found := []
  let mut names : Std.HashSet String := {}
  while !left.isEmpty do
    let mut others := []
    for d in left do
      let ready := d.2.any fun c => c.fields.all fun
        | (_, .inner n) => names.contains n
        | _ => true
      if ready then
        found := d :: found
        names := names.insert d.1
      else others := d :: others
    if others.length == left.length then
      malformed s!"the datatype {Sexp.quote (left.head!).1} has no values"
    left := others.reverse
  return found

def declareDatatypes (datatypes : List (String × Sexp)) : ReadM Unit := do
  let inner := datatypes.map (·.1)
  readBindings.checkDuplicates inner
  for s in inner do checkFreshSort s
  let declared ← datatypes.mapM fun (s, constructors) =>
    return (s, ← readConstructors inner constructors)
  let names := declared.flatMap fun (_, cs) => cs.flatMap fun c => c.name :: c.fields.map (·.1)
  readBindings.checkDuplicates names
  for s in names do checkFresh s
  let sizes := (← get).datatypeSizes
  let rec sizeOf : Field → Nat
    | .outer s _ => 1 + sizes.getD s 0
    | .array f g => 1 + sizeOf f + sizeOf g
    | .set f => 1 + sizeOf f
    | _ => 1
  let size := (declared.flatMap (·.2)).foldl (init := 0) fun n c =>
    c.fields.foldl (fun n (_, f) => n + sizeOf f) n
  if size > maxFields then unsupported "datatypes that contain too many others"
  let fields (c : Declared) : Fields := c.fields.foldr (fun (_, f) fs => .cons f fs) .nil
  let block : Block := (← orderBlock declared).foldr (init := .nil) fun (s, cs) b =>
    .cons s (cs.foldr (fun c cs => .cons (fields c) cs) .nil) b
  if hv : block.validIn block = true then
    for (s, constructors) in declared do
      if hs : block.has s = true then
        let d : Datatype := ⟨s, block, by rw [hs, hv]; rfl⟩
        modify fun b => { b with
          sortNames := b.sortNames.insert s (.datatype d)
          datatypeSizes := b.datatypeSizes.insert s size }
        for (c, i) in constructors.zipIdx do
          addGlobal c.name (.constructor d i c.fields.length)
          for ((f, _), k) in c.fields.zipIdx do addGlobal f (.selector d i k)
  else unsupported "these datatypes"

/-- Check the body of a function where it is defined. Nothing is kept of it: each call reads it
again, because what a term becomes can depend on the arguments. -/
def checkBody (s : String) (params : List (String × Srt)) (result : Srt) (body : Sexp) :
    ReadM Unit := do
  let check : ReadM Unit := do
    let args ← params.mapM fun (x, srt) => return (x, Item.term (← mk (.const x srt) [] x))
    let i ← runTerm [.read body { names := .ofList args }]
    if (← get).sorts[i]? != some result then
      malformed s!"the definition of {Sexp.quote s} has the wrong sort"
  let b ← get
  let inner : Builder := {
    globals := b.globals, sortNames := b.sortNames, realNumerals := b.realNumerals
    checking := some b.sorts }
  match check.run inner with
  | .error (.malformed m) => malformed m
  -- What Eremos does not know matters only if the function is called.
  | .error (.unsupported _) | .ok _ => return ()

def define (s : String) (params : List Sexp) (srt body : Sexp) : ReadM Unit := do
  checkFresh s
  if let (.symbol "RegLan", []) := (srt, params) then
    return ← addGlobal s (.regex (← readRegex body))
  let result ← readSort srt
  if params.isEmpty then addGlobal s (.term (← readTerm body result))
  else
    let params ← params.mapM fun
      | .list [.symbol x, srt] => return (x, ← readSort srt)
      | _ => malformed "expected a parameter"
    readBindings.checkDuplicates (params.map (·.1))
    checkBody s params result body
    let scope := (← get).scopes.size
    modify fun b => { b with
      scopes := b.scopes.push { globals := b.globals, sortNames := b.sortNames } }
    addGlobal s (.function params result body scope)

/-! ## The problem -/

/-- The problem with the given assertions, which contains only the nodes that they
refer to. -/
def problem (b : Builder) (asserts : Array Nat) : Problem := Id.run do
  let mut used := Array.replicate b.nodes.size false
  for a in asserts do used := used.setIfInBounds a true
  -- The terms of a pattern can come after the quantifier, or have quantifiers themselves.
  let mut changed := true
  while changed do
    changed := false
    used := Nat.foldRev b.nodes.size (init := used) fun i _ used =>
      if used.getD i false then b.nodes[i].args.foldl (·.setIfInBounds · true) used else used
    for (q, terms) in b.patterns do
      if used.getD q false then
        for t in terms do
          unless used.getD t false do
            used := used.setIfInBounds t true
            changed := true
  let mut renamed := Array.replicate b.nodes.size 0
  let mut nodes := #[]
  for i in [0:b.nodes.size] do
    if used.getD i false then
      renamed := renamed.setIfInBounds i nodes.size
      let n := b.nodes.getD i default
      nodes := nodes.push { n with args := n.args.map (renamed.getD · 0) }
  let patterns := b.patterns.filterMap fun (q, terms) =>
    if used.getD q false then some (renamed.getD q 0, terms.map (renamed.getD · 0)) else none
  return { nodes, asserts := asserts.map (renamed.getD · 0), patterns }

end Reader

end Eremos
