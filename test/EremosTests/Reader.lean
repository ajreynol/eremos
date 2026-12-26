import Eremos.Reader

/-!
# Tests of the reader

What terms are read as, and which input is rejected. `scripts/compare.py` tests
the reader far more widely, against another solver.
-/

namespace EremosTests.Reader

open Eremos

/-! ## S-expressions -/

/-- All s-expressions in a text, or `none` if there is an error. -/
partial def sexps (text : String) : Option (List Sexp) :=
  go text.toUTF8 0
where
  go (b : ByteArray) (i : Nat) : Option (List Sexp) :=
    match Sexp.next b i with
    | .error _ => none
    | .ok none => some []
    | .ok (some (t, j)) => (t :: ·) <$> go b j

#guard sexps "" == some []
#guard sexps " ; only ( a comment" == some []
#guard sexps "a |a| |b c| let |let| :k 0 12" == some
  [.symbol "a", .symbol "a", .symbol "b c", .reserved "let", .symbol "let", .keyword ":k",
    .numeral 0, .numeral 12]
#guard sexps "(a () (b; c )\n d))" == some
  [.list [.symbol "a", .list [], .list [.symbol "b", .symbol "d"]]]
#guard sexps "\"a \"\"b\"\" ;\" \"\"" == some [.string "a \"b\" ;", .string ""]
#guard sexps "1.50 #xAF #b01" == some [.other "1.50", .other "#xAF", .other "#b01"]
#guard sexps "|é|" == some [.symbol "é"]
#guard sexps "a||b" == some [.symbol "a", .symbol "", .symbol "b"]

#guard sexps "(" == none
#guard sexps ")" == none
#guard sexps "(a" == none
#guard sexps "|a" == none
#guard sexps "|a\\b|" == none
#guard sexps "\"a" == none
#guard sexps "\"a\"\"" == none
#guard sexps "01" == none
#guard sexps "1a" == none
#guard sexps "1." == none
#guard sexps "1.x" == none
#guard sexps "#x" == none
#guard sexps "#o7" == none
#guard sexps "é" == none
#guard sexps "[a]" == none
#guard sexps ": a" == none

#guard Sexp.quote "x" == "x"
#guard Sexp.quote "a b" == "|a b|"
#guard Sexp.quote "" == "||"
#guard Sexp.quote "1x" == "|1x|"
#guard Sexp.quote "let" == "|let|"
#guard Sexp.quote "assert" == "|assert|"
#guard Sexp.quote "é" == "|é|"

/-! ## Terms -/

/-- How a term is read. Arguments come before the operator, from left to right. Here
`p` and `q` are Boolean constants, `x` and `y` are integer constants, `u` and `v` are
bit-vectors of width 4, and `f` is defined with a parameter `a`, as `(+ a x)`. -/
def readProblem (text : String) : Except String Problem :=
  let action : ReadM Nat := do
    for (s, srt) in [("p", "Bool"), ("q", "Bool"), ("x", "Int"), ("y", "Int")] do
      Reader.declare s [] (.symbol srt)
    for (s, w) in [("u", 4), ("v", 4)] do
      Reader.declare s [] (.list [.reserved "_", .symbol "BitVec", .numeral w])
    Reader.define "f" [.list [.symbol "a", .symbol "Int"]] (.symbol "Int")
      (.list [.symbol "+", .symbol "a", .symbol "x"])
    match sexps text with
    | some [t] => Reader.runTerm [.read t {}]
    | _ => Reader.malformed "not one term"
  match action.run {} with
  | .ok (i, b) => .ok (Reader.problem b #[i])
  | .error (.malformed _) => .error "malformed"
  | .error (.unsupported _) => .error "unsupported"

def reads (text : String) (nodes : List Node) : Bool :=
  match readProblem text with
  | .ok p => p.nodes.toList == nodes
  | .error _ => false

def isMalformed (text : String) : Bool := readProblem text matches .error "malformed"
def isUnsupported (text : String) : Bool := readProblem text matches .error "unsupported"

def p : Node := ⟨.const "p" .bool, []⟩
def q : Node := ⟨.const "q" .bool, []⟩
def x : Node := ⟨.const "x" .int, []⟩
def y : Node := ⟨.const "y" .int, []⟩
def int (n : Int) : Node := ⟨.int n, []⟩
def u : Node := ⟨.const "u" (.word 4), []⟩
def v : Node := ⟨.const "v" (.word 4), []⟩

#guard reads "true" [⟨.bool true, []⟩]
#guard reads "7" [int 7]
#guard reads "(- 7)" [int (-7)]
#guard reads "(- x)" [x, int (-1), ⟨.mul, [1, 0]⟩]
#guard reads "(- x y)" [x, y, int (-1), ⟨.mul, [2, 1]⟩, ⟨.add, [0, 3]⟩]
#guard reads "(+ x y 3)" [x, y, int 3, ⟨.add, [0, 1]⟩, ⟨.add, [3, 2]⟩]
#guard reads "(* x x)" [x, ⟨.mul, [0, 0]⟩]
#guard reads "(<= x y)" [x, y, ⟨.le, [0, 1]⟩]
#guard reads "(>= x y)" [x, y, ⟨.le, [1, 0]⟩]
#guard reads "(< x y)" [x, y, ⟨.le, [1, 0]⟩, ⟨.not, [2]⟩]
#guard reads "(> x y)" [x, y, ⟨.le, [0, 1]⟩, ⟨.not, [2]⟩]
#guard reads "(=> p q)" [p, q, ⟨.not, [0]⟩, ⟨.or, [2, 1]⟩]
#guard reads "(and p)" [p, ⟨.and, [0, 0]⟩]
#guard reads "(ite p x y)" [p, x, y, ⟨.ite, [0, 1, 2]⟩]
#guard reads "(div x (- 2))" [x, ⟨.div (-2), [0]⟩]
#guard reads "(mod x 3)" [x, ⟨.mod 3, [0]⟩]
#guard reads "((_ divisible 3) x)" [x, ⟨.mod 3, [0]⟩, int 0, ⟨.eq, [1, 2]⟩]
#guard reads "(f y)" [y, x, ⟨.add, [0, 1]⟩]
#guard reads "(! p :note (a b) :flag)" [p]

#guard reads "1.50" [⟨.real (3 / 2), []⟩]
#guard reads "(- 1.5)" [⟨.real (-3 / 2), []⟩]
#guard reads "(/ 1 3)" [⟨.real (1 / 3), []⟩]
#guard reads "(/ x 2)" [x, ⟨.toReal, [0]⟩, ⟨.real (1 / 2), []⟩, ⟨.realMul, [2, 1]⟩]
#guard reads "(+ x 1.5)" [x, ⟨.real (3 / 2), []⟩, ⟨.toReal, [0]⟩, ⟨.realAdd, [2, 1]⟩]
#guard reads "(<= 1.5 x)" [⟨.real (3 / 2), []⟩, x, ⟨.toReal, [1]⟩, ⟨.realLe, [0, 2]⟩]
#guard isMalformed "(div x 1.5)"
#guard isMalformed "(to_int x)"

#guard reads "#b0101" [⟨.word 4 5, []⟩]
#guard reads "#xaF" [⟨.word 8 175, []⟩]
#guard reads "(_ bv5 4)" [⟨.word 4 5, []⟩]
#guard reads "(bvadd u v)" [u, v, ⟨.wordBinary .add 4, [0, 1]⟩]
#guard reads "(bvsub u v)" [u, v, ⟨.wordUnary .neg 4, [1]⟩, ⟨.wordBinary .add 4, [0, 2]⟩]
#guard reads "(bvult u v)" [u, v, ⟨.wordLt, [0, 1]⟩]
#guard reads "(bvule u v)" [u, v, ⟨.wordLt, [1, 0]⟩, ⟨.not, [2]⟩]
#guard reads "(concat u v)" [u, v, ⟨.concat 4, [0, 1]⟩]
#guard reads "((_ extract 2 1) u)" [u, ⟨.extract 2 1, [0]⟩]
#guard reads "((_ zero_extend 3) u)" [u, ⟨.zeroExtend 3, [0]⟩]
#guard reads "((_ sign_extend 3) u)" [u, ⟨.signExtend 4 3, [0]⟩]
#guard reads "((_ repeat 1) u)" [u]
#guard reads "((_ rotate_left 1) u)" [u, ⟨.extract 2 0, [0]⟩, ⟨.extract 3 3, [0]⟩,
  ⟨.concat 1, [1, 2]⟩]
#guard reads "((_ rotate_right 4) u)" [u]
#guard reads "(ubv_to_int u)" [u, ⟨.wordToInt, [0]⟩]
#guard reads "((_ int_to_bv 4) x)" [x, ⟨.intToWord 4, [0]⟩]

-- `let` binds in parallel, hides outer names, and shares.
#guard reads "(let ((x y) (y x)) (<= x y))" [y, x, ⟨.le, [0, 1]⟩]
#guard reads "(let ((p x)) (let ((x p)) (<= p x)))" [x, ⟨.le, [0, 0]⟩]
#guard reads "(let ((z (+ x y))) (* z z))" [x, y, ⟨.add, [0, 1]⟩, ⟨.mul, [2, 2]⟩]
-- The body of a definition does not see the names bound where it is used.
#guard reads "(let ((x 5) (a 6)) (f x))" [int 5, x, ⟨.add, [0, 1]⟩]

-- A variable is known by its level, so its name does not matter.
#guard reads "(forall ((z Int)) (<= z x))" [⟨.var 0 .int, []⟩, x, ⟨.le, [0, 1]⟩, ⟨.forall 0 .int, [2]⟩]
#guard reads "(forall ((x Int) (y Int)) (<= x y))" [⟨.var 0 .int, []⟩, ⟨.var 1 .int, []⟩,
  ⟨.le, [0, 1]⟩, ⟨.forall 1 .int, [2]⟩, ⟨.forall 0 .int, [3]⟩]
#guard reads "(exists ((z Bool)) z)" [⟨.var 0 .bool, []⟩, ⟨.not, [0]⟩, ⟨.forall 0 .bool, [1]⟩,
  ⟨.not, [2]⟩]
-- The inner `x` hides the outer one, and an outer variable is still there inside.
#guard reads "(forall ((x Int)) (forall ((x Bool)) x))" [⟨.var 1 .bool, []⟩,
  ⟨.forall 1 .bool, [0]⟩, ⟨.forall 0 .int, [1]⟩]
#guard reads "(forall ((z Int)) (let ((y z)) (exists ((z Int)) (= y z))))" [⟨.var 0 .int, []⟩,
  ⟨.var 1 .int, []⟩, ⟨.eq, [0, 1]⟩, ⟨.not, [2]⟩, ⟨.forall 1 .int, [3]⟩, ⟨.not, [4]⟩,
  ⟨.forall 0 .int, [5]⟩]
-- The last of several variables with one name counts.
#guard reads "(forall ((z Int) (z Bool)) z)" [⟨.var 1 .bool, []⟩, ⟨.forall 1 .bool, [0]⟩,
  ⟨.forall 0 .int, [1]⟩]
-- A definition does not see the variables where it is used, and its own have other levels.
#guard reads "(forall ((x Int)) (= (f 1) x))" [⟨.var 0 .int, []⟩, int 1, x, ⟨.add, [1, 2]⟩,
  ⟨.eq, [3, 0]⟩, ⟨.forall 0 .int, [4]⟩]

-- Even after a call at level 0, a call under a quantifier must give the same node as
-- writing out the body there, with z at level 1.
#guard
  let action : ReadM Bool := do
    let some [body, first, nested, expanded] := sexps
      "(forall ((z Int)) (distinct z y))
       (f 1)
       (forall ((x Int)) (or (f 1) (= x 0)))
       (forall ((x Int)) (or (forall ((z Int)) (distinct z 1)) (= x 0)))"
      | Reader.malformed "expected four terms"
    Reader.define "f" [.list [.symbol "y", .symbol "Int"]] (.symbol "Bool") body
    let _ ← Reader.readAssertion first
    let i ← Reader.readAssertion nested
    return i == (← Reader.readAssertion expanded)
  action.run {} matches .ok (true, _)

/-- The patterns of a term. -/
def patterns (text : String) : Option (Array (Nat × List Nat)) :=
  match readProblem text with
  | .ok p => some p.patterns
  | .error _ => none

#guard patterns "(forall ((z Int)) (! (<= z 1) :pattern ((+ z 1)) :qid a :pattern ((+ z 2) (+ z 3))))"
  matches some #[(_, [_]), (_, [_, _])]
#guard patterns "(forall ((z Int)) (<= z 1))" == some #[]

#guard isMalformed "(forall () p)"
#guard isMalformed "(forall ((z Int)) z)"
#guard isMalformed "(forall ((z Int)))"
#guard isMalformed "(forall (z) p)"
#guard isMalformed "(exists ((z Int)) p q)"
#guard isMalformed "(forall ((x Int)) (x 1))"
#guard isUnsupported "(forall ((z (Seq Int))) p)"
#guard isUnsupported "(forall ((z Int)) (! (<= z 1) :named n))"

#guard isMalformed "()"
#guard isMalformed "(p)"
#guard isMalformed "(p q)"
#guard isMalformed "(f)"
#guard isMalformed "f"
#guard isMalformed "(f x y)"
#guard isMalformed "(f p)"
#guard isMalformed "and"
#guard isMalformed "(not p q)"
#guard isMalformed "(= x)"
#guard isMalformed "(= p x)"
#guard isMalformed "(xor x y)"
#guard isMalformed "(+ p x)"
#guard isMalformed "(ite x x y)"
#guard isMalformed "(ite p x q)"
#guard isMalformed "(let () p)"
#guard isMalformed "(let ((z 1) (z 2)) z)"
#guard isMalformed "(let ((f 1)) (f x))"
#guard isMalformed "(let ((z 1)))"
#guard isMalformed "(! p)"
#guard isMalformed "(! p :named p)"
#guard isMalformed "((_ divisible 0) x)"
#guard isMalformed "(div x p)"
#guard isMalformed "(mod x y x)"

#guard isMalformed "(bvadd u x)"
#guard isMalformed "(bvult u #b01)"
#guard isMalformed "((_ extract 4 0) u)"
#guard isMalformed "((_ extract 1 2) u)"
#guard isMalformed "((_ repeat 0) u)"
#guard isMalformed "(_ bv16 4)"
#guard isMalformed "(_ bv0 0)"
#guard isUnsupported "(_ bv0 99999999999)"
#guard isUnsupported "((_ zero_extend 99999999999) u)"

#guard isUnsupported "z"
#guard isUnsupported "(g x)"
#guard reads "\"s\"" [⟨.text (.literal [115]), []⟩]

end EremosTests.Reader
