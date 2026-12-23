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
`p` and `q` are Boolean constants, `x` and `y` are integer constants, and `f` is
defined with a parameter `a`, as `(+ a x)`. -/
def read (text : String) : Except String (List Node) :=
  let action : ReadM Nat := do
    for (s, srt) in [("p", "Bool"), ("q", "Bool"), ("x", "Int"), ("y", "Int")] do
      Reader.declare s (.symbol srt)
    Reader.define "f" [.list [.symbol "a", .symbol "Int"]] (.symbol "Int")
      (.list [.symbol "+", .symbol "a", .symbol "x"])
    match sexps text with
    | some [t] => Reader.run [.read t {}] []
    | _ => Reader.malformed "not one term"
  match action.run {} with
  | .ok (i, b) => .ok (Reader.problem b #[i]).nodes.toList
  | .error (.malformed _) => .error "malformed"
  | .error (.unsupported _) => .error "unsupported"

def reads (text : String) (nodes : List Node) : Bool :=
  match read text with
  | .ok ns => ns == nodes
  | .error _ => false

def isMalformed (text : String) : Bool := read text matches .error "malformed"
def isUnsupported (text : String) : Bool := read text matches .error "unsupported"

def p : Node := ⟨.const "p" .bool, []⟩
def q : Node := ⟨.const "q" .bool, []⟩
def x : Node := ⟨.const "x" .int, []⟩
def y : Node := ⟨.const "y" .int, []⟩
def int (n : Int) : Node := ⟨.int n, []⟩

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

-- `let` binds in parallel, hides outer names, and shares.
#guard reads "(let ((x y) (y x)) (<= x y))" [y, x, ⟨.le, [0, 1]⟩]
#guard reads "(let ((p x)) (let ((x p)) (<= p x)))" [x, ⟨.le, [0, 0]⟩]
#guard reads "(let ((z (+ x y))) (* z z))" [x, y, ⟨.add, [0, 1]⟩, ⟨.mul, [2, 2]⟩]
-- The body of a definition does not see the names bound where it is used.
#guard reads "(let ((x 5) (a 6)) (f x))" [int 5, x, ⟨.add, [0, 1]⟩]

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

#guard isUnsupported "z"
#guard isUnsupported "(g x)"
#guard isUnsupported "(div x 0)"
#guard isUnsupported "(mod x 0)"
#guard isUnsupported "(div x y)"
#guard isUnsupported "1.5"
#guard isUnsupported "\"s\""
#guard isUnsupported "#b01"
#guard isUnsupported "(forall ((z Int)) p)"
#guard isUnsupported "(/ x 2)"
#guard isUnsupported "((_ extract 1 0) x)"
#guard isUnsupported "(_ bv1 8)"

end EremosTests.Reader
