import Eremos.Script

/-!
# Tests of scripts

The commands, and what makes an answer `unknown`.
-/

namespace EremosTests.Script

open Eremos

def outputs (script : String) (lines : List String) : Bool := Script.output script == lines

/-- The script ends with an error, after the given output. -/
def fails (script : String) (before : List String := []) : Bool :=
  match (Script.output script).reverse with
  | last :: lines => last.startsWith "(error " && lines.reverse == before
  | [] => false

#guard outputs "" []
#guard outputs "(check-sat)" ["sat"]
#guard outputs "(assert false) (check-sat)" ["unsat"]
#guard outputs "(set-logic QF_LIA) (set-info :status sat) (set-option :produce-models true)
  (declare-const x Int) (declare-fun |b c| () Bool)
  (assert (and |b c| (= (* 2 x) (- 6)))) (check-sat) (get-model)"
  ["sat", "(\n  (define-fun |b c| () Bool true)\n  (define-fun x () Int (- 3))\n)"]
#guard outputs "(echo \"a \"\"b\"\"\") (exit) (check-sat)" ["\"a \"\"b\"\"\""]

/-! ## Scopes -/

#guard outputs "(declare-const p Bool) (assert p) (push) (assert (not p)) (check-sat) (pop)
  (check-sat)" ["unsat", "sat"]
#guard outputs "(push 2) (assert false) (pop) (check-sat) (assert false) (check-sat) (pop)
  (check-sat)" ["sat", "unsat", "sat"]
#guard outputs "(declare-const p Bool) (assert p) (check-sat-assuming ((not p))) (check-sat)"
  ["unsat", "sat"]
#guard outputs "(assert false) (reset-assertions) (check-sat)" ["sat"]
-- A name can have another sort, or another definition, after its scope ends.
#guard outputs "(push) (declare-const x Int) (assert (= x 1)) (pop) (declare-const x Bool)
  (assert x) (check-sat)" ["sat"]
#guard outputs "(push) (define-fun f ((x Int)) Int 1) (assert (= (f 0) 1)) (check-sat) (pop)
  (define-fun f ((x Int)) Int 2) (assert (= (f 0) 1)) (check-sat)" ["sat", "unsat"]
#guard outputs "(declare-const p Bool) (assert (! p :named n)) (assert (not n)) (check-sat)"
  ["unsat"]

/-! ## Declared sorts and functions -/

#guard outputs "(declare-sort U 0) (check-sat)" ["sat"]
#guard outputs "(declare-sort U 0) (declare-fun f (U) Int) (declare-const a U)
  (assert (and (<= (f a) 1) (<= 2 (f a)))) (check-sat)" ["unsat"]
-- There are no values yet for such a constant, so a model cannot be checked.
#guard outputs "(declare-sort U 0) (declare-const a U) (assert (= a a)) (check-sat)" ["sat"]
#guard outputs "(define-sort I () Int) (declare-const x I) (assert (= x 1)) (check-sat)" ["sat"]

/-- A script that says that four elements are distinct. -/
def distinct (rest : String) : String :=
  "(declare-sort U 0) (declare-fun f (U) U) (declare-fun P (U) Bool) (declare-const a U)
  (declare-const b U) (declare-const c U) (declare-const x U) (declare-const y U)
  (assert (distinct a b c (f a)))" ++ rest ++ "(check-sat)"

-- Two of the elements are equal.
#guard outputs (distinct "(assert (= a x)) (assert (= x c))") ["unsat"]
#guard outputs (distinct "(assert (= x a)) (assert (= (f x) b))") ["unsat"]
-- An equation is false because its sides equal two of them.
#guard outputs (distinct "(assert (= a x)) (assert (= b y)) (assert (or (= x y) (= x c)))") ["unsat"]
#guard outputs (distinct "(assert (P x)) (assert (= x a))
  (assert (forall ((u U)) (! (=> (P u) (= u b)) :pattern ((P u)))))") ["unsat"]
#guard outputs (distinct "(assert (= a x)) (assert (= (f x) y))") ["sat"]
#guard outputs "(declare-sort U 0) (declare-const a U) (declare-const b U) (assert (distinct a b a))
  (check-sat)" ["unsat"]
/-- A script about whether twelve terms of a sort are distinct, where `all` says that they are. -/
def crowd (sort rest : String) : String :=
  let names := (List.range 12).map (s!"c{·}")
  "(declare-sort U 0) (declare-const p Bool)" ++ s!"(declare-fun f ({sort}) {sort})" ++
    String.join (names.map fun x => s!"(declare-const {x} {sort})") ++
    s!"(define-fun all () Bool (distinct {" ".intercalate names}))" ++ rest ++ "(check-sat)"

#guard ["U", "Int", "Real"].all fun s => outputs (crowd s "(assert all)") ["sat"]
#guard ["U", "Int", "Real"].all fun s => outputs (crowd s "(assert (not all))") ["sat"]
#guard ["U", "Int", "Real"].all fun s =>
  outputs (crowd s "(assert (not (or p (not all)))) (assert (= (f c3) c1)) (assert (= (f c3) c7))") ["unsat"]
-- It is false only if two are equal, so then the function has one value less than arguments.
#guard ["U", "Int", "Real"].all fun s =>
  outputs (crowd s ("(assert (= p all)) (assert (not p)) (assert (distinct " ++
    " ".intercalate ((List.range 12).map (s!"(f c{·})")) ++ "))")) ["unsat"]
-- Numbers can be equal without an equation that says so.
#guard outputs (crowd "Int" "(assert all) (assert (<= c0 c1 c2 (- c0 1)))") ["unsat"]
#guard outputs (crowd "Int" "(assert (or p all)) (assert (not p)) (assert (<= c4 c9 c4))") ["unsat"]
#guard outputs (crowd "Real" "(assert all) (assert (<= c0 c1 c2 c0))") ["unsat"]
#guard outputs (crowd "Int" "(assert all) (assert (<= 0 c0 1)) (assert (<= 0 c1 1)) (assert (<= 0 c2 1))")
  ["unsat"]
#guard outputs (crowd "Int" "(assert all) (assert (<= 0 c0 2)) (assert (<= 0 c1 2)) (assert (<= 0 c2 2))")
  ["sat"]

#guard fails "(declare-sort U 0) (declare-const a U) (assert (distinct a))"
#guard fails "(declare-sort U 0) (declare-const a U) (assert (distinct a a 3))"
#guard fails "(declare-sort U 0) (declare-const a U) (assert (distinct 3 a a))"

-- A sort ends with its scope. Another one can then have its name.
#guard outputs "(push) (declare-sort U 0) (pop) (define-sort U () Bool) (declare-const p U)
  (assert p) (check-sat)" ["sat"]
#guard outputs "(push) (declare-sort U 0) (pop) (declare-const a U) (check-sat)" ["unknown"]
#guard fails "(declare-sort U 0) (declare-sort U 0)"
#guard fails "(declare-sort Int 0)"
#guard fails "(declare-sort U 0) (declare-sort V 0) (declare-const a U) (declare-const b V)
  (assert (= a b))"
#guard fails "(declare-fun f (Int Bool) Int) (assert (= (f 1) 1))"
#guard fails "(declare-fun f (Int Bool) Int) (assert (= (f true 1) 1))"
#guard fails "(declare-fun f (Int) Int) (assert (= f 1))"

/-! ## Datatypes -/

/-- A script about trees, lists of them, colors, and constants of these sorts. -/
def structural (rest : String) : String :=
  "(declare-datatypes ((Tree 0) (Trees 0)) (((node (label Int) (kids Trees)) (leaf))
    ((nil) (cons (head Tree) (tail Trees)))))
  (declare-datatype Color ((red) (green) (blue)))
  (declare-fun f (Color) Int) (declare-fun g (Tree) Int)
  (declare-const a Tree) (declare-const b Tree) (declare-const l Trees) (declare-const m Trees)
  (declare-const u Color) (declare-const v Color)" ++ rest ++ "(check-sat)"

-- Constructors are injective and different, and build all values.
#guard outputs (structural "(assert (= (cons a l) (cons b m))) (assert (not (= a b)))") ["unsat"]
#guard outputs (structural "(assert (= a leaf)) (assert (= a (node 1 l)))") ["unsat"]
#guard outputs (structural "(assert (not ((_ is node) a))) (assert (not (= a leaf)))") ["unsat"]
#guard outputs (structural "(assert (distinct u v red green))
  (assert (not (= u v))) (assert (not (= u blue)))") ["unsat"]
-- Selectors give the fields, also through other terms and arithmetic.
#guard outputs (structural "(assert (= l (cons a m))) (assert (not (= (head l) a)))") ["unsat"]
#guard outputs (structural "(assert (= a (node (+ (label a) 1) l)))") ["unsat"]
-- Values with one constructor and equal fields are equal.
#guard outputs (structural "(assert ((_ is cons) l)) (assert ((_ is cons) m))
  (assert (= (head l) (head m))) (assert (= (tail l) (tail m))) (assert (not (= l m)))") ["unsat"]
#guard outputs (structural "(assert ((_ is node) a)) (assert ((_ is node) b)) (assert (= (label a) 1))
  (assert (= (label b) (- 2 (label a)))) (assert (= (kids a) (kids b)))
  (assert (not (= (g a) (g b))))") ["unsat"]
-- The fields are equal because of two inequalities. No assertion needs the only equation between
-- the values, so the search has to ask for it.
#guard outputs "(declare-datatype K ((k (v Int)))) (declare-sort U 0) (declare-fun f (K) U)
  (declare-fun g (U) U) (declare-const a K) (declare-const b K) (declare-const p Bool)
  (assert (forall ((x U)) (! (= (g x) x) :pattern ((g x))))) (assert p) (assert (or p (= b a)))
  (assert (<= (v a) (v b))) (assert (<= (v b) (v a))) (assert (not (= (f a) (f b)))) (check-sat)"
  ["unsat"]
-- A function of a value that is one of several.
#guard outputs (structural "(assert (and (= (f red) 1) (= (f green) 1) (= (f blue) 1)))
  (assert (not (= (f u) 1)))") ["unsat"]
#guard outputs (structural "(assert (forall ((c Color)) (> (f c) 0))) (assert (< (f u) 0))") ["unsat"]
-- Nothing is known of a selector of another constructor, but it is a function.
#guard outputs (structural "(assert (= a leaf)) (assert (= b leaf))
  (assert (not (= (label a) (label b))))") ["unsat"]
#guard outputs (structural "(assert (= a leaf)) (assert (= (label a) 7))") ["sat"]
#guard outputs (structural "(assert (= (as nil Trees) (cons a l)))") ["unsat"]
-- A name can stand for another datatype after its scope ends, and a variable can hide it.
#guard outputs "(push) (declare-datatype D ((c) (d))) (assert (= c d)) (check-sat) (pop)
  (declare-datatype D ((d) (c (n Int)))) (assert (= (c 1) (c 2))) (check-sat)" ["unsat", "unsat"]
#guard outputs (structural "(assert (let ((red green)) (= red blue)))") ["unsat"]
-- A datatype can contain others that are declared before it, but it needs a value.
#guard outputs "(declare-datatype D ((c (n Int)))) (declare-datatype E ((e (s D) (t D))))
  (declare-const x E) (assert (= (s x) (c 1))) (assert (= (t x) (c 2))) (assert (= x (e (t x) (s x))))
  (check-sat)" ["unsat"]
#guard outputs "(declare-datatypes ((A 0) (B 0)) (((a (x B))) ((b) (c (y A))))) (declare-const z A)
  (assert (not (= z (a (x z))))) (check-sat)" ["unsat"]
#guard fails "(declare-datatype D ((c (n D))))"
#guard fails "(declare-datatypes ((A 0) (B 0)) (((a (x B))) ((b (y A)))))"
#guard fails "(declare-datatype D ())"
#guard fails "(declare-datatype D ((c) (c)))"
#guard fails "(declare-datatype D ((c (c Int))))"
#guard fails "(declare-datatypes ((A 0) (A 0)) (((a)) ((b))))"
#guard fails "(declare-datatypes ((A 0) (B 0)) (((a))))"
#guard fails "(declare-sort D 0) (declare-datatype D ((c)))"
#guard fails "(declare-const c Int) (declare-datatype D ((c)))"
#guard fails "(declare-datatype Int ((c)))"
#guard fails (structural "(assert (= (cons a) l))")
#guard fails (structural "(assert (= (cons l a) l))")
#guard fails (structural "(assert (= (head a) a))")
#guard fails (structural "(assert (= cons l))")
#guard fails (structural "(assert ((_ is f) u))")
#guard fails (structural "(assert ((_ is red) a))")
#guard fails (structural "(assert (= (as nil Color) l))")
#guard outputs "(declare-datatypes ((L 1)) ((par (T) ((nil) (cons (head T)))))) (check-sat)" ["unknown"]
-- Logos uses functions with such names for selectors of another constructor.
#guard outputs "(declare-fun @wrong_apply_sel_0_0 (Int) Int) (check-sat)" ["unknown"]
-- An older way to write a tester, unless the name is declared.
#guard outputs (structural "(assert (is-leaf a)) (assert (is-node a))") ["unsat"]
#guard fails (structural "(assert (is-leaf u))")
#guard outputs "(declare-fun is-c (Int) Bool) (declare-datatype D ((c) (d)))
  (assert (not (= (is-c 1) (is-c (+ 0 1))))) (check-sat)" ["unsat"]

-- No value contains itself, also through values of other datatypes.
#guard outputs (structural "(assert (= l (cons a l)))") ["unsat"]
#guard outputs (structural "(assert (= l (cons a m))) (assert (= m (cons b l)))") ["unsat"]
#guard outputs (structural "(assert (= a (node 1 (cons b (cons a l)))))") ["unsat"]
#guard outputs (structural "(assert ((_ is cons) l)) (assert ((_ is cons) m)) (assert (= (tail l) m))
  (assert (= (tail m) l))") ["unsat"]
#guard outputs (structural "(assert ((_ is cons) l)) (assert (= (head l) a)) (assert ((_ is node) a))
  (assert (= (kids a) l))") ["unsat"]
-- A selector of another constructor can give anything, also the value itself.
#guard outputs (structural "(assert (= l nil)) (assert (= (tail l) l))") ["sat"]
#guard outputs (structural "(assert (= (tail l) m)) (assert (= (tail m) l))") ["sat"]
#guard outputs (structural "(assert (= l (cons a m))) (assert (= m (cons a l)))") ["unsat"]
#guard outputs (structural "(assert (= l (cons a (cons b m)))) (assert (distinct a b leaf))
  (assert (distinct l m nil))") ["sat"]

/-! ## Division -/

/-- What the solver answers in few steps to a script about integers. -/
def dividing (rest : String) (lines : List String) : Bool :=
  Script.output ("(declare-const x Int) (declare-const y Int) (declare-const z Int)" ++ rest ++
    "(check-sat)") { steps := 100000 } == lines

#guard dividing "(assert (not (= y 0)))
  (assert (not (= x (+ (* (div x y) y) (mod x y)))))" ["unsat"]
#guard dividing "(assert (not (= y 0))) (assert (< (mod x y) 0))" ["unsat"]
#guard dividing "(assert (> y 0)) (assert (>= (mod x y) y))" ["unsat"]
#guard dividing "(assert (< y 0)) (assert (>= (mod x y) (- y)))" ["unsat"]
#guard dividing "(assert (<= 0 x)) (assert (< x y)) (assert (not (= (div x y) 0)))" ["unsat"]
#guard dividing "(assert (= x (- 40))) (assert (= y (- 7)))
  (assert (not (and (= (div x y) 6) (= (mod x y) 2))))" ["unsat"]
#guard dividing "(assert (= x 40)) (assert (= y 7)) (assert (= (div x y) 5))
  (assert (= (mod x y) z))" ["sat"]
-- Division by `0` is an unknown function of the other argument, and not the same for both.
#guard dividing "(assert (= x z)) (assert (not (= (div x 0) (div z 0))))" ["unsat"]
-- The divisor is a term, but it has a value.
#guard dividing "(assert (= y 64)) (assert (<= 0 z 63))
  (assert (not (= (mod (+ (* x 64) z) y) z)))" ["unsat"]
#guard dividing "(assert (= y 64)) (assert (<= 0 z 63))
  (assert (not (= (div (+ (* x y) z) y) x)))" ["unsat"]
-- The bound is about a term that equals a difference of two factors.
#guard outputs "(declare-fun f (Int Int) Int) (declare-const x Int) (declare-const y Int)
  (declare-const z Int) (assert (<= 0 z)) (assert (<= 1 (f y x))) (assert (= (f y x) (- y x)))
  (assert (not (<= (+ (* x z) z) (* y z)))) (check-sat)" ["unsat"]
#guard dividing "(assert (= x z)) (assert (= y 0)) (assert (not (= (mod x y) (mod z 0))))"
  ["unsat"]
#guard dividing "(assert (= (div 1 0) 5))" ["sat"]
#guard dividing "(assert (not (= (div 1 0) (mod 1 0))))" ["sat"]
-- An instance can divide by a literal.
#guard outputs "(declare-fun E (Int Int) Int) (declare-const x Int)
  (assert (forall ((x Int) (y Int)) (! (= (E x y) (div x y)) :pattern ((E x y)))))
  (assert (not (= (E (* 8 x) 8) x))) (check-sat)" ["unsat"]
#guard outputs "(declare-fun @div_by_zero (Int) Int) (check-sat)" ["unknown"]

-- Splits at fractions go towards `0`. In the other direction they never end.
#guard outputs "(declare-const x Int) (declare-const b Int) (declare-fun f (Int) Int)
  (assert (= (f b) 0)) (assert (= (mod (+ (* x 4) b) 4) 1)) (assert (= (mod b 4) 0)) (check-sat)"
  ["unsat"]

/-! ## Products that no term stands for -/

/-- A problem in which a quantified definition hides the multiplication. -/
def wrapped (rest : String) : String :=
  "(declare-fun Mul (Int Int) Int) (declare-fun Mod (Int Int) Int) (declare-const x Int)
  (declare-const y Int) (declare-const z Int) (declare-const u Int)
  (assert (forall ((x Int) (y Int)) (! (= (Mul x y) (* x y)) :pattern ((Mul x y)))))
  (assert (forall ((x Int) (y Int)) (! (= (Mod x y) (mod x y)) :pattern ((Mod x y)))))
  (assert " ++ rest ++ ") (check-sat)"

-- A factor that is itself a product.
#guard outputs (wrapped "(distinct (Mul x (Mul y z)) (Mul (Mul x y) z))") ["unsat"]
#guard outputs (wrapped "(and (= x (Mul y u)) (distinct (Mul x z) (Mul y (Mul u z))))") ["unsat"]
-- Between the products of two inequalities.
#guard outputs (wrapped "(and (< 0 x y) (< 0 z) (<= z u) (>= (Mul x z) (Mul y u)))") ["unsat"]
#guard outputs (wrapped "(and (< 0 x) (distinct (Mod x x) 0))") ["unsat"]
#guard outputs (wrapped "(and (<= 0 x) (< x y) (distinct (Mod x y) x))") ["unsat"]

/-! ## Multiples of one number -/

/-- A problem about multiples of a positive number `u`, for which `Mod x u` is `0`. -/
def multiples (rest : String) : String := wrapped s!"(and (< 0 u) {rest})"

#guard outputs (multiples "(distinct (Mod (Mul u z) u) 0)") ["unsat"]
#guard outputs (multiples "(= (Mod x u) 0) (= (Mod y u) 0) (< x y (+ x u))") ["unsat"]
#guard outputs (multiples "(distinct (Mod (+ x (Mul z u)) u) (Mod x u))") ["unsat"]
-- Three multiples together, one of them as a product of three terms.
#guard outputs (multiples "(= (Mod x u) 0) (= (Mod y u) 0) (distinct (Mod (+ x y) u) 0)") ["unsat"]
#guard outputs (multiples "(= (Mod x u) 0) (= (Mod y u) 0) (distinct (Mod (+ x (Mul z y)) u) 0)")
  ["unsat"]
#guard outputs "(declare-const n Int) (declare-const a Int) (declare-const b Int) (assert (< 0 n))
  (assert (= (mod a n) 0)) (assert (= (mod b n) 0)) (assert (< a b)) (assert (<= b (+ a n)))
  (check-sat)" ["sat"]
-- Without functions and divisions by a term, the search keeps no classes of equal terms.
#guard outputs "(declare-const n Int) (declare-const p Int) (declare-const q Int) (assert (< 0 n))
  (assert (< (* n p) (* n q))) (assert (< (* n q) (+ (* n p) n))) (check-sat)" ["unsat"]

/-! ## Real numbers -/

-- Without integers, a numeral is a real number. A quotient of literals is one too.
#guard outputs "(set-logic QF_LRA) (assert (= (+ 0.25 (/ 1 4)) 0.50)) (check-sat)" ["sat"]
-- An integer among real numbers stands for a real number.
#guard outputs "(declare-const n Int) (assert (< n (+ n 0.5))) (assert (= (to_real 2) 2.0))
  (assert (= (to_int (- 0.5)) (- 1))) (assert (is_int 3.0)) (assert (not (is_int 0.5)))
  (check-sat)" ["sat"]
#guard outputs "(declare-const x Real) (assert (= x 0.0)) (check-sat) (get-model)"
  ["sat", "(\n  (define-fun x () Real 0.0)\n)"]

/-- The answer for assertions about three real numbers, two integers and a function. -/
def real (assertions : String) : List String := Script.output (
  "(declare-const x Real) (declare-const y Real) (declare-const z Real) (declare-const n Int)
  (declare-const m Int) (declare-fun f (Real) Real)" ++ assertions ++ "(check-sat)")

#guard real "(assert (< x y)) (assert (< y x))" == ["unsat"]
-- Strict and other bounds in one sum, with fractions.
#guard real "(assert (< x y)) (assert (<= y (+ z 0.5))) (assert (<= (/ z 2) (- (/ x 2) (/ 1 4))))"
  == ["unsat"]
#guard real "(assert (<= x y)) (assert (<= y (+ z 0.5))) (assert (<= (/ z 2) (- (/ x 2) (/ 1 4))))"
  == ["sat"]
#guard real "(assert (< 0 (- z x) 0.001)) (assert (< x y z))" == ["sat"]
#guard real "(assert (= (* 3 x) 1)) (assert (= (* 2 y) (+ x 1))) (assert (distinct y (/ 2 3)))"
  == ["unsat"]
#guard real "(assert (= x (+ x 1)))" == ["unsat"]
#guard real "(assert (distinct x y z)) (assert (<= 0 x y z 0.001))" == ["sat"]
-- Equal arguments because of inequalities.
#guard real "(assert (<= x y)) (assert (<= y x)) (assert (distinct (f x) (f y)))" == ["unsat"]
#guard real "(assert (= (f x) 1)) (assert (= (f 0.5) 2)) (assert (<= (f y) (- x y) 0.5))
  (assert (= y 0))" == ["sat"]
-- Integers among real numbers.
#guard real "(assert (< 0 (* 2 n) 2))" == ["unsat"]
#guard real "(assert (< 0.5 n 1))" == ["unsat"]
#guard real "(assert (= (to_int x) 3)) (assert (< x 3))" == ["unsat"]
#guard real "(assert (< 0 (* 2 x) 1)) (assert (is_int x))" == ["unsat"]
#guard real "(assert (= (to_int x) 3)) (assert (> x 3.5)) (assert (not (is_int x)))" == ["sat"]
-- Products and quotients by a term with one value.
#guard real "(assert (= x 2.0)) (assert (= (* x y) 3.0)) (assert (> y 1.5))" == ["unsat"]
#guard real "(assert (= (/ x y) 3.0)) (assert (= y 2.0)) (assert (distinct x 6.0))" == ["unsat"]
-- Values that are roots of polynomials.
#guard outputs "(declare-const x Real) (declare-const root Real) (assert (= (* x x) 2.0)) (assert (> x 0.0))
  (assert (= (+ root 1.0) (* x x x))) (check-sat) (get-model)"
  ["sat", "(\n  (define-fun x () Real (witness ((root Real)) (and (<= (/ 1493278.0 1055907.0) root " ++
    "(/ 1055907.0 746639.0)) (= (+ 2.0 (* (- 1.0) root root)) 0.0))))\n" ++
    "  (define-fun root () Real (witness ((root_1 Real)) (and (<= (/ 135033.0 73852.0) root_1 " ++
    "(/ 160375.0 87712.0)) (= (+ 1.0 (* (- 1.0) x x x) root_1) 0.0))))\n)"]
#guard real "(assert (= (* x x x) 2)) (assert (= (* y y) x)) (assert (< 0.89 z (/ 1 y)))" == ["sat"]
#guard real "(assert (= (* x x x) 2)) (assert (= (* y y) x)) (assert (< 0.9 z (/ 1 y)))" == ["unsat"]
#guard real "(assert (= (* x x) 2)) (assert (= (* y y) 3)) (assert (< 3.14 (+ x y) 3.15))" == ["sat"]
#guard real "(assert (= (* x x) 2)) (assert (= (* y y) 3)) (assert (< 3.15 (+ x y)))" == ["unsat"]
#guard real "(assert (< (* x x) 0))" == ["unsat"]
-- Products of terms: signs, bounds and roots of squares.
#guard real "(assert (<= x 0)) (assert (>= y 0)) (assert (> (* x y) 0))" == ["unsat"]
#guard real "(assert (<= x 0)) (assert (>= y 0)) (assert (>= (* x y) 0))" == ["sat"]
#guard real "(assert (> x 2)) (assert (> y 3)) (assert (<= (* x y) 6))" == ["unsat"]
#guard real "(assert (> x 2)) (assert (> y 3)) (assert (<= (* x y) 6.01))" == ["sat"]
#guard real "(assert (= (* x x) 4)) (assert (> x 0)) (assert (distinct (f x) (f 2.0)))" == ["unsat"]
#guard real "(assert (< 1.99 (* x x) 2)) (assert (> x 0))" == ["sat"]
-- Squares of sums, and products of two inequalities.
#guard real "(assert (< (+ (* x x) (* y y)) (* 2 x y)))" == ["unsat"]
#guard real "(assert (<= (+ (* x x) (* y y)) (* 2 x y))) (assert (> x 1))" == ["sat"]
#guard real "(assert (> x y 0)) (assert (<= (* x x) (* y y)))" == ["unsat"]
-- An equation times a term.
#guard real "(assert (= (* x y) 1)) (assert (= (* x z) 1)) (assert (distinct y z))" == ["unsat"]
-- The same polynomial.
#guard real "(assert (distinct (* (+ x y) (- x y)) (- (* x x) (* y y))))" == ["unsat"]
-- A point on a circle, and a model with products.
#guard real "(assert (= (+ (* x x) (* y y)) 1)) (assert (< x y)) (assert (> x 0.5))" == ["sat"]
-- Quotients: one by `0` can have any value.
#guard real "(assert (distinct y 0)) (assert (distinct (* y (/ x y)) x))" == ["unsat"]
#guard real "(assert (distinct (* y (/ x y)) x))" == ["sat"]
#guard real "(assert (> (/ x y) 1)) (assert (> y 0)) (assert (<= x y))" == ["unsat"]
-- Integers among them.
#guard real "(assert (> (* x (to_real n)) 0)) (assert (< x 0)) (assert (>= n 0))" == ["unsat"]
#guard real "(assert (forall ((v Real)) (> (* v v) x))) (assert (> x 0))" == ["unsat"]
#guard real "(assert (forall ((v Real)) (>= (* v v) x)))" == ["sat"]
-- Quantifiers.
#guard real "(assert (forall ((z Real)) (< z x)))" == ["unsat"]
#guard real "(assert (forall ((z Real)) (=> (< x z) (< y z)))) (assert (< x y))" == ["unsat"]
#guard real "(assert (forall ((z Real)) (or (< z x) (> z y))))" == ["sat"]
#guard real "(assert (forall ((v Real) (w Real)) (=> (< v w) (exists ((u Real)) (< v u w)))))"
  == ["sat"]
#guard real "(assert (forall ((v Real) (w Real)) (=> (<= v w) (exists ((u Real)) (< v u w)))))"
  == ["unsat"]
-- The integer between a real number and the next one.
#guard real "(assert (forall ((z Real)) (exists ((k Int)) (and (<= k z) (< z (+ k 1))))))" == ["sat"]
#guard real "(assert (forall ((z Real)) (exists ((k Int)) (and (< k z) (< z (+ k 1))))))"
  == ["unsat"]

/-! ## Models with functions, declared sorts and datatypes -/

#guard outputs "(declare-sort U 0) (declare-fun f (U Int) U) (declare-const a U) (declare-const b U)
  (assert (not (= a b))) (assert (= (f a 0) b)) (assert (= (f a 3) a)) (check-sat) (get-model)"
  ["sat", "(\n  (define-fun a () U (as @0 U))\n  (define-fun b () U (as @1 U))\n" ++
    "  (define-fun f ((x0 U) (x1 Int)) U (ite (and (= x0 (as @0 U)) (= x1 3)) (as @0 U) (as @1 U)))\n)"]
#guard outputs "(declare-datatype L ((nil) (cons (head Int) (tail L)))) (declare-const x L)
  (assert ((_ is cons) x)) (assert (= (head (tail x)) 1)) (assert ((_ is cons) (tail x)))
  (assert ((_ is nil) (tail (tail x)))) (check-sat) (get-model)"
  ["sat", "(\n  (define-fun x () L (cons 0 (cons 1 nil)))\n)"]
-- A variable can have the name of a constructor, but a tester means the constructor.
#guard outputs "(declare-datatype D ((a) (b))) (assert (let ((b a)) ((_ is b) b))) (check-sat)"
  ["unsat"]
-- What a selector gives for a value of another constructor depends only on that value.
#guard outputs (structural "(assert (= (label a) 1)) (assert (= (label b) 2))
  (assert (not ((_ is node) a)))") ["sat"]
#guard outputs (structural "(assert (= (label a) 1)) (assert (= (label b) 2))
  (assert (not ((_ is node) a))) (assert (= a b))") ["unsat"]
-- There are three colors, and enough trees.
#guard outputs (structural "(assert (distinct a b (head l) (head m) (head (tail l))))
  (assert (distinct u v)) (assert (distinct (f u) (f v) (f blue)))") ["sat"]
-- The arguments of a function are only equal in the model, so it must have one value for them.
#guard outputs "(declare-fun f (Int) Int) (declare-const x Int) (declare-const y Int)
  (assert (= (+ x y) 4)) (assert (= (* 2 x) (+ y 2))) (assert (= (f x) (f y))) (check-sat)" ["sat"]
#guard outputs "(declare-fun f (Int) Int) (declare-const x Int) (declare-const y Int)
  (assert (= (+ x y) 4)) (assert (= (* 2 x) (+ y 2))) (assert (distinct (f x) (f y))) (check-sat)"
  ["unsat"]

/-! ## Quantifiers -/

#guard outputs "(declare-sort U 0) (declare-fun P (U) Bool) (declare-fun f (U) U) (declare-const a U)
  (assert (forall ((x U)) (! (=> (P x) (P (f x))) :pattern ((P x))))) (assert (P a))
  (assert (not (P (f (f a))))) (check-sat)" ["unsat"]
-- An element that shows that a quantifier is false.
#guard outputs "(declare-sort U 0) (declare-fun P (U) Bool) (declare-fun Q (U) Bool)
  (assert (forall ((x U)) (=> (P x) (Q x)))) (assert (exists ((x U)) (P x)))
  (assert (forall ((x U)) (not (Q x)))) (check-sat)" ["unsat"]
-- All `f (.. (f a))` are equal, so the pattern matches in one way. There are `20 ^ 20` ways to go
-- through the terms.
def nested (x : String) : String := (List.range 20).foldl (fun t _ => s!"(f {t})") x
#guard outputs (s!"(declare-sort U 0) (declare-fun P (U) Bool) (declare-fun f (U) U)
  (declare-const a U) (assert (= (f a) a)) (assert (P {nested "a"}))
  (assert (forall ((x U)) (! (not (P {nested "x"})) :pattern ((P {nested "x"}))))) (check-sat)")
  ["unsat"]
-- The quantifier inside gets its own instance, for a witness that depends on `a`.
#guard outputs "(declare-sort U 0) (declare-fun R (U U) Bool) (declare-const a U)
  (assert (forall ((x U)) (exists ((y U)) (R x y)))) (assert (forall ((y U)) (not (R a y))))
  (check-sat)" ["unsat"]
-- No pattern has both variables, and one is in none.
#guard outputs "(declare-fun P (Int) Bool) (declare-fun Q (Int) Bool) (assert (P 1)) (assert (Q 2))
  (assert (forall ((x Int) (y Int) (z Int)) (=> (P x) (Q y) (= x y)))) (check-sat)" ["unsat"]
-- Arithmetic says that the arguments are equal, and no equation does.
#guard outputs "(declare-fun f (Int) Int) (declare-const x Int) (declare-const y Int)
  (assert (<= x y)) (assert (<= y (+ x (f 0)))) (assert (= (f 0) 0)) (assert (distinct (f x) (f y)))
  (check-sat)" ["unsat"]
-- Every sort has an element, but this says no more than that.
#guard outputs "(declare-sort U 0) (assert (forall ((x U)) false)) (check-sat)" ["unsat"]
#guard outputs "(declare-sort U 0) (assert (forall ((x U)) (= x x))) (check-sat)" ["sat"]

-- The value of `x` does not matter in the first counterexample, but `R` needs it to be `a`.
#guard outputs "(declare-sort U 0) (declare-fun R (U U) Bool) (declare-const a U)
  (assert (forall ((x U)) (exists ((y U)) (R x y)))) (assert (forall ((y U)) (=> (R a y) (= y a))))
  (check-sat)" ["sat"]

/-! ## Quantifiers that hold in a model -/

def answer (script : String) : List String := Script.output s!"{script} (check-sat)"

/-! Integers alone, where instances follow the bounds of a counterexample. -/

#guard answer "(declare-const y Int) (assert (forall ((x Int)) (or (< x 3) (> x y))))" == ["sat"]
#guard answer "(declare-const y Int) (assert (forall ((x Int)) (or (< x y) (> x y))))" == ["unsat"]
#guard answer "(assert (not (forall ((x Int)) (distinct (+ x x) x))))" == ["sat"]
#guard answer "(assert (forall ((x Int)) (exists ((y Int)) (> y x))))" == ["sat"]
#guard answer "(assert (exists ((y Int)) (forall ((x Int)) (> y x))))" == ["unsat"]
#guard answer "(assert (forall ((x Int)) (exists ((y Int)) (or (= x (* 2 y)) (= x (+ 1 (* 2 y)))))))"
  == ["sat"]
#guard answer "(assert (forall ((x Int)) (exists ((y Int)) (= x (* 2 y)))))" == ["unsat"]
#guard answer "(assert (forall ((x Int)) (exists ((y Int)) (forall ((z Int))
  (or (< z x) (> z y) (= z x) (= z y) (< x z))))))" == ["sat"]

/-! Numbers that have no solution because they are integers. No bounds say so. -/

#guard answer "(declare-const a Int) (declare-const b Int) (declare-const z Int)
  (assert (= z (+ (* 8 a) (* 8 b)))) (assert (distinct (mod z 8) 0))" == ["unsat"]
#guard answer "(declare-const x Int) (declare-const y Int)
  (assert (< 0 (- (* 6 x) (* 9 y)) 3))" == ["unsat"]
#guard answer "(declare-const x Int) (declare-const y Int)
  (assert (< 0 (- (* 6 x) (* 9 y)) 4))" == ["sat"]
#guard answer "(declare-const z Int)
  (assert (exists ((a Int) (b Int)) (= z (+ (* 8 a) (* 8 b)))))
  (assert (forall ((c Int)) (distinct z (* 8 c))))" == ["unsat"]

/-! Functions, whose tables have a default. -/

#guard answer "(declare-fun f (Int) Int) (assert (forall ((x Int)) (>= (f x) 0)))
  (assert (= (f 3) 4)) (assert (distinct (f 5) 4))" == ["sat"]
#guard answer "(declare-fun f (Int) Int) (assert (forall ((x Int)) (= (f x) 0)))
  (assert (= (f 3) 4))" == ["unsat"]
#guard answer "(declare-fun P (Int) Bool) (declare-const c Int)
  (assert (forall ((x Int)) (=> (P x) (< x c)))) (assert (P 5)) (assert (not (P 4)))" == ["sat"]
#guard answer "(declare-fun g ((_ BitVec 8)) (_ BitVec 8))
  (assert (forall ((x (_ BitVec 8))) (bvult (g x) #x10))) (assert (= (g #x03) #x04))" == ["sat"]

/-! Declared sorts, which can have finitely many values, and datatypes. -/

#guard outputs "(declare-sort U 0) (declare-const c U) (assert (forall ((x U)) (= x c)))
  (check-sat) (get-model)"
  ["sat", "(\n  ; U has 1 value\n  (define-fun c () U (as @0 U))\n)"]
#guard answer "(declare-sort U 0) (declare-const c U) (declare-const d U) (assert (distinct c d))
  (assert (forall ((x U)) (or (= x c) (= x d))))" == ["sat"]
#guard answer "(declare-sort U 0) (declare-const c U) (declare-const d U) (assert (distinct c d))
  (assert (forall ((x U) (y U)) (= x y)))" == ["unsat"]
#guard answer "(declare-datatype L ((nil) (cons (head Int) (tail L)))) (declare-fun P (L) Bool)
  (declare-const l L) (assert (forall ((x L)) (=> (P x) ((_ is cons) x)))) (assert (P l))"
  == ["sat"]
#guard answer "(declare-datatype L ((nil) (cons (head Int) (tail L)))) (declare-fun P (L) Bool)
  (assert (forall ((x L)) (=> (P x) ((_ is cons) x)))) (assert (forall ((x L)) (P x)))"
  == ["unsat"]

/-! ## Shifts by terms, and masks -/

/-- A script about bit-vectors that are too wide to try all shifts, with a mask of `n` ones. -/
def shifts (formula : String) : String :=
  "(define-sort W () (_ BitVec 64)) (declare-const x W) (declare-const y W) (declare-const s W)
  (declare-const n W) (declare-const j W) (define-fun zero () W (_ bv0 64))
  (define-fun one () W (_ bv1 64)) (define-fun w () W (_ bv64 64))
  (define-fun ones ((n W)) W (bvsub (bvshl one n) one))
  (assert " ++ formula ++ ") (check-sat)"

#guard outputs (shifts "(and (bvult s w) (= (bvshl one s) zero))") ["unsat"]
#guard outputs (shifts "(= (bvshl one s) zero)") ["sat"]
-- A mask that clears the lowest bits, and two shifts that are one.
#guard outputs (shifts "(and (bvult s w)
  (distinct (bvand x (bvnot (ones s))) (bvshl (bvlshr x s) s)))") ["unsat"]
#guard outputs (shifts "(and (bvult zero s) (bvult s w)
  (distinct (bvlshr x s) (bvlshr (bvlshr x (bvsub s one)) one)))") ["unsat"]
-- Bit `j` of `n` ones that start at bit `s`. It is one if `s ≤ j < s + n`.
#guard outputs (shifts "(and (bvule s j) (bvult j w) (bvult n w) (bvult s w) (bvult j (bvadd s n))
  (distinct (bvand (bvshl (ones n) s) (bvshl one j)) (bvshl one j)))") ["unsat"]
#guard outputs (shifts "(and (bvult j w) (bvult n w) (bvuge (bvadd j n) w)
  (= (bvshl one j) (bvand (bvlshr x n) (bvshl one j))))") ["unsat"]
-- Two words that are the same at every position.
#guard outputs (shifts "(distinct (bvand x (bvor x y)) x)") ["unsat"]
#guard outputs (shifts "(distinct (bvand x (bvor x y)) y)") ["sat"]
-- Without its lowest one, a word has no bit in common with that one.
#guard outputs (shifts "(distinct (bvand x (bvsub (bvand x (bvneg x)) one)) zero)") ["unsat"]
#guard outputs (shifts "(distinct (bvadd (bvor x y) (bvand x y)) (bvadd x y))") ["unsat"]
#guard outputs (shifts "(distinct (bvadd (bvxor x y) (bvmul (_ bv2 64) (bvand x y)))
  (bvadd x y))") ["unsat"]
-- Sums in which nothing is carried, and one that can carry.
#guard outputs (shifts "(distinct (bvadd (bvand x (ones s)) (bvand x (bvnot (ones s)))) x)") ["unsat"]
#guard outputs (shifts "(distinct (bvand x (bvsub x one)) (bvsub x (bvand x (bvneg x))))") ["unsat"]
#guard outputs (shifts "(distinct (bvadd x y) (bvor x y))") ["sat"]
-- Three equations together, modulo `2 ^ 64`.
#guard outputs (shifts "(and (= y (bvsub n one)) (= j (bvadd s one)) (= s (bvor x y))
  (distinct (bvadd x (bvsub n (bvand x y))) j))") ["unsat"]

/-! ## Words put together from pieces -/

/-- A script about two bytes in a word. -/
def pieces (formula : String) : String :=
  "(define-sort W () (_ BitVec 64)) (declare-const x W) (declare-const y W)
  (declare-const a (_ BitVec 8)) (declare-const b (_ BitVec 8))
  (define-fun wide ((a (_ BitVec 8))) W ((_ zero_extend 56) a))
  (define-fun high ((a (_ BitVec 8))) W (bvshl (wide a) (_ bv8 64)))
  (define-fun two ((a (_ BitVec 8)) (b (_ BitVec 8))) W (bvor (high a) (wide b)))
  (assert " ++ formula ++ ") (check-sat)"

#guard outputs (pieces "(distinct (two a b) (bvadd (high a) (wide b)))") ["unsat"]
#guard outputs (pieces "(distinct (bvxor (wide b) (high a)) (two a b))") ["unsat"]
#guard outputs (pieces "(distinct (two a b) ((_ zero_extend 48) (concat a b)))") ["unsat"]
#guard outputs (pieces "(and (= (two a b) (two b a)) (distinct a b))") ["unsat"]
#guard outputs (pieces "(and (= (two a b) x) (= (two b a) y) (bvult x y) (bvult b a))") ["unsat"]
#guard outputs (pieces "(and (= (two a b) x) (bvugt x (_ bv65535 64)))") ["unsat"]
#guard outputs (pieces "(= (two a b) (_ bv65535 64))") ["sat"]
-- Pieces that have a bit in common, and a shift that loses bits.
#guard outputs (pieces "(distinct (bvor x (wide b)) (bvadd x (wide b)))") ["sat"]
#guard outputs (pieces "(distinct (bvor (bvand x (_ bv15 64)) (bvand y (_ bv8 64)))
  (bvadd (bvand x (_ bv15 64)) (bvand y (_ bv8 64))))") ["sat"]
#guard outputs (pieces "(distinct (bvlshr (bvshl x (_ bv8 64)) (_ bv8 64)) x)") ["sat"]
#guard outputs (pieces "(distinct (bvshl x (_ bv18446744073709551615 64)) (_ bv0 64))") ["unsat"]

/-! ## Masks as division -/

/-- A problem about the multiples of `2 ^ 25`, in which `low x` is the largest one up to `x`. -/
def aligned (formula : String) : String :=
  "(define-sort W () (_ BitVec 64)) (declare-const x W) (declare-const y W) (declare-const s W)
  (define-fun size () W (_ bv33554432 64)) (define-fun one () W (_ bv1 64))
  (define-fun low ((x W)) W (bvand x (bvnot (bvsub size one))))
  (assert " ++ formula ++ ") (check-sat)"

#guard outputs (aligned "(bvuge (bvsub x (low x)) size)") ["unsat"]
#guard outputs (aligned "(bvuge (bvsub x (low x)) (bvsub size one))") ["sat"]
#guard outputs (aligned "(and (bvult (low x) (low y)) (bvult (low y) (bvadd (low x) size)))") ["unsat"]
#guard outputs (aligned "(and (bvult (low x) (bvmul y size))
  (bvult (bvmul y size) (bvadd (low x) size)))") ["unsat"]
#guard outputs (aligned "(and (bvule (bvmul y size) x) (bvult x (bvadd (bvmul y size) size))
  (distinct (low x) (bvmul y size)))") ["unsat"]
#guard outputs (aligned "(and (bvult (bvmul y size) x) (bvule x (bvadd (bvmul y size) size))
  (distinct (low (bvsub x one)) (bvmul y size)))") ["unsat"]
#guard outputs (aligned "(and (bvule (bvmul y size) x) (bvule x (bvadd (bvmul y size) size))
  (distinct (low x) (bvmul y size)))") ["sat"]
-- The bits from 25 to 29, by a mask, by a shift and by extraction.
#guard outputs (aligned "(distinct (bvlshr (bvand x (bvmul (_ bv31 64) size)) (_ bv25 64))
  ((_ zero_extend 59) ((_ extract 29 25) x)))") ["unsat"]

/-! ## What Eremos does not support -/

#guard outputs "(declare-const x (Seq Int)) (check-sat)" ["unknown"]
#guard outputs "(declare-sort U 1) (check-sat)" ["unknown"]
#guard outputs "(declare-const x Int) (assert (= (sin x) 1)) (check-sat)" ["unknown"]
#guard outputs "(frobnicate) (check-sat)" ["unknown"]
#guard outputs "(set-option :global-declarations true) (check-sat)" ["unknown"]
-- It affects every later answer, also those after `pop`, until `reset`.
#guard outputs "(push) (declare-const r (Seq Int)) (pop) (check-sat) (reset-assertions)
  (check-sat) (reset) (check-sat)" ["unknown", "unknown", "sat"]
#guard outputs "(check-sat-assuming (z)) (check-sat)" ["unknown", "unknown"]
#guard outputs "(get-value (x)) (check-sat)" ["unsupported", "sat"]

/-! ## Arrays -/

/-- The answer for assertions about two arrays from integers to integers, one whose elements are
arrays, and four integers. -/
def array (assertions : String) : List String := Script.output (
  "(declare-const a (Array Int Int)) (declare-const b (Array Int Int))
  (declare-const c (Array Int (Array Int Int))) (declare-const i Int) (declare-const j Int)
  (declare-const x Int) (declare-const y Int) (declare-fun f ((Array Int Int)) Int)" ++
  assertions ++ "(check-sat)")

#guard array "(assert (distinct (select (store a i x) i) x))" == ["unsat"]
#guard array "(assert (< i j)) (assert (distinct (select (store a i x) j) (select a j)))" == ["unsat"]
#guard array "(assert (= b (store a i x))) (assert (< (select b j) (select a j))) (assert (< i j))"
  == ["unsat"]
#guard array "(assert (= (store a i x) (store b i y))) (assert (< (select a j) (select b j)))
  (assert (< j i))" == ["unsat"]
-- Arrays with the same elements are equal.
#guard array "(assert (distinct (store (store a i x) j y) (store (store a j y) i x)))
  (assert (distinct i j))" == ["unsat"]
#guard array "(assert (distinct (store a i (select a i)) a))" == ["unsat"]
#guard array "(assert (distinct (f (store (store a i x) i y)) (f (store a i y))))
  (assert (= (store a i y) (store (store a i x) i y)))" == ["unsat"]
#guard array "(assert (distinct a b)) (assert (forall ((k Int)) (= (select a k) (select b k))))"
  == ["unsat"]
#guard array "(assert (distinct (store c i (store (select c i) j (select (select c i) j))) c))"
  == ["unsat"]
#guard array "(assert (forall ((k Int)) (=> (<= 0 k) (= (select a k) 0)))) (assert (<= 0 i j))
  (assert (= b (store a i 1))) (assert (< (select b j) 0))" == ["unsat"]
-- Models.
#guard array "(assert (= b (store a i x))) (assert (< (select a j) (select b j)))" == ["sat"]
#guard array "(assert (distinct a b)) (assert (= (select a i) (select b i)))" == ["sat"]
#guard array "(assert (distinct (f a) (f b))) (assert (= (select a 0) (select b 0)))" == ["sat"]
#guard array "(assert (= (select c i) a)) (assert (= (select (select c j) 2) 5))
  (assert (= (select a 2) 4))" == ["sat"]
#guard array "(assert (forall ((k Int)) (= (select a k) 3)))" == ["sat"]
#guard array "(assert (= b (store a 5 8))) (assert (= (select a 5) 9))
  (assert (forall ((k Int)) (= (select b k) (ite (= k 5) 8 1))))" == ["sat"]
#guard array "(assert (forall ((k Int) (l Int)) (>= (select (select c k) l) 2)))" == ["sat"]
#guard array "(assert (not (forall ((d (Array Int Int)) (k Int)) (= (store d k 1) d))))" == ["sat"]
#guard outputs "(declare-const a (Array Int Int)) (declare-const m (Array (_ BitVec 2) Bool))
  (assert (= (select a (- 3)) 5)) (assert (= (select a 2) 1)) (assert (select m #b10)) (check-sat)
  (get-model)"
  ["sat", "(
  (define-fun a () (Array Int Int) (store (store ((as const (Array Int Int)) 0) 2 1) (- 3) 5))
  (define-fun m () (Array (_ BitVec 2) Bool) (store ((as const (Array (_ BitVec 2) Bool)) false) \
#b10 true))
)"]
-- Arrays in fields, which have to be different.
#guard outputs "(declare-datatype D ((mk (data (Array Int Int))) (nil))) (declare-const s D)
  (declare-const t D) (assert (distinct s t nil)) (check-sat)" ["sat"]
#guard outputs "(declare-const x Real) (assert (= (/ x 0.0) 6.0)) (check-sat)" ["sat"]
-- A datatype with an array.
#guard outputs "(declare-datatype R ((mk (data (Array Int Bool)) (size Int)))) (declare-const r R)
  (declare-const s R) (assert (= s (mk (store (data r) 3 true) (size r))))
  (assert (not (select (data s) 3))) (check-sat)" ["unsat"]
-- What is written is the array for the variable, or another one.
#guard array "(assert (forall ((d (Array Int Int))) (= x (select (select (store c i d) j) y))))"
  == ["sat"]
#guard array "(assert (forall ((d (Array Int Int))) (= x (select (select (store c i d) j) y))))
  (assert (= i j))" == ["unsat"]
#guard array "(assert (forall ((d (Array Int Int))) (= (select d 0) x)))" == ["unsat"]
#guard array "(declare-const d (Array Int (Array Int Int)))
  (assert (forall ((e (Array Int Int))) (distinct d (store c 4 e))))" == ["sat"]
#guard array "(declare-const d (Array Int (Array Int Int)))
  (assert (forall ((e (Array Int Int)) (z Int))
    (distinct d (store (store c 4 e) 5 (store (select c 5) 0 z)))))" == ["sat"]
#guard array "(declare-const d (Array Int (Array Int Int))) (assert (= (select c 7) (select d 7)))
  (assert (forall ((k Int)) (= (select c k) (select d k))))
  (assert (forall ((e (Array Int Int))) (distinct d (store c i e))))" == ["unsat"]
-- The index at which two arrays differ is not the one that is written, which nothing else says.
#guard answer "(declare-const c (Array (_ BitVec 8) (Array (_ BitVec 8) (_ BitVec 2))))
  (declare-const d (Array (_ BitVec 8) (Array (_ BitVec 8) (_ BitVec 2))))
  (declare-const u (_ BitVec 8))
  (assert (not (exists ((e (Array (_ BitVec 8) (_ BitVec 2)))) (= d (store c u e)))))" == ["sat"]
-- Memory where the block to write is one that a pointer in it says.
def pointers (rest : String) : List String := answer s!"
  (declare-const c (Array (_ BitVec 8) (Array (_ BitVec 8) (_ BitVec 8))))
  (declare-const d (Array (_ BitVec 8) (Array (_ BitVec 8) (_ BitVec 8))))
  (declare-const u (_ BitVec 8)) (declare-const v (_ BitVec 8))
  (declare-const s (_ BitVec 8)) (declare-const t (_ BitVec 8))
  (define-fun p () (_ BitVec 8) (select (select c u) v))
  (assert (forall ((e (Array (_ BitVec 8) (_ BitVec 8)))) (= p (select (select (store c p e) s) t))))
  {rest}"

#guard pointers "" == ["sat"]
#guard pointers "(assert (= p s))" == ["unsat"]
#guard pointers "(assert (distinct (select c s) (select d s)))
  (assert (forall ((e (Array (_ BitVec 8) (_ BitVec 8))))
    (= (select (select d u) v) (select (select (store d p e) s) t))))" == ["sat"]
-- A sort that is only the one of a field has values in a model too.
#guard answer "(declare-sort V 0) (declare-datatype M ((mk (code Int) (data V))))
  (declare-const a (Array Int M)) (declare-const u Int)
  (assert (forall ((x Int)) (or (= x u) (= (code (select a x)) 3))))
  (assert (= (code (select a u)) 4))" == ["sat"]
#guard answer "(declare-sort V 0) (declare-datatype M ((mk (code Int) (data V))))
  (declare-const a (Array Int M)) (declare-const b (Array Int M)) (declare-const u Int)
  (assert (forall ((x Int)) (distinct (select a x) (select b x))))
  (assert (= (code (select a u)) (code (select b u))))" == ["sat"]
#guard fails "(declare-const a (Array Int Real)) (assert (= (select a 0.5) 0.5))"
#guard fails "(declare-const a (Array Int Real)) (assert (= (store a 1 1) a))"

/-! ## Operators on bit-vectors next to functions -/

/-- The answer in few steps for assertions about two bit-vectors, two integers and functions. -/
def words (assertions : String) : List String := Script.output (
  "(declare-const u (_ BitVec 32)) (declare-const v (_ BitVec 32)) (declare-const m Int) (declare-const n Int)
  (declare-fun f (Int) (_ BitVec 32)) (declare-fun g (Int) (_ BitVec 32))" ++ assertions ++ "(check-sat)")
  { steps := 20000 }

-- No bit of a remainder has to be known to see that equal arguments make it equal.
#guard words "(assert (= u v)) (assert (= (bvurem u #x0000000a) (f m))) (assert (= (g n) (f m)))
  (assert (distinct (bvurem v #x0000000a) (g n)))" == ["unsat"]
#guard words "(assert (= u (f m))) (assert (= v (f n))) (assert (<= m n)) (assert (>= m n))
  (assert (distinct (bvudiv (g m) u) (bvudiv (g n) v)))" == ["unsat"]
#guard words "(assert (= u v)) (assert (= (bvurem u #x0000000a) (f m))) (assert (= (g n) (f m)))
  (assert (distinct (bvurem v #x0000000b) (g n)))" == ["sat"]

/-! ## Finite sets -/

/-- The answer for assertions about two sets of integers, one of Booleans, two integers and a Boolean. -/
def sets (assertions : String) : List String := Script.output (
  "(declare-const s (Set Int)) (declare-const t (Set Int)) (declare-const b (Set Bool))
  (declare-const x Int) (declare-const y Int) (declare-const p Bool)" ++ assertions ++ "(check-sat)")

#guard sets "(assert (set.member x (set.union s t)))" == ["sat"]
#guard sets "(assert (set.member x (set.union s t))) (assert (not (set.member x s)))
  (assert (not (set.member x t)))" == ["unsat"]
#guard sets "(assert (set.member x (set.minus s t))) (assert (= x y)) (assert (set.member y t))" == ["unsat"]
#guard sets "(assert (set.member x (set.inter s t))) (assert (not (set.member x t)))" == ["unsat"]
#guard sets "(assert (not (set.member y (set.insert x y s))))" == ["unsat"]
#guard sets "(assert (distinct (set.minus s (set.minus s t)) (set.inter s t)))" == ["unsat"]
#guard sets "(assert (distinct (set.minus s (set.minus s t)) t))" == ["sat"]
#guard sets "(assert (distinct (set.insert x 5 s) (set.insert 5 x s)))" == ["unsat"]
#guard sets "(assert (set.subset s t)) (assert (set.subset t s)) (assert (distinct s t))" == ["unsat"]
#guard sets "(assert (set.subset s t)) (assert (distinct s t))" == ["sat"]
#guard sets "(assert (= (set.singleton x) (set.singleton y))) (assert (< x y))" == ["unsat"]
#guard sets "(assert (set.is_empty (set.union s (set.singleton x))))" == ["unsat"]
-- A set that does not have one element is empty, or it has two.
#guard sets "(assert (not (set.is_singleton (set.insert x (set.singleton y)))))" == ["sat"]
#guard sets "(assert (not (set.is_singleton (set.insert x (set.singleton y))))) (assert (= x y))" == ["unsat"]
#guard sets "(assert (set.is_singleton (set.insert x (set.singleton y)))) (assert (< x y))" == ["unsat"]
#guard sets "(assert (set.member true b)) (assert (not (set.member false b)))
  (assert (not (set.is_singleton b)))" == ["unsat"]
-- Quantifiers over elements and over sets, where an instance is built from what the counterexample looks at.
#guard sets "(assert (forall ((k Int)) (= (set.member k s) (set.member k t)))) (assert (distinct s t))" == ["unsat"]
#guard sets "(assert (forall ((k Int)) (= (set.member k s) (< 0 k 3))))" == ["sat"]
#guard sets "(assert (forall ((z (Set Int))) (=> (set.member x z) (set.member y z)))) (assert (distinct x y))"
  == ["unsat"]
#guard answer "(declare-sort U 0) (assert (forall ((z (Set U))) (= z (as set.empty (Set U)))))" == ["unsat"]
#guard outputs "(declare-const s (Set Int)) (declare-const t (Set Int)) (assert (set.subset t s))
  (assert (set.member 2 t)) (assert (set.member (- 3) s)) (assert (not (set.member (- 3) t)))
  (check-sat) (get-model)" ["sat", "(
  (define-fun s () (Set Int) (set.union (set.singleton (- 3)) (set.singleton 2)))
  (define-fun t () (Set Int) (set.singleton 2))
)"]
-- Two elements have an order if they are values of a datatype, sets or arrays, and so do indices.
#guard answer "(declare-datatype D ((red) (mk (code Int) (rest D)))) (declare-const s (Set D))
  (assert (set.member red s)) (assert (set.member (mk 2 red) s)) (assert (set.member (mk 1 (mk 2 red)) s))
  (assert (set.member (mk 2 (mk 0 red)) s)) (assert (not (set.member (mk 1 red) s)))" == ["sat"]
#guard answer "(declare-const s (Set (Set Int))) (assert (set.member (set.singleton 1) s))
  (assert (set.member (as set.empty (Set Int)) s)) (assert (set.member (set.insert 1 (set.singleton 2)) s))
  (assert (not (set.member (set.singleton 2) s)))" == ["sat"]
#guard answer "(declare-datatype D ((red) (green) (blue))) (declare-const a (Array D Int))
  (assert (< (select a blue) (select a red) (select a green)))" == ["sat"]
-- Different values of a datatype can differ in a Boolean field.
#guard answer "(declare-datatype D ((mk (flag Bool) (elements (Set Int))))) (declare-const c D) (declare-const d D)
  (assert (distinct c d)) (assert (= (elements c) (elements d)))" == ["sat"]
-- The names of the operators are free, and the sorts have to fit.
#guard answer "(declare-fun set.member (Int Int) Bool) (assert (set.member 1 2))" == ["sat"]
#guard fails "(declare-const s (Set Int)) (assert (set.member s 1))"
#guard fails "(declare-const s (Set Int)) (assert (set.member 0.5 s))"
#guard fails "(declare-const s (Set Int)) (assert (set.is_empty 1))"
#guard fails "(declare-const s (Set Int)) (assert (= s (as set.empty Int)))"
#guard fails "(declare-const s (Set Int)) (assert (set.member 1 s s))"
#guard outputs "(declare-const s (Set Int)) (assert (= (set.card s) 1)) (check-sat)" ["unknown"]

/-! ## What names stand for in a definition

The body of a function has the meaning that it had where the function was defined. -/

def tester (assertion : String) : List String := Script.output (
  "(declare-datatypes ((L 0)) (((nil) (cons (head Int) (tail L)))))
  (define-fun t ((x L)) Bool (is-cons x)) (define-fun u ((x L)) Bool (t x))
  (declare-fun is-cons (L) Bool)" ++ assertion ++ "(check-sat)")

#guard tester "(assert (not (t (cons 1 nil))))" == ["unsat"]
#guard tester "(assert (not (u (cons 1 nil))))" == ["unsat"]
#guard tester "(assert (not (= (t (cons 1 nil)) (is-cons (cons 1 nil)))))" == ["sat"]
-- After a call, names have their new meaning again.
#guard tester "(assert (and (t (cons 1 nil)) (not (is-cons (cons 1 nil)))))" == ["sat"]
#guard outputs "(define-fun f ((x Real)) Int (to_int x)) (declare-fun to_int (Real) Int)
  (assert (distinct (f 1.5) 1)) (check-sat)" ["unsat"]
#guard outputs "(declare-const c Int) (define-const d Real 2.0) (push)
  (define-fun f ((x Int)) Bool (< d (+ x c))) (assert (f 1)) (assert (= c 1)) (check-sat) (pop)
  (define-fun f ((x Int)) Bool (= x c)) (assert (not (f c))) (check-sat)" ["unsat", "unsat"]
-- A body is checked where it is, also if the function is never called.
#guard fails "(define-fun f ((x Int)) Int (+ x true))"
#guard fails "(define-fun f ((x Int)) Bool x)"
#guard fails "(define-fun f ((x Int)) Int x) (define-fun g ((x Bool)) Int (f x))"
-- What Eremos does not know matters only where the function is called.
#guard outputs "(define-fun f ((x Int)) Int (+ x c)) (declare-const c Int) (assert false)
  (check-sat)" ["unsat"]
#guard outputs "(define-fun f ((x Int)) Int (+ x c)) (declare-const c Int) (assert (= (f 1) 2))
  (check-sat)" ["unknown"]

#guard outputs "(set-logic QF_UFLRA) (reset-assertions) (declare-fun f (Real) Real)
  (assert (= (f 1) 2)) (check-sat)" ["sat"]
#guard outputs "(declare-const x Real) (assert (distinct x 1 2)) (check-sat)" ["sat"]
#guard outputs "(declare-const x Real) (assert (distinct x 1 1.0)) (check-sat)" ["unsat"]
#guard outputs "(assert (= (_ bv1_0 8) (_ bv10 8))) (check-sat)" ["unknown"]

/-! ## Errors -/

#guard fails "(|assert| false)"

#guard fails "(assert"
#guard fails "(assert 1) (check-sat)"
#guard fails "(assert (not)) (check-sat)"
#guard fails "(check-sat) (declare-const x Int) (declare-const x Int) (check-sat)" ["sat"]
#guard fails "(declare-const and Bool)"
#guard fails "(define-fun f () Int true)"
#guard fails "(define-fun f ((x Int) (x Int)) Int x)"
#guard fails "(pop)"
#guard fails "(push) (pop 2)"
#guard fails "(assert true false)"
#guard fails "x"
#guard fails "(get-model)"
#guard fails "(assert false) (check-sat) (get-model)" ["unsat"]
-- A model is that of the last answer, if nothing has changed since.
#guard fails "(check-sat) (assert false) (get-model)" ["sat"]

end EremosTests.Script
