import Eremos.Script

/-!
# Tests of quantifiers that take turns

Formulas about real numbers and Booleans, which `Eremos/Cover/Game.lean` finds strategies for. Each of them
is also asked with `not`, so that both players have to win.
-/

namespace EremosTests.Game

open Eremos

def answer (declarations assertion : String) : List String :=
  Script.output (declarations ++ "(assert " ++ assertion ++ ")(check-sat)")

/-- The formula has no constants, and it is true or false. -/
def isTrue (formula : String) : Bool :=
  answer "" formula == ["sat"] && answer "" ("(not " ++ formula ++ ")") == ["unsat"]
def isFalse (formula : String) : Bool :=
  answer "" formula == ["unsat"] && answer "" ("(not " ++ formula ++ ")") == ["sat"]

/-! ## Who chooses last matters -/

#guard isTrue "(forall ((x Real)) (exists ((y Real)) (< x y)))"
#guard isFalse "(exists ((y Real)) (forall ((x Real)) (< x y)))"
#guard isTrue "(forall ((x Real)) (exists ((y Real)) (forall ((z Real)) (or (< z y) (< x z)))))"
#guard isFalse "(forall ((x Real)) (exists ((y Real)) (forall ((z Real)) (or (< z y) (< y z)))))"
#guard isTrue "(forall ((x Real)) (exists ((y Real)) (forall ((z Real)) (exists ((w Real))
  (and (= (+ y w) z) (<= (* 2.0 x) y))))))"
#guard isFalse "(forall ((x Real)) (exists ((y Real)) (forall ((z Real)) (exists ((w Real))
  (and (= (+ y w) z) (<= (* 2.0 x) y) (< w 0.0))))))"
#guard isTrue "(forall ((a Real)) (exists ((b Real)) (forall ((c Real)) (exists ((d Real)) (forall ((e Real))
  (exists ((f Real)) (and (< a b) (< c d) (< e f) (< (+ a c) (+ b d)))))))))"
#guard isFalse "(forall ((a Real)) (exists ((b Real)) (forall ((c Real)) (exists ((d Real)) (forall ((e Real))
  (exists ((f Real)) (and (< a b) (< c d) (= f e) (< (+ e d) (+ b f)))))))))"

/-! ## Several bounds, of which the closest one changes -/

#guard isTrue "(forall ((a Real) (b Real) (c Real)) (exists ((m Real)) (and (<= a m) (<= b m) (<= c m)
  (or (= a m) (= b m) (= c m)))))"
#guard isFalse "(forall ((a Real) (b Real) (c Real)) (exists ((m Real)) (and (<= a m) (<= b m) (<= c m)
  (or (= a m) (= b m)))))"
#guard isTrue "(forall ((a Real) (b Real) (c Real) (d Real)) (= (and (< a c) (< a d) (< b c) (< b d))
  (exists ((m Real)) (and (< a m) (< b m) (< m c) (< m d)))))"
#guard isFalse "(forall ((a Real) (b Real) (c Real) (d Real)) (= (and (<= a c) (< a d) (< b c) (< b d))
  (exists ((m Real)) (and (< a m) (< b m) (< m c) (< m d)))))"

/-! ## Other forms -/

-- Variables that do not occur, names that hide others, Booleans, and quantifiers inside.
#guard isTrue "(forall ((x Real) (u Real)) (exists ((v Real)) (forall ((u Real)) (exists ((y Real)) (= y (+ x u))))))"
#guard isTrue "(forall ((x Real)) (exists ((p Bool)) (= p (exists ((x2 Real)) (and (< x x2) (< x2 0.0))))))"
#guard isFalse "(exists ((p Bool)) (forall ((x Real)) (= p (exists ((x2 Real)) (and (< x x2) (< x2 0.0))))))"
#guard isTrue "(forall ((x Real)) (xor (forall ((y Real)) (=> (< y 1.0) (< y x))) (exists ((y Real)) (< x y 1.0))))"
#guard isTrue "(forall ((x Real)) (exists ((y Real)) (= (ite (< x 0.0) (- x) x) (/ y 3.0))))"
#guard isFalse "(forall ((x Real)) (exists ((y Real)) (and (< y 0.0) (= (ite (< x 0.0) (- x) x) (/ y 3.0)))))"

-- Constants get values.
def constants : String := "(declare-const r Real) (declare-const s Real) (declare-const p Bool)"
#guard answer constants "(forall ((x Real)) (exists ((y Real)) (and (< r y) (=> (< x s) (< x y s)))))" == ["sat"]
#guard answer constants "(and (< s r) (forall ((x Real)) (exists ((y Real)) (and (< r y) (=> (< x s) (< x y s))))))"
  == ["unsat"]
#guard answer constants "(and p (forall ((x Real)) (= (< x 3.0) (exists ((y Real)) (and p (< x y r))))))" == ["sat"]
#guard Script.output (constants ++ "(assert (forall ((x Real)) (= (< x 3.0) (exists ((y Real)) (and p (< x y r))))))
  (check-sat) (get-model)") ==
  ["sat", "(\n  (define-fun p () Bool true)\n  (define-fun r () Real 3.0)\n  (define-fun s () Real 0.0)\n)"]

/-! ## A sum of one variable -/

#guard answer constants "(= (+ r r) 1.0)" == ["sat"]
#guard answer constants "(and (< 2.0 (+ r r)) (< (- (* 3.0 r) r) 2.5))" == ["sat"]
#guard answer constants "(and (< 2.0 (+ r r)) (< r 1.0))" == ["unsat"]
-- The engine for covers alone can do that too.
#guard Script.output (constants ++ "(assert (= (+ r r) 1.0)) (check-sat)") { engine := some "cover" } == ["sat"]

end EremosTests.Game
