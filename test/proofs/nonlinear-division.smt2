; Division by a term, where the quotient is not linear.
(set-logic QF_NIA)
(declare-const x Int)
(declare-const y Int)
(assert (> y 0))
(assert (or (< (mod x y) 0) (>= (mod x y) y) (not (= x (+ (* (div x y) y) (mod x y))))))
(check-sat)
