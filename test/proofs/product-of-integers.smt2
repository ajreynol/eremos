; A lower bound of a product from bounds of the factors.
(set-logic QF_NIA)
(declare-const x Int)
(declare-const y Int)
(assert (>= x 2))
(assert (>= y 3))
(assert (<= (* x y) 5))
(check-sat)
