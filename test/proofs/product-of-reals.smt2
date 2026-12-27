; A bound of a product that needs two pairs of bounds, each with a weight.
(set-logic QF_NRA)
(declare-const x Real)
(declare-const y Real)
(assert (and (>= x (- 1.0)) (<= x 2.0) (>= y (- 3.0)) (<= y 4.0)))
(assert (< (* x y) (- 6.5)))
(check-sat)
