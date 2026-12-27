; A sum of strict and other inequalities between real numbers.
(set-logic QF_LRA)
(declare-const x Real)
(declare-const y Real)
(assert (and (< x y) (<= y (/ x 2)) (> x 0)))
(check-sat)
