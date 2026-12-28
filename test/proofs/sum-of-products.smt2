; Products of real numbers: a sum of products of inequalities is false.
(set-logic QF_NRA)
(declare-const x Real)
(declare-const y Real)
(declare-const z Real)
(assert (< 0.0 x y))
(assert (< (* x z) (* y y)))
(assert (< (* y y) (* x x)))
(check-sat)
