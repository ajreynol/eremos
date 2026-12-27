; Reading an array after something was written to it.
(set-logic QF_ALIA)
(declare-const a (Array Int Int))
(declare-const i Int)
(declare-const j Int)
(assert (= (select (store a i 5) j) 6))
(assert (not (= (select a j) 6)))
(check-sat)
