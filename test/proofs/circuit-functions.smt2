; Circuits with functions and arrays: where two arguments are equal, so are the values.
(set-logic QF_AUFBV)
(declare-fun f ((_ BitVec 5)) (_ BitVec 5))
(declare-const a (Array (_ BitVec 5) (_ BitVec 5)))
(declare-const x (_ BitVec 5))
(declare-const y (_ BitVec 5))
(define-fun z () (_ BitVec 5) (bvadd (bvmul (bvand x y) (bvor x y)) (bvmul (bvand x (bvnot y)) (bvand y (bvnot x)))))
(assert (not (= (bvadd (f z) (select (store a z #b00001) (bvmul x y))) (bvadd #b00001 (f (bvmul x y))))))
(check-sat)
