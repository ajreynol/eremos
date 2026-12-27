; incomplete: engine
; Only the circuit engine refutes this. Its refutations have no rules yet.
(set-logic QF_BV)
(declare-const x (_ BitVec 6))
(declare-const y (_ BitVec 6))
(assert (not (= (bvmul (bvadd x y) (bvadd x y)) (bvadd (bvmul x x) (bvmul #b000010 x y) (bvmul y y)))))
(check-sat)
