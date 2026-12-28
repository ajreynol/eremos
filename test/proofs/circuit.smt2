; Only the circuit engine refutes this. Its proof has a circuit for each operator, and thousands of learned clauses.
(set-logic QF_BV)
(declare-const x (_ BitVec 6))
(declare-const y (_ BitVec 6))
(assert (not (= y #b000000)))
(assert (not (= x (bvadd (bvmul (bvudiv x y) y) (bvurem x y)))))
(check-sat)
