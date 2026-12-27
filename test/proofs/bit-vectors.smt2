; incomplete: read, Op.eq
; Bit-vectors as numbers, and an operator whose arguments are known.
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(declare-const y (_ BitVec 8))
(assert (bvult x y))
(assert (or (bvule y x) (= #x03 (bvadd #x01 #x01))))
(check-sat)
