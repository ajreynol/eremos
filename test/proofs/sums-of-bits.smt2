; The number of a bit-vector as a sum of its bits, a part of a sum that is a disjunction, and a power of two that is
; not a literal.
(set-logic QF_BVLIA)
(declare-const a (_ BitVec 8))
(declare-const b (_ BitVec 4))
(declare-const c (_ BitVec 4))
(declare-const n Int)
(assert (= n (+
  (ite (= ((_ extract 0 0) a) #b0) 0 1)
  (ite (= ((_ extract 1 1) a) #b0) 0 2)
  (ite (= ((_ extract 2 2) a) #b0) 0 4)
  (ite (= ((_ extract 3 3) a) #b0) 0 8)
  (ite (= ((_ extract 4 4) a) #b0) 0 16)
  (ite (= ((_ extract 5 5) a) #b0) 0 32)
  (ite (= ((_ extract 6 6) a) #b0) 0 64)
  (ite (= ((_ extract 7 7) a) #b0) 0 128))))
(assert (or
  (and (= a (bvadd #x01 (concat (bvor b c) c))) (distinct (mod n 16) (mod (+ 1 (ubv_to_int c)) 16)))
  (distinct (bvurem a (bvshl #x01 #x03)) (bvand a (bvsub (bvshl #x01 #x03) #x01)))
  (> n 255)))
(check-sat)
