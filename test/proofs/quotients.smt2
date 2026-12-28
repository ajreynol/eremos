; Quotients and remainders by terms, a product without an overflow, and an integer as a bit-vector.
(set-logic QF_BVNIA)
(declare-const x Int)
(declare-const y Int)
(declare-const a (_ BitVec 16))
(declare-const b (_ BitVec 16))
(declare-const c (_ BitVec 8))
(assert (or
  (and (<= 0 x 20) (<= 3 y 5) (or (> (div x y) 6) (< (div x y) 0) (> (mod x y) 20)))
  (and (bvugt b #x0001) (bvugt (bvudiv a b) #x7fff))
  (and (bvugt b #x0000) (bvugt (bvurem a b) #x0fff) (bvult a #x1000))
  (bvugt (bvmul (concat #x00 c) (concat #x00 c)) #xfe01)
  (and (<= 3 x 7) (bvugt ((_ int_to_bv 8) x) #x07))))
(check-sat)
