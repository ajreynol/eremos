; Fields of bit-vectors that do not overlap, as numbers.
(set-logic ALL)
(declare-const x (_ BitVec 32))
(declare-const y (_ BitVec 32))
(define-fun packed () (_ BitVec 32) (bvor (bvand x #x000000ff) (bvshl (bvand y #x0000000f) #x00000008)))
(assert (= packed (bvadd (bvmul #x00000100 (bvand y #x0000000f)) #x0000002a)))
(assert (not (= ((_ extract 7 0) x) #x2a)))
(check-sat)
