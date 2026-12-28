; A witness for each of some nested quantifiers, where the formula of each one has those of the ones before.
(set-logic UF)
(declare-sort U 0)
(declare-fun p (U U) Bool)
(declare-fun q (U U) Bool)
(assert (not (forall ((x0 U)) (or (not (p x0 x0)) (q x0 x0) (forall ((x1 U)) (or (not (p x1 x0)) (q x1 x0) (forall ((x2 U)) (or (not (p x2 x1)) (q x2 x0) (forall ((x3 U)) (or (not (p x3 x2)) (q x3 x1) (forall ((x4 U)) (or (not (p x4 x3)) (q x4 x2) (forall ((x5 U)) (or (not (p x5 x4)) (q x5 x3) (forall ((x6 U)) (or (not (p x6 x5)) (q x6 x4) (forall ((x7 U)) (or (not (p x7 x6)) (q x7 x5) (forall ((x8 U)) (or (not (p x8 x7)) (q x8 x6) (forall ((x9 U)) (or (not (p x9 x8)) (q x9 x7) (forall ((x10 U)) (or (not (p x10 x9)) (q x10 x8) (forall ((x11 U)) (or (not (p x11 x10)) (q x11 x9) (p x11 x10)))))))))))))))))))))))))))
(check-sat)
