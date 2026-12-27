; The variables of a quantifier in a `let` get other names than where it is used.
(set-logic UFLIA)
(declare-fun f (Int Int) Int)
(define-fun q () Bool (exists ((y Int)) (< (f y y) 0)))
(assert (forall ((x Int)) (let ((p (forall ((y Int) (z Int)) (= (f y z) y)))) (and p (> (f x 2) 5)))))
(assert (or q (forall ((x Int)) (and q (= x 1)))))
(check-sat)
