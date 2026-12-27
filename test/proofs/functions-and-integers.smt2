; A pattern, and a sum of inequalities about terms with functions.
(set-logic UFLIA)
(declare-fun f (Int) Int)
(declare-const n Int)
(assert (forall ((x Int)) (! (> (f x) x) :pattern ((f x)))))
(assert (< (f (+ n 1)) (- n 2)))
(check-sat)
