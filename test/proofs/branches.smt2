; A defined function and `let`, which Ethos expands, and a choice between two branches.
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(define-fun m ((a Int) (b Int)) Int (ite (<= a b) a b))
(assert (let ((z (m x y))) (or (> z x) (> (* 2 z) (+ x y)))))
(check-sat)
