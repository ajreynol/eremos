; Selectors, testers, and that a constructor builds different values from different arguments.
(set-logic ALL)
(declare-datatypes ((L 0)) (((nil) (cons (hd Int) (tl L)))))
(declare-const x L)
(declare-const y L)
(assert (= x (cons 3 y)))
(assert (or ((_ is nil) x) (= (hd x) 4) (not (= (tl x) y))))
(check-sat)
