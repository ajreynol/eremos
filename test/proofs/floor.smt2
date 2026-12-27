; What `to_int` says.
(set-logic ALL)
(declare-const x Int)
(declare-const r Real)
(assert (> (to_real (to_int r)) r))
(check-sat)
