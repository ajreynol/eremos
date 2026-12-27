; What `div` and `mod` have to do with each other.
(set-logic ALL)
(declare-const x Int)
(declare-const r Real)
(assert (not (= (+ (* 7 (div x 7)) (mod x 7)) x)))
(check-sat)
