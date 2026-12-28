; An equation of strings whose characters do not agree at some position, whatever the lengths are.
(set-logic QF_SLIA)
(declare-const s String)
(declare-const t String)
(declare-const u String)
(assert (= (str.++ s "ab" t) (str.++ s "b" u)))
(assert (or (= (str.len t) (str.len u)) (> (str.len t) (- (str.len u) 5))))
(check-sat)
