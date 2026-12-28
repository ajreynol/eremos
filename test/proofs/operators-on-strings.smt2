; Parts, places, replacing, codes and numbers of strings that are not given.
(set-logic QF_SLIA)
(declare-const s String)
(declare-const t String)
(declare-const n Int)
(assert (or
  (and (str.contains s t) (> (str.len t) (str.len s)))
  (and (= (str.indexof s t 2) 4) (< (str.len s) 4))
  (and (not (str.contains s "x")) (not (= (str.replace s "x" t) s)))
  (and (= (str.to_code (str.at s n)) 65) (not (= (str.at s n) "A")))
  (and (= n 7) (= (str.from_int n) (str.substr "abc" 0 n)))
  (and (= (str.to_int s) 12) (= (str.len s) 1))
  (and (> (str.len (str.substr s n 3)) 0) (< n 0))))
(check-sat)
