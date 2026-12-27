; Operators on strings that are given, and one on a string that is not.
(set-logic QF_SLIA)
(declare-const s String)
(declare-const n Int)
(assert (= n (str.indexof (str.++ "ab" "cab") "ab" 1)))
(assert (=> (str.in_re "aab" (re.++ (re.* (str.to_re "a")) (re.range "b" "d"))) (= (str.len s) n)))
(assert (or (= (str.len s) (str.to_int "04")) (str.< "b" "ab") (= (str.replace "xyx" "x" "") "xy")))
(check-sat)
