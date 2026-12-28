; Expressions that match no string together, one with a length that they do not have, and one for a part of a string.
(set-logic QF_SLIA)
(declare-const s String)
(declare-const t String)
(declare-const u String)
(assert (or
  (and (str.in_re s (re.+ (re.union (str.to_re "ab") (str.to_re "b"))))
    (str.in_re s (re.++ re.all (str.to_re "aa") re.all)))
  (and (str.in_re t (re.* (re.++ (re.range "0" "9") (str.to_re "-"))))
    (= (str.len t) 5))
  (and (not (str.in_re u (re.++ re.all (re.range "a" "c") re.all)))
    (str.contains u "cde"))))
(check-sat)
