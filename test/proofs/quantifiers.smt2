; Instances of quantifiers, and a term for a value that exists.
(set-logic UF)
(declare-sort U 0)
(declare-fun r (U U) Bool)
(assert (forall ((x U) (y U) (z U)) (=> (and (r x y) (r y z)) (r x z))))
(assert (forall ((x U)) (exists ((y U)) (r x y))))
(assert (forall ((x U) (y U)) (=> (r x y) (r y x))))
(assert (exists ((x U)) (not (r x x))))
(check-sat)
