import Eremos.Script

/-!
# Tests of strings and regular expressions

Each operator of SMT-LIB has a value for some literals, also at the ends of a string.
-/

namespace EremosTests.Text

open Eremos

/-- Evaluation shows that each of these is true. -/
def holds (assertions : List String) : Bool :=
  Script.output (String.join (assertions.map ("(assert " ++ · ++ ")")) ++ "(check-sat)") == ["sat"]

/-! ## Escapes, lengths and parts -/

#guard holds [
  "(= (str.++ \"ab\" \"\" \"c\") \"abc\")",
  "(= (str.len \"a\\u{62}\\u0063\\u{1F600}\\x\") 6)",
  "(= (str.len \"\\u{2FFFF}\\u{30000}\") 10)",
  "(= \"a\"\"b\" (str.++ \"a\" (str.++ \"\\u{22}\" \"b\")))",
  "(= (str.substr \"hello\" 1 3) \"ell\")",
  "(= (str.substr \"hello\" 3 10) \"lo\")",
  "(= (str.substr \"hello\" (- 1) 3) \"\")",
  "(= (str.substr \"hello\" 5 1) (str.substr \"hello\" 1 0) \"\")",
  "(= (str.at \"abc\" 2) \"c\")",
  "(= (str.at \"abc\" 3) (str.at \"abc\" (- 1)) \"\")"]

/-! ## Finding and replacing -/

#guard holds [
  "(str.prefixof \"ab\" \"abc\")",
  "(not (str.prefixof \"abc\" \"ab\"))",
  "(str.suffixof \"bc\" \"abc\")",
  "(not (str.suffixof \"ab\" \"abc\"))",
  "(str.suffixof \"\" \"\")",
  "(str.contains \"abc\" \"bc\")",
  "(str.contains \"abc\" \"\")",
  "(not (str.contains \"\" \"a\"))",
  "(= (str.indexof \"abcabc\" \"c\" 0) 2)",
  "(= (str.indexof \"abcabc\" \"c\" 3) 5)",
  "(= (str.indexof \"abc\" \"\" 3) 3)",
  "(= (str.indexof \"abc\" \"\" 4) (str.indexof \"abc\" \"a\" (- 1)) (- 1))",
  "(= (str.indexof \"abc\" \"a\" 1) (- 1))",
  "(= (str.replace \"abab\" \"b\" \"cc\") \"accab\")",
  "(= (str.replace \"ab\" \"\" \"x\") \"xab\")",
  "(= (str.replace \"ab\" \"c\" \"x\") \"ab\")",
  "(= (str.replace_all \"aaa\" \"aa\" \"b\") \"ba\")",
  "(= (str.replace_all \"abab\" \"ab\" \"abab\") \"abababab\")",
  "(= (str.replace_all \"ab\" \"\" \"x\") \"ab\")"]

/-! ## Characters and numbers -/

#guard holds [
  "(= (str.to_code \"a\") 97)",
  "(= (str.to_code \"ab\") (str.to_code \"\") (- 1))",
  "(= (str.from_code 97) \"a\")",
  "(= (str.from_code 196607) \"\\u{2FFFF}\")",
  "(= (str.from_code 196608) (str.from_code (- 1)) \"\")",
  "(= (str.to_int \"0123\") 123)",
  "(= (str.to_int \"\") (str.to_int \"-1\") (str.to_int \"1a\") (- 1))",
  "(= (str.from_int 120) \"120\")",
  "(= (str.from_int (- 5)) \"\")",
  "(str.is_digit \"7\")",
  "(not (or (str.is_digit \"a\") (str.is_digit \"77\") (str.is_digit \"\")))",
  "(str.< \"a\" \"ab\" \"b\")",
  "(not (or (str.< \"b\" \"ab\") (str.< \"a\" \"a\")))",
  "(str.<= \"\" \"\" \"a\" \"a\" \"ab\")",
  "(= (ite (str.< \"a\" \"b\") \"c\" \"d\") \"c\")",
  "(distinct \"a\" \"b\" \"ab\")",
  "(= (_ char #x41) \"A\")"]

/-! ## Regular expressions -/

#guard holds [
  "(str.in_re \"abab\" (re.* (str.to_re \"ab\")))",
  "(not (str.in_re \"aba\" (re.* (str.to_re \"ab\"))))",
  "(not (str.in_re \"\" (re.+ (str.to_re \"ab\"))))",
  "(str.in_re \"\" (re.opt (str.to_re \"ab\")))",
  "(str.in_re \"b\" (re.range \"a\" \"c\"))",
  "(not (str.in_re \"b\" (re.range \"c\" \"a\")))",
  "(not (str.in_re \"b\" (re.range \"ab\" \"c\")))",
  "(str.in_re \"ac\" (re.++ (re.union (str.to_re \"a\") (str.to_re \"b\")) re.allchar))",
  "(not (str.in_re \"ab\" re.allchar))",
  "(str.in_re \"ab\" (re.inter re.all (re.comp (str.to_re \"a\"))))",
  "(not (str.in_re \"a\" (re.diff re.all (str.to_re \"a\"))))",
  "(not (str.in_re \"\" re.none))",
  "(str.in_re \"aaa\" ((_ re.^ 3) (str.to_re \"a\")))",
  "(str.in_re \"aaa\" ((_ re.loop 2 3) (str.to_re \"a\")))",
  "(not (str.in_re \"aaaa\" ((_ re.loop 2 3) (str.to_re \"a\"))))",
  "(not (str.in_re \"aa\" ((_ re.loop 3 2) (str.to_re \"a\"))))",
  "(= (str.replace_re \"xaab\" (re.+ (str.to_re \"a\")) \"c\") \"xcab\")",
  "(= (str.replace_re \"xy\" (re.* (str.to_re \"a\")) \"c\") \"cxy\")",
  "(= (str.replace_re_all \"aabxa\" (re.+ (str.to_re \"a\")) \"c\") \"ccbxc\")",
  "(= (str.replace_re_all \"xy\" (re.* (str.to_re \"a\")) \"c\") \"xy\")",
  "(= (str.indexof_re \"xaab\" (re.+ (str.to_re \"a\")) 0) 1)",
  "(= (str.indexof_re \"xaab\" (re.+ (str.to_re \"a\")) 2) 2)",
  "(= (str.indexof_re \"xaab\" (re.+ (str.to_re \"a\")) 3) (- 1))",
  "(= (re.* (re.* (str.to_re \"a\"))) (re.* (str.to_re \"a\")))",
  "(= (re.inter (re.* (str.to_re \"ab\")) (re.+ (str.to_re \"a\"))) re.none)"]

-- The other way round, some character is one too many.
#guard Script.output "(assert (= (str.len \"ab\") 3)) (check-sat)" == ["unsat"]
#guard Script.output "(assert (str.in_re \"ab\" (re.+ (str.to_re \"a\")))) (check-sat)" == ["unsat"]

/-! ## Known strings -/

-- Different literals are different, and what is known of the arguments gives the value.
#guard Script.output "(declare-const x String) (assert (= x \"a\")) (assert (= x \"b\"))
  (check-sat)" == ["unsat"]
#guard Script.output "(declare-const x String) (declare-const y String) (assert (= x y))
  (assert (= y \"ab\")) (assert (= (str.len x) 3)) (check-sat)" == ["unsat"]
#guard Script.output "(declare-const x String) (declare-const b Bool)
  (assert (= x (ite b \"a\" \"b\"))) (assert (distinct x \"a\")) (assert (distinct x \"b\"))
  (check-sat)" == ["unsat"]

/-! ## Strings that are not known -/

/-- What the solver says of assertions about three strings and an integer. -/
def answer (asserts : String) : List String :=
  Script.output ("(declare-const x String) (declare-const y String) (declare-const z String)
    (declare-const i Int) " ++ asserts ++ " (check-sat)")

-- Lengths, characters, parts, occurrences, codes and numbers are looked for together.
#guard [
  "(assert (= x (str.++ y \"ab\" z)))(assert (= (str.len x) 5))",
  "(assert (str.in_re x (re.+ (str.to_re \"ab\"))))(assert (> (str.len x) 5))",
  "(assert (distinct x y))(assert (= (str.len x) (str.len y) 1))",
  "(assert (= (str.indexof x \"ab\" 0) 3))",
  "(assert (str.contains x \"ab\"))(assert (not (str.contains x \"abc\")))(assert (= (str.len x) 6))",
  "(assert (= (str.replace x \"a\" \"bb\") \"bbc\"))(assert (distinct x \"bbc\"))",
  "(assert (= (str.to_int x) 42))(assert (= (str.len x) 4))",
  "(assert (= x (str.from_int i)))(assert (> i 5))(assert (= (str.len x) 2))",
  "(assert (> (str.to_code x) (str.to_code y)))(assert (= (str.len y) 1))",
  "(assert (str.contains (str.++ x \"q\" y) \"zqz\"))"].all (answer · == ["sat"])

#guard [
  "(assert (= (str.++ \"a\" x) (str.++ x \"b\")))(assert (< (str.len x) 4))",
  "(assert (= (str.++ x \"a\") (str.++ y \"b\")))",
  "(assert (str.in_re x (re.+ (str.to_re \"ab\"))))(assert (= (str.len x) 5))",
  "(assert (str.in_re x (re.+ (str.to_re \"ab\"))))(assert (str.in_re x (re.+ (str.to_re \"a\"))))",
  "(assert (distinct x y))(assert (= (str.len x) (str.len y)))(assert (= (str.++ x z) (str.++ y z)))",
  "(assert (= (str.indexof x \"ab\" 0) 3))(assert (= (str.substr x 1 2) \"ab\"))",
  "(assert (str.contains x \"abc\"))(assert (not (str.contains x \"b\")))",
  "(assert (= (str.to_int x) 42))(assert (= (str.len x) 1))",
  "(assert (str.prefixof x y))(assert (str.prefixof y x))(assert (distinct x y))",
  "(assert (= (str.to_code x) (str.to_code y)))(assert (= (str.len x) (str.len y) 1))(assert (distinct x y))",
  "(assert (= (str.at x 0) \"a\"))(assert (= (str.at x 1) \"b\"))(assert (= x (str.++ \"a\" y)))(assert (str.prefixof \"c\" y))",
  "(assert (= x (str.++ x y)))(assert (distinct y \"\"))"].all (answer · == ["unsat"])

-- The empty string is found right behind the last character, where there is none.
#guard answer "(assert (= y \"\")) (assert (= (str.len x) 2))
  (assert (distinct (str.indexof x y (str.len x)) 2))" == ["unsat"]
-- A string that only occurs below a quantifier has no length in the search.
#guard answer "(declare-const b Bool)
  (assert (exists ((u String) (v String)) (exists ((u String)) (=> (= v \"ba\") (= u \"b\")))))
  (assert (or b (forall ((u String)) b)))" == ["sat"]

-- Without bounds for the lengths, there is a longer string for each wrong assumption.
#guard answer "(define-fun p () Int (+ (str.indexof x \"V\" 0) 1))
  (define-fun u () String (str.replace (str.substr x 0 p) \"V\" \"v\"))
  (define-fun v () String (str.++ u (str.substr x p (- (str.len x) p))))
  (define-fun q () Int (+ (str.indexof v \"W\" 0) 1))
  (assert (str.contains x \"V\")) (assert (str.contains v \"W\"))
  (assert (str.contains (str.substr v q (- (str.len v) q)) \"W\"))" == ["sat"]

-- The indices of arrays can be strings, and the element at all others need not be the default of its sort.
#guard ["(assert (= (select a \"\") 1)) (assert (= (select a \"0a\") 2)) (assert (= (select a \"0\") 3))",
  "(assert (= a (store (store a x 1) y 2))) (assert (= (select a \"ab\") 5))",
  "(assert (= (select a x) 3)) (assert (= (select a y) 4)) (assert (str.prefixof x y))"].all fun t =>
    answer ("(declare-const a (Array String Int)) " ++ t) == ["sat"]
#guard answer "(declare-const a (Array String Int)) (assert (= a (store (store a x 1) y 2))) (assert (= x y))
  (assert (= (select a x) 1))" == ["unsat"]

-- A string that stands for a known number is made of its digits, with any zeros before them.
#guard ["(assert (= (str.to_int x) 6)) (assert (str.prefixof \"11\" x))",
  "(assert (= (str.to_int x) 42)) (assert (str.contains x \"3\"))",
  "(assert (= (str.to_int (str.++ x \"5\")) 124))"].all fun t => answer t == ["unsat"]
#guard answer "(assert (= (str.to_int x) 42)) (assert (str.prefixof \"00\" x))" == ["sat"]

-- Terms that always are the same make others the same, for strings of any length.
#guard ["(distinct (str.contains x (str.replace \"A\" \"A\" y)) (str.contains x y))",
  "(distinct (str.contains (str.++ x \"\") y) (str.contains x (str.++ \"\" y)))",
  "(distinct (str.replace x (str.replace y \"\" z) \"B\") (str.replace x (str.++ z y) \"B\"))",
  "(distinct (str.replace x y y) (str.substr x 0 (str.len x)))",
  "(distinct (str.from_int (+ i 1)) (str.from_int (+ 1 i 0)))",
  "(str.contains (str.from_int i) \"A\")"].all fun t => answer s!"(assert {t})" == ["unsat"]

-- The ends of the sides have the same strings and as many characters, but not the same ones.
#guard answer "(assert (= (str.++ x \"deb\" y z) (str.++ y \"bcd\" x \"a\")))" == ["unsat"]

-- Long strings are made of shortest ones for the parts of their expression.
def repeated (rest : String) : String := s!"(assert (= z (str.++ x y))) (assert (str.in_re x (re.++
  (re.+ re.allchar) ((_ re.loop 400 400) (re.inter (re.+ re.allchar) (re.* (str.to_re \" \"))))
  (str.to_re \"@\")))) {rest}"
#guard answer (repeated "(assert (str.in_re y (re.+ (str.to_re \"@\"))))") == ["sat"]
#guard answer (repeated "(assert (str.in_re y (re.inter (str.to_re \"@\") (re.* (str.to_re \"ab\")))))
  (assert (<= 1 (str.len y)))") == ["unsat"]

-- Expressions for a string and for its parts only fit together for some lengths of the parts.
def abc (rest : String) : String := s!"(assert (str.in_re x (re.* (re.range \"a\" \"b\"))))
  (assert (str.in_re (str.++ x y) (re.++ ((_ re.^ 20) (str.to_re \"ab\")) (re.* (str.to_re \"c\"))))) {rest}"
#guard answer (abc "(assert (> (str.len x) 40))") == ["unsat"]
#guard answer (abc "(assert (= (str.len x) 40)) (assert (= (str.len y) 3))") == ["sat"]
#guard answer "(assert (str.in_re x (re.* (str.to_re \"a\")))) (assert (str.in_re y (re.* (str.to_re \"b\"))))
  (assert (str.in_re (str.++ x y) (re.++ ((_ re.^ 12) (str.to_re \"a\")) ((_ re.^ 9) (str.to_re \"b\")))))
  (assert (<= (str.len x) (str.len y)))" == ["unsat"]
-- When all strings are empty, they have the same characters, but there is more than one to look at.
#guard answer "(assert (str.in_re x (re.* (str.to_re \"a\")))) (assert (str.in_re y (re.* (str.to_re \"b\"))))
  (assert (str.in_re (str.++ x y) (re.++ ((_ re.^ 12) (str.to_re \"a\")) ((_ re.^ 9) (str.to_re \"b\")))))" ==
  ["sat"]
-- Equal lengths, and only one of the expressions has a choice of characters.
#guard answer "(assert (str.in_re x (re.* (re.++ (re.* (str.to_re \"bb\")) (str.to_re \"aa\")))))
  (assert (str.in_re y (re.* (str.to_re \"aa\")))) (assert (distinct x y))
  (assert (= (str.len x) (str.len y)))" == ["sat"]
-- The empty string is found where the search for it starts.
#guard answer "(assert (= (str.replace x \"\" \"a\") \"ab\"))" == ["sat"]
-- Nothing depends on what is replaced.
#guard answer "(assert (<= (str.len y) 1)) (assert (not (str.in_re y re.all)))
  (assert (or (str.in_re (str.substr (str.replace_all x \"b\" y) 0 (str.len y)) (str.to_re \"b\"))
    (distinct \"a\" z)))" == ["unsat"]

-- Bit-vectors next to strings, which have nothing to do with each other.
#guard answer "(declare-const u (_ BitVec 64)) (declare-const v (_ BitVec 64))
  (assert (distinct (bvadd u v) (bvor u v)))
  (assert (str.in_re x (re.+ (str.to_re \"ab\"))))" == ["sat"]

-- An expression that is matched part by part, and ones that only derivatives match.
open Regex in
#guard fits (.append (.loop 2 5 (.union (.text [1, 2]) (.text [1]))) (.text [3])) [1, 1, 2, 3] &&
  fits (.append (.star (.text [1])) (.text [1])) [1, 1] && fits (.loop 0 1 (.text [1])) [1] &&
  !fits (.append (.star (.text [1])) (.text [1])) [1, 2] && !fits (.loop 2 1 .char) [1, 1]

/-! ## Declarations of regular expressions -/

-- An assertion says later what the expression is, but before anything is asked.
#guard Script.output "(declare-const r RegLan) (declare-fun s () RegLan)
  (assert (= r (re.* (str.to_re \"a\")))) (assert (= (re.++ r r) s))
  (assert (str.in_re \"aa\" s)) (check-sat)" == ["sat"]
#guard Script.output "(define-fun r () RegLan (re.* (str.to_re \"a\")))
  (assert (str.in_re \"ab\" r)) (check-sat)" == ["unsat"]
#guard Script.output "(declare-const r RegLan) (check-sat)" == ["unknown"]

end EremosTests.Text
