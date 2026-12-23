import Eremos.TruthTable

/-! What `Eremos.TruthTable.refute` answers on small terms. -/

namespace EremosTests.TruthTable

open Smtm SmtEval
open Eremos.TruthTable

def p : SmtTerm := .UConst (native_string_lit "p") .Bool
def q : SmtTerm := .UConst (native_string_lit "q") .Bool

-- Unsatisfiable terms are refuted.
#guard refute (.Boolean false)
#guard refute (.and p (.not p))
#guard refute (.and (.or p q) (.and (.not p) (.not q)))

-- Satisfiable terms are not.
#guard !refute (.Boolean true)
#guard !refute p
#guard !refute (.or p q)

-- Neither is a term outside the fragment, even an unsatisfiable one.
#guard !refute (.and (.eq p q) (.xor p q))
#guard !refute (.and p (.lt (.Numeral 1) (.Numeral 0)))

-- Constants that share a name but not a type are different constants.
#guard !refute (.and p (.not (.UConst (native_string_lit "p") .Int)))

end EremosTests.TruthTable
