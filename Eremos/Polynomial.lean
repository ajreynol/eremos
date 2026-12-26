import Eremos.Problem

/-!
# Polynomials

Every integer term is a polynomial over some terms: at worst, over itself. Terms with the
same polynomial are equal, such as `x * y + y` and `y * (x + 1)`.
-/

namespace Eremos

/-- A product of terms, in increasing order. The empty one is `1`. -/
abbrev Monomial := List Nat

/-- `Σ coefficient * monomial`, with the monomials in increasing order. -/
abbrev Polynomial := List (Monomial × Int)

namespace Polynomial

def term (i : Nat) : Polynomial := [([i], 1)]

/-- Add the terms of two polynomials, and leave out those that cancel. -/
def add : Polynomial → Polynomial → Polynomial
  | [], ys => ys
  | xs, [] => xs
  | (m, a) :: xs, (n, b) :: ys =>
    if m = n then if a + b = 0 then add xs ys else (m, a + b) :: add xs ys
    else if compare m n = .lt then (m, a) :: add xs ((n, b) :: ys)
    else (n, b) :: add ((m, a) :: xs) ys

/-- Multiply by one term, for `a ≠ 0`. -/
def scale (m : Monomial) (a : Int) (x : Polynomial) : Polynomial :=
  (x.map fun (n, b) => ((m ++ n).mergeSort, a * b)).foldr (fun t sum => add [t] sum) []

def mul (x y : Polynomial) : Polynomial := x.foldr (fun (m, a) sum => (scale m a y).add sum) []

def constant (k : Int) : Polynomial := if k = 0 then [] else [([], k)]

/-- Whether every coefficient is a multiple of `2 ^ w`. -/
def isZero (w : Nat) (x : Polynomial) : Bool := x.all fun (_, a) => a % (2 ^ w : Nat) == 0

/-- The same polynomial modulo `2 ^ w`, with coefficients from `0` on. -/
def wrap (w : Nat) (x : Polynomial) : Polynomial :=
  x.filterMap fun (m, a) => let a := a % (2 ^ w : Nat); if a == 0 then none else some (m, a)

/-- A polynomial with more terms than this is treated as a term of its own. -/
def maxTerms : Nat := 20

end Polynomial

/-- An integer term as a polynomial, given those of its arguments. -/
def Node.polynomial (get : Nat → Polynomial) (i : Nat) (n : Node) : Polynomial :=
  let small (x : Polynomial) : Polynomial :=
    if x.length > Polynomial.maxTerms then .term i else x
  match n.op, n.args with
  | .int k, [] => if k = 0 then [] else [([], k)]
  | .add, [a, b] => small ((get a).add (get b))
  | .mul, [a, b] =>
    let (x, y) := (get a, get b)
    if x.length * y.length > 4 * Polynomial.maxTerms then .term i else small (x.mul y)
  | _, _ => .term i

def Problem.polynomials (p : Problem) : Array Polynomial :=
  Nat.fold p.nodes.size (init := Array.mkEmpty p.nodes.size) fun i _ done =>
    done.push (p.nodes[i].polynomial (fun a => done.getD a (.term a)) i)

end Eremos
