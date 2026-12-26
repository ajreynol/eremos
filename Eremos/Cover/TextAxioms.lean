import Eremos.Dom
import Eremos.Linear
import Eremos.Rules

/-!
# What is known of strings

These axioms relate strings to integers, which linear arithmetic knows. Each one gives clauses, whose
literals are inequalities and Boolean nodes. The length of a string is a sum of the lengths of the parts
that it is made of (`Problem.lengths`).

* The operators mean what `clausesOf` says: a part of a string has a length, the index of an occurrence
  is one, and the first one, and so on.
* A character of a term is one of another term, at another position (`Chain`). A chain of such
  steps shows that two literals differ at a place where they would have to agree. The positions are
  linear expressions, so that this is about many lengths at once.
* What is known of a string and of its parts says that a regular expression matches it (`Form`). If that
  matches nothing with a length in some range, then the length is another one.
-/

namespace Eremos.Cover

/-- What the axioms about strings use of the nodes. -/
structure TextTables where
  node : Nat → Option Node
  sort : Nat → Option Srt
  linear : Nat → Linear
  /-- The length of a string. -/
  length : Nat → Option Linear

/-- A member of a clause. -/
inductive Literal where
  /-- `0 ≤ x`. -/
  | nonneg (x : Linear)
  /-- The node has this value. -/
  | is (n : Nat) (b : Bool)
deriving Repr, Inhabited, BEq

namespace Literal

/-- `x < 0`. -/
def negative (x : Linear) : Literal := .nonneg (({ const := -1 } : Linear).sub x)

/-- `x ≤ y`. -/
def le (x y : Linear) : Literal := .nonneg (y.sub x)

/-- `x < y`. -/
def lt (x y : Linear) : Literal := .nonneg ((y.sub x).add { const := -1 })

/-- `x ≤ k`. -/
def atMost (x : Linear) (k : Int) : Literal := le x { const := k }

/-- `k ≤ x`. -/
def atLeast (x : Linear) (k : Int) : Literal := le { const := k } x

/-- What a node says that compares integers, as an expression that is not negative. -/
def comparison (t : TextTables) (j : Nat) : Option Linear :=
  match t.node j with
  | some ⟨.le, [a, b]⟩ => some ((t.linear b).sub (t.linear a))
  | _ => none

/-- The member of a cover for a literal. There is none if the literal is false. If it is true, or if no
node in `atoms` says what it says, there is no cover, and this is `none`. -/
def member (t : TextTables) (atoms : List Nat) : Literal → Option (List (Nat × Dom))
  | .is n b => some [(n, .bool b)]
  | .nonneg x => match x.terms with
    | [] => if x.const < 0 then some [] else none
    | [(n, k)] =>
      if t.sort n = some .int then
        if 0 < k then some [(n, .num (.atLeast (-(x.const / k))))]
        else if k < 0 then some [(n, .num (.atMost (x.const / -k)))]
        else none
      else none
    | _ => atoms.findSome? fun j => match comparison t j with
      | some y =>
        if y = x then some [(j, .bool true)]
        else if y = ({ const := -1 } : Linear).sub x then some [(j, .bool false)]
        else none
      | none => none

end Literal

abbrev Clause := List Literal

/-- The cover for a clause. -/
def Clause.cover (t : TextTables) (atoms : List Nat) (c : Clause) : Option (List (Nat × Dom)) :=
  (c.mapM (Literal.member t atoms)).map (·.flatten)

/-- The strings with digits alone that are not empty. -/
def digits : Regex :=
  let digit := .range 48 57
  .append digit (.star digit)

/-- The digits of a number, without zeros in front. -/
def numeral : Regex := .union (.text [48]) (.append (.range 49 57) (.star (.range 48 57)))

/-! ## What the operators mean -/

/-- The node `e` says that `a` and `b` are equal. -/
def equates (t : TextTables) (e a b : Nat) : Bool :=
  t.node e == some ⟨.eq, [a, b]⟩ || t.node e == some ⟨.eq, [b, a]⟩

/-- The part of `s` from `i` on that is as long as `u`: the node `m` is one. -/
def isPart (t : TextTables) (m s : Nat) (i u : Linear) : Bool :=
  match t.node m with
  | some ⟨.text .substr, [s', j, n]⟩ => decide (s' = s ∧ t.linear j = i ∧ t.linear n = u)
  | _ => false

/-- What the operators mean. -/
inductive Meaning where
  /-- The node `n` is the length of a string that is made of others. -/
  | length (n : Nat)
  /-- Equal strings are equally long. -/
  | equal (e : Nat)
  /-- An `ite` is as long as one of its branches. -/
  | branch (r : Nat)
  /-- The length of the part `r` of a string. -/
  | part (r : Nat)
  /-- The index `r` is that of an occurrence, if there is one. The part `m` of the string is there, and
  the equation `e` says that it is what was looked for. -/
  | found (r m e : Nat)
  /-- The part `m` of the string is there at an index, as the equation `e` says. So `r` is not a later
  index. -/
  | first (r m e : Nat)
  /-- The node `c` says whether a string is part of another one, and `r` is the index at which it is. -/
  | contains (c r : Nat)
  /-- The string `r` is what replacing gives. The index of what is replaced is `k`. The equations say what `r`
  is without an occurrence, and with one: `before`, what is put there and `after` -/
  | replace (r k same other before after : Nat)
  /-- Replacing all occurrences in a string gives `r`, which is the same string if there is none, or if
  what is replaced is empty. The index of the first one is `k`. -/
  | replaceAll (r k same : Nat)
  /-- The same if there is an occurrence: `r` is made of what is `before` it, what is put there and `rest`, in
  which all others are replaced. The equation `other` says that. -/
  | next (r k other before rest : Nat)
  /-- The code `r` of a string. The equation `e` says that the string has the character with this code. -/
  | code (r e : Nat)
  /-- The string `r` has the character with a code, and `c` is the code of `r`. -/
  | character (r c : Nat)
  /-- The number `r` that a string stands for, if it matches `digits`, which `m` says. -/
  | number (r m : Nat)
  /-- The number that a string of one character stands for. The node `c` is the code of that. -/
  | digit (r c : Nat)
  /-- The number `r` that a string stands for, from the number `h` of all digits but the last one, and
  that of the last one, `l`. -/
  | decimal (r h l : Nat)
  /-- A string that is not longer than `k` stands for a number below `10 ^ k`. -/
  | short (r k : Nat)
  /-- The string `r` for a number. `m` says that it is a numeral, and `n` is the number for it. -/
  | numeral (r m n : Nat)
  /-- The string `r` for a number below `10 ^ k` is not longer than `k`. -/
  | long (r k : Nat)
  /-- The strings in the equation `e` differ at `d`, or they are equal. -/
  | difference (e d : Nat)
  /-- The sides of the equation `e` do not have the character `c` equally often, as `differIn` says. -/
  | count (e c : Nat) (last : Bool) (m n : Nat)
  /-- The strings `r` and `w` are the same whatever they are made of, as `isSame` says. The equation `e` says that
  they are. -/
  | same (r w e : Nat)
deriving Repr, Inhabited

/-- `x = y`, as two clauses that share other literals. -/
def both (x y : Linear) (rest : Clause) : List Clause := [.le x y :: rest, .le y x :: rest]

/-- What a string is made of, in order: literals and terms. -/
def pieces (t : TextTables) : Nat → Nat → List (Text ⊕ Nat)
  | 0, i => [.inr i]
  | fuel + 1, i => match t.node i with
    | some ⟨.text .append, [a, b]⟩ => pieces t fuel a ++ pieces t fuel b
    | some ⟨.text (.literal s), []⟩ => [.inl s]
    | _ => [.inr i]

/-- The characters of the literals among some pieces, and the terms. -/
def literalsOf (ps : List (Text ⊕ Nat)) : Text := ps.flatMap fun | .inl s => s | .inr _ => []

def termsOf (ps : List (Text ⊕ Nat)) : List Nat := ps.filterMap fun | .inl _ => none | .inr i => some i

/-- The pieces from `k` on, or those before. -/
def cutAt (last : Bool) (k : Nat) (ps : List (Text ⊕ Nat)) : List (Text ⊕ Nat) :=
  if last then ps.drop k else ps.take k

/-- Two strings made of these pieces are not equal, because the ends that start with the pieces `m` and `n` have
the same length, but not the character `c` equally often. The same goes for what is before them. -/
def differIn (ps qs : List (Text ⊕ Nat)) (c : Nat) (last : Bool) (m n : Nat) : Bool :=
  let (x, y) := (cutAt last m ps, cutAt last n qs)
  let (s, u) := (literalsOf x, literalsOf y)
  s.count c != u.count c && (termsOf x).isPerm (termsOf y) &&
    -- If these are the whole strings, their lengths do not matter.
    (s.length == u.length || last && m == 0 && n == 0)

/-- The terms that make the string of a node, if they always do. -/
def sameAs (t : TextTables) (r : Nat) : List Nat :=
  let isEmpty (i : Nat) : Bool := t.node i == some ⟨.text (.literal []), []⟩
  match t.node r with
  | some ⟨.text .append, [a, b]⟩ => if isEmpty a then [b] else if isEmpty b then [a] else []
  | some ⟨.text .replace, [s, u, v]⟩ =>
    if v = u then [s] else if s = u then [v] else if isEmpty u then [v, s] else []
  | some ⟨.text .substr, [s, i, n]⟩ => if t.linear i = {} ∧ t.length s = some (t.linear n) then [s] else []
  | _ => []

/-- Two nodes always are the same string. -/
def isSame (t : TextTables) (r w : Nat) : Bool := match sameAs t r with
  | [a] => a == w
  | [a, b] => t.node w == some ⟨.text .append, [a, b]⟩
  | _ => match t.node r, t.node w with
    | some ⟨.text .ofInt, [a]⟩, some ⟨.text .ofInt, [b]⟩ => t.linear a = t.linear b
    | _, _ => false

/-- How deep to look for pieces. -/
def maxPieces : Nat := 100

def clausesOf (t : TextTables) : Meaning → List Clause
  | .length n => match t.node n with
    | some ⟨.text .length, [r]⟩ => match t.length r with
      | some x => both (.term n) x []
      | none => []
    | _ => []
  | .equal e => match t.node e with
    | some ⟨.eq, [a, b]⟩ => match t.length a, t.length b with
      | some x, some y => both x y [.is e false]
      | _, _ => []
    | _ => []
  | .branch r => match t.node r with
    | some ⟨.ite, [c, a, b]⟩ => match t.length r, t.length a, t.length b with
      | some x, some y, some z => both x y [.is c false] ++ both x z [.is c true]
      | _, _, _ => []
    | _ => []
  | .part r => match t.node r with
    | some ⟨.text .substr, [s, i, n]⟩ => match t.length r, t.length s with
      | some x, some y =>
        let (i, n) := (t.linear i, t.linear n)
        [[.le x y], [.atMost x 0, .atLeast i 0], [.atMost x 0, .atLeast n 1], [.atMost x 0, .le (i.add x) y],
          [.atMost x 0, .le x n], [.le n x, .le y (i.add x), .atMost i (-1)]]
      | _, _ => []
    | _ => []
  | .found r m e => match t.node r with
    | some ⟨.text .indexOf, [s, u, i]⟩ => match t.length s, t.length u with
      | some x, some y =>
        let (r, i) := (t.linear r, t.linear i)
        [[.atMost r (-1), .le i r], [.atMost r (-1), .atLeast i 0], [.atMost r (-1), .le (r.add y) x]] ++
          if isPart t m s r y && equates t e m u then [[.atMost r (-1), .is e true]] else []
      | _, _ => []
    | _ => []
  | .first r m e => match t.node r, t.node m with
    | some ⟨.text .indexOf, [s, u, i]⟩, some ⟨.text .substr, [s', j, n]⟩ =>
      match t.length s, t.length u with
      | some x, some y =>
        let (r, i, j) := (t.linear r, t.linear i, t.linear j)
        if s' = s ∧ t.linear n = y ∧ equates t e m u then
          let rest := [.is e false, .atMost i (-1), .lt j i, .lt x (j.add y)]
          [.atLeast r 0 :: rest, .le r j :: rest]
        else []
      | _, _ => []
    | _, _ => []
  | .contains c r => match t.node c, t.node r with
    | some ⟨.text .contains, [s, u]⟩, some ⟨.text .indexOf, [s', u', i]⟩ =>
      if s' = s ∧ u' = u ∧ t.linear i = {} then
        [[.is c true, .atMost (t.linear r) (-1)], [.is c false, .atLeast (t.linear r) 0]]
      else []
    | _, _ => []
  | .replace r k same other before after => match t.node r, t.node k with
    | some ⟨.text .replace, [s, u, v]⟩, some ⟨.text .indexOf, [s', u', i]⟩ =>
      match t.length s, t.length u, t.node other with
      | some x, some y, some ⟨.eq, [r', w]⟩ =>
        let k := t.linear k
        let next := k.add y
        if s' = s ∧ u' = u ∧ t.linear i = {} ∧ equates t same r s ∧ r' = r ∧
            isPart t before s {} k ∧ isPart t after s next (x.sub next) ∧
            isMade t w before v after then
          [[.atLeast k 0, .is same true], [.atMost k (-1), .is other true]]
        else []
      | _, _, _ => []
    | _, _ => []
  | .replaceAll r k same => match t.node r, t.node k with
    | some ⟨.text .replaceAll, [s, u, _]⟩, some ⟨.text .indexOf, [s', u', i]⟩ => match t.length u with
      | some y =>
        if s' = s ∧ u' = u ∧ t.linear i = {} ∧ equates t same r s then
          [[.atLeast (t.linear k) 0, .is same true], [.atLeast y 1, .is same true]]
        else []
      | none => []
    | _, _ => []
  | .next r k other before rest => match t.node r, t.node k, t.node rest with
    | some ⟨.text .replaceAll, [s, u, v]⟩, some ⟨.text .indexOf, [s', u', i]⟩,
        some ⟨.text .replaceAll, [after, u'', v']⟩ =>
      match t.length s, t.length u, t.node other with
      | some x, some y, some ⟨.eq, [r', w]⟩ =>
        let k := t.linear k
        let next := k.add y
        if s' = s ∧ u' = u ∧ u'' = u ∧ v' = v ∧ t.linear i = {} ∧ r' = r ∧
            isPart t before s {} k ∧ isPart t after s next (x.sub next) ∧ isMade t w before v rest then
          [[.atMost k (-1), .atMost y 0, .is other true]]
        else []
      | _, _, _ => []
    | _, _, _ => []
  | .code r e => match t.node r with
    | some ⟨.text .toCode, [s]⟩ => match t.length s with
      | some x =>
        let r' := t.linear r
        [[.atMost r' (-1), .atLeast x 1], [.atMost r' (-1), .atMost x 1],
          [.atLeast r' 0, .atMost x 0, .atLeast x 2]] ++
        match t.node e with
        | some ⟨.eq, [c, s']⟩ =>
          if s' = s ∧ t.node c = some ⟨.text .ofCode, [r]⟩ then [[.atMost r' (-1), .is e true]] else []
        | _ => []
      | none => []
    | _ => []
  | .character r c => match t.node r with
    | some ⟨.text .ofCode, [n]⟩ => match t.length r with
      | some x =>
        let n := t.linear n
        let inside := [.atMost n (-1), .atLeast n (Text.maxChar + 1)]
        [[.atMost x 1], .atLeast x 1 :: inside, [.atMost x 0, .atLeast n 0],
          [.atMost x 0, .atMost n Text.maxChar]] ++
        if t.node c = some ⟨.text .toCode, [r]⟩ then both (.term c) n inside else []
      | none => []
    | _ => []
  | .number r m => match t.node r, t.node m with
    | some ⟨.text .toInt, [s]⟩, some ⟨.text (.member e), [s']⟩ => match t.length s with
      | some x =>
        if s' = s ∧ e = digits then
          let r := t.linear r
          [[.is m true, .atMost r (-1)], [.is m false, .atLeast r 0], [.atMost r (-1), .atLeast x 1]]
        else []
      | none => []
    | _, _ => []
  | .digit r c => match t.node r, t.node c with
    | some ⟨.text .toInt, [s]⟩, some ⟨.text .toCode, [s']⟩ => match t.length s with
      | some x =>
        if s' = s then
          let (r, c) := (t.linear r, t.linear c)
          let single := [.atMost x 0, .atLeast x 2]
          both c (r.add { const := 48 }) (.atMost r (-1) :: single) ++
            [.atLeast r 0 :: .atMost c 47 :: .atLeast c 58 :: single, .atMost r 9 :: single]
        else []
      | none => []
    | _, _ => []
  | .decimal r h l => match t.node r, t.node h, t.node l with
    | some ⟨.text .toInt, [s]⟩, some ⟨.text .toInt, [u]⟩, some ⟨.text .toInt, [v]⟩ =>
      match t.length s with
      | some x =>
        let last := x.add { const := -1 }
        if isPart t u s {} last ∧ isPart t v s last { const := 1 } then
          let (r, h, l) := (t.linear r, t.linear h, t.linear l)
          both r ((h.scale 10).add l) [.atMost h (-1), .atMost l (-1)] ++
            [[.atMost r (-1), .atMost x 1, .atLeast h 0], [.atMost r (-1), .atLeast l 0]]
        else []
      | none => []
    | _, _, _ => []
  | .short r k => match t.node r with
    | some ⟨.text .toInt, [s]⟩ => match t.length s with
      | some x => [[.atLeast x (k + 1), .atMost (t.linear r) (10 ^ k - 1 : Nat)]]
      | none => []
    | _ => []
  | .numeral r m n => match t.node r with
    | some ⟨.text .ofInt, [k]⟩ => match t.length r with
      | some x =>
        let k := t.linear k
        [[.atLeast k 0, .atMost x 0], [.atMost k (-1), .atLeast x 1]] ++
          (if t.node m = some ⟨.text (.member numeral), [r]⟩ then [[.atMost k (-1), .is m true]]
          else []) ++
          (if t.node n = some ⟨.text .toInt, [r]⟩ then both (.term n) k [.atMost k (-1)] else [])
      | none => []
    | _ => []
  | .long r k => match t.node r with
    | some ⟨.text .ofInt, [n]⟩ => match t.length r with
      | some x => if k = 0 then [] else [[.atMost x k, .atLeast (t.linear n) (10 ^ k : Nat)]]
      | none => []
    | _ => []
  | .same r w e => if equates t e r w && isSame t r w then [[.is e true]] else []
  | .count e c last m n => match t.node e with
    | some ⟨.eq, [a, b]⟩ =>
      if t.sort a = some .string ∧ differIn (pieces t maxPieces a) (pieces t maxPieces b) c last m n then
        [[.is e false]]
      else []
    | _ => []
  | .difference e d => match t.node e, t.node d with
    | some ⟨.eq, [a, b]⟩, some ⟨.text .difference, [a', b']⟩ => match t.length a, t.length b with
      | some x, some y =>
        let d := t.linear d
        if a' = a ∧ b' = b then
          [[.is e true, .atLeast d 0], [.is e true, .lt d x, .lt d y]]
        else []
      | _, _ => []
    | _, _ => []
where
  /-- The string `w` is made of these three. -/
  isMade (t : TextTables) (w a b c : Nat) : Bool :=
    match t.node w with
    | some ⟨.text .append, [a', w']⟩ => a' == a && t.node w' == some ⟨.text .append, [b, c]⟩
    | _ => false

/-! ## Lengths -/

/-- The length of a string, given those of its parts. The node `name` is this length, if there is one. -/
def _root_.Eremos.Node.length (name : Option Nat) (get : Nat → Option Linear) (n : Node) :
    Option Linear :=
  match n.op, n.args with
  | .text (.literal s), [] => some { const := s.length }
  | .text .append, [a, b] => match get a, get b with
    | some x, some y =>
      let z := x.add y
      if z.terms.length ≤ maxTerms then some z else name.map .term
    | _, _ => name.map .term
  | _, _ => name.map .term

/-- The first node that is the length of each node. -/
def _root_.Eremos.Problem.lengthNodes (p : Problem) : Array (Option Nat) :=
  Nat.fold p.nodes.size (init := Array.replicate p.nodes.size none) fun i _ named =>
    match p.nodes[i] with
    | ⟨.text .length, [r]⟩ =>
      if (named.getD r none).isNone then named.setIfInBounds r (some i) else named
    | _ => named

/-- The length of every string, if some node is about it. -/
def _root_.Eremos.Problem.lengths (p : Problem) : Array (Option Linear) :=
  let named := p.lengthNodes
  Nat.fold p.nodes.size (init := Array.mkEmpty p.nodes.size) fun i _ done =>
    done.push (p.nodes[i].length (named.getD i none) (done.getD · none))

/-! ## Characters at a position -/

/-- From a character of a term to the same one of another term. -/
inductive Hop where
  /-- To the other side of this equation. -/
  | equal (e : Nat)
  /-- Into the first or the second part of a string that is made of two. -/
  | first
  | second
  /-- To the string that is made of this one and another one. -/
  | made (r : Nat) (isFirst : Bool)
  /-- From a part to the string that it is a part of. -/
  | whole
  /-- To this part of the string. -/
  | part (r : Nat)
  /-- From a literal, which has one character at all positions from `lo` to `hi`, to another literal that has
  it at the position `k`. -/
  | same (lo hi : Nat) (r k : Nat)
  /-- From such a literal to a string whose code `n` is that of the character. -/
  | encode (lo hi n : Nat)
  /-- From a string with the code `n` to a literal that has the character at the position `k`. -/
  | decode (n r k : Nat)
  /-- From a string with the code `n` to one with the code `m`, which is the same. -/
  | codes (n m : Nat)
deriving Repr, Inhabited

/-- Where a chain starts. -/
inductive Start where
  /-- The character of the literal at the position `k`. -/
  | literal (t k : Nat)
  /-- The character with the code `n`. -/
  | code (n : Nat)
  /-- The character of the first side of the equation `e` at `d`, where it differs from the other
  side. -/
  | difference (e d : Nat)
deriving Repr, Inhabited

/-- Where a chain ends. -/
inductive Stop where
  /-- At a literal that has other characters at the positions from `lo` to `hi`. -/
  | literal (lo hi : Option Int)
  /-- At a string whose code is `n`. So the codes are equal, and this gives one of the inequalities. -/
  | code (n : Nat) (upper : Bool)
  /-- At the other side of the equation. -/
  | difference
deriving Repr, Inhabited

structure Chain where
  start : Start
  hops : List Hop
  stop : Stop
deriving Repr, Inhabited

/-- Where a chain is: at the position `offset` of the term. The clause has what else can be the case. -/
structure Spot where
  term : Nat
  offset : Linear
  clause : Clause
deriving Repr, Inhabited

/-- The characters of a literal. -/
def textAt (t : TextTables) (i : Nat) : Option Text :=
  match t.node i with
  | some ⟨.text (.literal s), []⟩ => some s
  | _ => none

/-- The string has the character `c` at the positions from `lo` to `hi`. -/
def isRunOf (s : Text) (c lo hi : Nat) : Bool :=
  (List.range (hi + 1 - lo)).all fun k => s[lo + k]? == some c

def Hop.next (t : TextTables) (p : Spot) : Hop → Option Spot
  | .equal e => match t.node e with
    | some ⟨.eq, [a, b]⟩ =>
      if a = p.term then some { p with term := b, clause := .is e false :: p.clause }
      else if b = p.term then some { p with term := a, clause := .is e false :: p.clause }
      else none
    | _ => none
  | .first => match t.node p.term with
    | some ⟨.text .append, [a, _]⟩ => (t.length a).map fun x =>
      { p with term := a, clause := .le x p.offset :: p.clause }
    | _ => none
  | .second => match t.node p.term with
    | some ⟨.text .append, [a, b]⟩ => (t.length a).map fun x =>
      { term := b, offset := p.offset.sub x, clause := .lt p.offset x :: p.clause }
    | _ => none
  | .made r isFirst => match t.node r with
    | some ⟨.text .append, [a, b]⟩ =>
      if isFirst then if a = p.term then some { p with term := r } else none
      else if b = p.term then (t.length a).map fun x => { p with term := r, offset := p.offset.add x }
      else none
    | _ => none
  | .whole => match t.node p.term with
    | some ⟨.text .substr, [s, i, _]⟩ =>
      some { p with term := s, offset := p.offset.add (t.linear i) }
    | _ => none
  | .part r => match t.node r with
    | some ⟨.text .substr, [s, i, _]⟩ =>
      if s = p.term then (t.length r).map fun x =>
        let offset := p.offset.sub (t.linear i)
        { term := r, offset, clause := .le x offset :: .negative offset :: p.clause }
      else none
    | _ => none
  | .same lo hi r k => match textAt t p.term, textAt t r with
    | some s, some u => match u[k]? with
      | some c =>
        if isRunOf s c lo hi then
          some { term := r, offset := { const := k }
                 clause := .lt p.offset { const := lo } :: .lt { const := hi } p.offset :: p.clause }
        else none
      | none => none
    | _, _ => none
  | .encode lo hi n => match textAt t p.term, t.node n with
    | some s, some ⟨.text .toCode, [u]⟩ => match s[lo]? with
      | some c =>
        if isRunOf s c lo hi then
          let n := t.linear n
          some { term := u, offset := {}
                 clause := .lt p.offset { const := lo } :: .lt { const := hi } p.offset ::
                  .atMost n (c - 1 : Int) :: .atLeast n (c + 1 : Nat) :: p.clause }
        else none
      | none => none
    | _, _ => none
  | .decode n r k => match t.node n, textAt t r with
    | some ⟨.text .toCode, [u]⟩, some s => match s[k]? with
      | some c =>
        if u = p.term then
          let n := t.linear n
          some { term := r, offset := { const := k }
                 clause := .atMost n (c - 1 : Int) :: .atLeast n (c + 1 : Nat) :: p.clause }
        else none
      | none => none
    | _, _ => none
  | .codes n m => match t.node n, t.node m with
    | some ⟨.text .toCode, [u]⟩, some ⟨.text .toCode, [v]⟩ =>
      if u = p.term then
        let (n, m) := (t.linear n, t.linear m)
        some { term := v, offset := {}
               clause := .atMost n (-1) :: .lt n m :: .lt m n :: p.clause }
      else none
    | _, _ => none

def Spot.along (t : TextTables) : Spot → List Hop → Option Spot
  | p, [] => some p
  | p, h :: hs => match h.next t p with
    | some p => Spot.along t p hs
    | none => none

/-- The string has no character `c` at the positions from `lo` to `hi`. -/
def isWithout (s : Text) (c : Nat) (lo hi : Option Int) : Bool :=
  s.zipIdx.all fun (d, k) => d != c || lo.any ((k : Int) < ·) || hi.any (· < (k : Int))

def Chain.clauses (t : TextTables) (c : Chain) : List Clause :=
  match c.start with
  | .literal i k => match (textAt t i).bind (·[k]?) with
    | some a => match Spot.along t { term := i, offset := { const := k }, clause := [] } c.hops with
      | some p => match c.stop with
        | .literal lo hi => match textAt t p.term with
          | some s =>
            if isWithout s a lo hi then
              [(lo.map fun l => Literal.lt p.offset { const := l }).toList ++
                (hi.map fun h => Literal.lt { const := h } p.offset).toList ++ p.clause]
            else []
          | none => []
        | .code n upper => codes p { const := a } n upper
        | .difference => []
      | none => []
    | none => []
  | .code n => match t.node n with
    | some ⟨.text .toCode, [s]⟩ =>
      match Spot.along t { term := s, offset := {}, clause := [.atMost (t.linear n) (-1)] } c.hops with
      | some p => match c.stop with
        | .code m upper => codes p (t.linear n) m upper
        | _ => []
      | none => []
    | _ => []
  | .difference e d => match t.node e, t.node d, c.stop with
    | some ⟨.eq, [a, b]⟩, some ⟨.text .difference, [a', b']⟩, .difference =>
      if a' = a ∧ b' = b then
        match t.length a, Spot.along t { term := a, offset := t.linear d, clause := [.is e true] } c.hops with
        | some x, some p =>
          if p.term = b then
            let d := t.linear d
            let rest := .le x d :: p.clause
            -- The positions are the same, or this is another case.
            [if p.offset = d then rest else .lt p.offset d :: .lt d p.offset :: rest]
          else []
        | _, _ => []
      else []
    | _, _, _ => []
where
  /-- The code `m` of the string at the end is that of the character. -/
  codes (p : Spot) (value : Linear) (m : Nat) (upper : Bool) : List Clause :=
    match t.node m with
    | some ⟨.text .toCode, [s]⟩ => match t.length s with
      | some x =>
        if s = p.term then
          [(if upper then .le (t.linear m) value else .le value (t.linear m)) :: .atLeast x 2 :: p.clause]
        else []
      | none => []
    | _ => []

/-! ## Regular expressions for strings -/

/-- Where a part of a string is. -/
inductive Location where
  /-- It starts at the position `k`. -/
  | first (k : Nat)
  /-- `k` characters come after it. -/
  | last (k : Nat)
  /-- Anywhere. -/
  | inside
deriving Repr, Inhabited, BEq

namespace Location

/-- What matches the characters before the part, and those after it. -/
def before : Location → Regex
  | first k => .mkLoop k k .char
  | _ => .all

def after : Location → Regex
  | last k => .mkLoop k k .char
  | _ => .all

/-- This holds if the part is somewhere else. It starts at `i` and has the length `x`, and the string has the
length `y`. -/
def elsewhere (i x y : Linear) : Location → Clause
  | first k => [.lt i { const := k }, .lt { const := k } i]
  | last k =>
    let stop := (i.add x).add { const := k }
    [.lt stop y, .lt y stop]
  | inside => []

end Location

/-- What is known of a term. -/
inductive Form where
  /-- Nothing. -/
  | any
  /-- It is a literal. -/
  | literal
  /-- It is made of two strings, and this is known of them. -/
  | append (f g : Form)
  /-- This node has this value. -/
  | fact (n : Nat) (value : Bool)
  /-- It is one character, and its code is the node `n`, which is from `lo` to `hi`. -/
  | code (n lo hi : Nat)
  /-- The number that it stands for is the node `n`, which is `k`. -/
  | number (n k : Nat)
  /-- It equals the other side of this equation. -/
  | equal (e : Nat) (f : Form)
  /-- The part `r` of it is not empty, and is at this place. -/
  | part (r : Nat) (p : Location) (f : Form)
  /-- Its length is from `lo` to `hi`, or at least `lo`. -/
  | within (lo : Nat) (hi : Option Nat)
  | both (f g : Form)
deriving Repr, Inhabited, BEq

/-- The strings that contain another one. -/
def containing (s : Text) : Regex := .append .all (.append (.text s) .all)

/-- The strings that a term can be, by the value of a node. -/
def factOf (t : TextTables) (i n : Nat) : Option Regex :=
  match t.node n with
  | some ⟨.text (.member r), [j]⟩ => if j = i then some r else none
  | some ⟨.text .contains, [j, s]⟩ => if j = i then (textAt t s).map containing else none
  | some ⟨.eq, [a, b]⟩ =>
    if a = i then (textAt t b).map .text else if b = i then (textAt t a).map .text else none
  | _ => none

/-- The strings of digits that stand for a number. They can start with any zeros. -/
def numeralsOf (k : Nat) : Regex := .mkAppend (.star (.range 48 48)) (.text (.ofInt k))

/-- The strings with a length in this range. -/
def lengthIn (lo : Nat) : Option Nat → Regex
  | some hi => .mkLoop lo hi .char
  | none => .mkAppend (.mkLoop lo lo .char) .all

/-- The length `x` is not in this range. -/
def outside (x : Linear) (lo : Nat) (hi : Option Nat) : Clause :=
  (if lo = 0 then [] else [.atMost x (lo - 1 : Int)]) ++
    (hi.map fun h => Literal.atLeast x (h + 1 : Nat)).toList

/-- An expression that matches a term, or else the clause holds. -/
def Form.regex (t : TextTables) (i : Nat) : Form → Option (Regex × Clause)
  | .any => some (.all, [])
  | .literal => (textAt t i).map fun s => (.text s, [])
  | .append f g => match t.node i with
    | some ⟨.text .append, [a, b]⟩ => match f.regex t a, g.regex t b with
      | some (r, c), some (s, d) => some (.mkAppend r s, c ++ d)
      | _, _ => none
    | _ => none
  | .fact n value => (factOf t i n).map fun r => (if value then r else .comp r, [.is n !value])
  | .code n lo hi =>
    if t.node n = some ⟨.text .toCode, [i]⟩ then
      some (.range lo hi, [.atMost (t.linear n) (lo - 1 : Int), .atLeast (t.linear n) (hi + 1 : Nat)])
    else none
  | .number n k =>
    if t.node n = some ⟨.text .toInt, [i]⟩ then
      some (numeralsOf k, [.atMost (t.linear n) (k - 1 : Int), .atLeast (t.linear n) (k + 1 : Nat)])
    else none
  | .equal e f => match t.node e with
    | some ⟨.eq, [a, b]⟩ =>
      let other := if a = i then some b else if b = i then some a else none
      match other with
      | some j => (f.regex t j).map fun (r, c) => (r, .is e false :: c)
      | none => none
    | _ => none
  | .part r p f => match t.node r, t.length r, t.length i, f.regex t r with
    | some ⟨.text .substr, [s, j, _]⟩, some x, some y, some (e, c) =>
      if s = i then
        some (.mkAppend p.before (.mkAppend e p.after),
          .atMost x 0 :: p.elsewhere (t.linear j) x y ++ c)
      else none
    | _, _, _, _ => none
  | .within lo hi => (t.length i).map fun x => (lengthIn lo hi, outside x lo hi)
  | .both f g => match f.regex t i, g.regex t i with
    | some (r, c), some (s, d) => some (.mkInter r s, c ++ d)
    | _, _ => none

/-- The most steps to take to show that an expression matches nothing. -/
def wordFuel : Nat := 100000

/-- The term `i` has no length from `lo` to `hi`, because of what the form says. -/
def lengthClauses (t : TextTables) (i : Nat) (f : Form) (lo : Nat) (hi : Option Nat) : List Clause :=
  match t.length i, f.regex t i with
  | some x, some (r, c) =>
    if r.simplify.valid && Regex.noWord wordFuel r.simplify lo hi then [outside x lo hi ++ c] else []
  | _, _ => []

/-! ## All of them -/

/-- Why a clause about strings holds. -/
inductive TextAxiom where
  | meaning (m : Meaning)
  | chain (c : Chain)
  | length (i : Nat) (f : Form) (lo : Nat) (hi : Option Nat)
deriving Repr, Inhabited

def TextAxiom.clauses (t : TextTables) : TextAxiom → List Clause
  | .meaning m => clausesOf t m
  | .chain c => c.clauses t
  | .length i f lo hi => lengthClauses t i f lo hi

/-- The covers for the clauses. The nodes `atoms` compare integers, for the literals that need that. -/
def TextAxiom.covers (t : TextTables) (a : TextAxiom) (atoms : List Nat) : List (List (Nat × Dom)) :=
  (a.clauses t).filterMap (·.cover t atoms)

end Eremos.Cover
