{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33D, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   g    CA32R's client with those earlier blocks that gain, and all pairs tested by position first
--   v    the same, and the verdict for the ledger in the end
--   e    the same, and the verdict after each part
--   m    no client: the verdict, then an answer to each question that it lacks, and the verdict again
-- The first number is how many solves lie between two looks at the limits (0: only between the
-- rounds). Then come the parts with their number first, the family as in CA31R.Program, and a class
-- for each block, 0 to 2.
--   The answer for g, v and e: for the opened client and after each part the best limits, how many
-- solves were paid and how many are left. A verdict follows as 0 and the number, or as 1, the first
-- two blocks of one class that aren't known to be apart and how many more there are, or as 2 and how
-- many pairs and how many triples are lacking. For m: the first verdict, how many answers were
-- given, and the second.
module CA33D.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Language using (Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA21J.Tuples using (Selection)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Program using (shown)
open import CA31P.Hints using (Hints)
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31R.Tight using (upper-first)
open import CA32D.Many using (if-gaining)
open import CA32E.Apart using (by-position)
open import CA32E.Ready using (module Zeros ; with-zeros ; all-pairs)
open import CA32E.Right using (answered-with)
open import CA32R.Combined
open import CA33D.Classes
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_-_)
open import Agda.Builtin.String using (String ; primStringToList)

private variable
  n : Nat

private
  infixl 4 _then_
  _then_ : {A B : Set} → Maybe (A × List Nat) → (A → List Nat → Maybe B) → Maybe B
  nothing       then f = nothing
  just (x , ns) then f = f x ns

  a-number : List Nat → Maybe (Nat × List Nat)
  a-number []       = nothing
  a-number (n ∷ ns) = just (n , ns)

  name : (w : Nat) → List Nat → Maybe (Var w × List Nat)
  name w ns = a-number ns then λ x ns → found w x ns
    where
    found : (w : Nat) → Nat → List Nat → Maybe (Var w × List Nat)
    found zero    _       ns = nothing
    found (suc w) zero    ns = just (inl tt , ns)
    found (suc w) (suc x) ns = found w x ns then λ y ns → just (inr y , ns)

  -- The last position is read first.
  selection : (w j : Nat) → List Nat → Maybe (Selection w j × List Nat)
  selection w zero    ns = just (tt , ns)
  selection w (suc j) ns = name w ns then λ x ns → selection w j ns then λ s ns → just ((s , x) , ns)

  condition : (w : Nat) → Nat → List Nat → Maybe (Atom w × List Nat)
  condition w 0 ns = name w ns then λ x ns → just (x is false , ns)
  condition w 1 ns = name w ns then λ x ns → just (x is true , ns)
  condition w 2 ns = name w ns then λ x ns → name w ns then λ y ns → just (x ≐ y , ns)
  condition w 3 ns = name w ns then λ x ns → name w ns then λ y ns → just (x ≢ y , ns)
  condition w _ ns = nothing

  conditions : (w k : Nat) → List Nat → Maybe (Problem w × List Nat)
  conditions w zero    ns = just ([] , ns)
  conditions w (suc k) ns = a-number ns then λ r ns → condition w r ns then λ c ns → conditions w k ns then λ cs ns → just (c ∷ cs , ns)

  a-block : (j : Nat) → List Nat → Maybe (Block j × List Nat)
  a-block j ns = a-number ns then λ w ns → selection w j ns then λ s ns → a-number ns then λ k ns → conditions w k ns then λ cs ns → just (block w s cs , ns)

  a-family : (j n : Nat) → List Nat → Maybe (Family (Block j) n × List Nat)
  a-family j zero    ns = just (tt , ns)
  a-family j (suc n) ns = a-family j n ns then λ as ns → a-block j ns then λ a ns → just ((as , a) , ns)

  -- The parts, and what follows them
  parted : (k : Nat) → List Nat → Maybe (List Nat × List Nat)
  parted zero    ns = just ([] , ns)
  parted (suc k) ns = a-number ns then λ a ns → parted k ns then λ as ns → just (a ∷ as , ns)

  a-class : List Nat → Maybe (Class × List Nat)
  a-class (0 ∷ ns) = just (first , ns)
  a-class (1 ∷ ns) = just (second , ns)
  a-class (2 ∷ ns) = just (third , ns)
  a-class _        = nothing

  the-classes : (n : Nat) → List Nat → Maybe (Family Class n × List Nat)
  the-classes zero    ns = just (tt , ns)
  the-classes (suc n) ns = the-classes n ns then λ cs ns → a-class ns then λ c ns → just ((cs , c) , ns)

-- With a class for each block
data Classed : Set where
  classed : (j n : Nat) → Family (Block j) n → Family Class n → Classed

private
  finished : Classed → List Nat → Maybe Classed
  finished q []      = just q
  finished q (_ ∷ _) = nothing

  read-all : List Nat → Maybe Classed
  read-all ns = a-number ns then λ j ns → a-number ns then λ n ns → a-family j n ns then λ as ns → the-classes n ns then λ cs ns → finished (classed j n as cs) ns

------------------------------------------------------------------------
period-of : Nat → Maybe Nat
period-of zero    = nothing
period-of (suc k) = just k

long : {A : Set} → List A → Nat
long []       = 0
long (_ ∷ xs) = suc (long xs)

how-many : List (Question n) → (pairs triples : Nat) → List Nat → List Nat
how-many []                  p t ns = p ∷ t ∷ ns
how-many (pair _ _ ∷ qs)     p t ns = how-many qs (suc p) t ns
how-many (triple _ _ _ ∷ qs) p t ns = how-many qs p (suc t) ns

as-number : Var n → Nat
as-number {suc n} (inl _) = 0
as-number {suc n} (inr i) = suc (as-number i)

in-numbers : Verdict n → List Nat → List Nat
in-numbers (number-is u)       ns = 0 ∷ u ∷ ns
in-numbers (together (a , b) ps) ns = 1 ∷ as-number a ∷ as-number b ∷ long ps ∷ ns
in-numbers (lacking q qs)      ns = 2 ∷ how-many (q ∷ qs) 0 0 ns

data When : Set where
  never in-the-end each-time : When

module _ {j n : Nat} (as : Family (Block j) n) (cs : Family Class n) where

  with-client : When → Maybe Nat → List Nat → Hints n → List Nat
  with-client when period parts zeros = from (each tuples as)
    where
    from : Family Nat n → List Nat
    from ns = along 0 parts (C.start zeros , 0)
      where
      module C = Combined if-gaining joint tuples as ns upper-first period

      said : When → List Nat → Ledger n → List Nat → List Nat
      said never      _       t ns′ = ns′
      said in-the-end (_ ∷ _) t ns′ = ns′
      said in-the-end []      t ns′ = in-numbers (verdict cs ns t) ns′
      said each-time  _       t ns′ = in-numbers (verdict cs ns t) ns′

      along : Nat → List Nat → C.Client × Nat → List Nat
      along given ps w@(c , left) = lowest (C.best c) ∷ highest (C.best c) ∷ (given - left) ∷ left ∷ said when ps (C.ledger-of c) (more ps)
        where
        more : List Nat → List Nat
        more []       = []
        more (p ∷ ps) = along (given + p) ps (C.add p w)

  -- Of the three answers only the last one names questions.
  lacks : Verdict n → List (Question n)
  lacks (number-is _)  = []
  lacks (together _ _) = []
  lacks (lacking q qs) = q ∷ qs

  what-is-lacking : Hints n → List Nat
  what-is-lacking zeros = from (each tuples as) (with-zeros zeros (fresh (each tuples as)))
    where
    from : Family Nat n → Ledger n → List Nat
    from ns t = by (verdict cs ns t)
      where
      by : Verdict n → List Nat
      by v = in-numbers v (long (lacks v) ∷ in-numbers (verdict cs ns (answered-with joint tuples as ns (lacks v) t)) [])

zeros-of : {j : Nat} → Family (Block j) n → Hints n
zeros-of {n = n} as = Zeros.proved by-position as (all-pairs n)

served : Char → (period : Nat) → List Nat → Classed → String
served 'g' p parts (classed j n as cs) = shown (with-client as cs never      (period-of p) parts (zeros-of as))
served 'v' p parts (classed j n as cs) = shown (with-client as cs in-the-end (period-of p) parts (zeros-of as))
served 'e' p parts (classed j n as cs) = shown (with-client as cs each-time  (period-of p) parts (zeros-of as))
served 'm' _ _     (classed j n as cs) = shown (what-is-lacking as cs (zeros-of as))
served _   _ _     _                   = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = by (numbers (suc (long cs)) cs)
  where
  answered : Nat → List Nat → Maybe Classed → String
  answered p parts nothing  = "not a request\n"
  answered p parts (just q) = served e p parts q

  after-the-parts : Nat → Maybe (List Nat × List Nat) → String
  after-the-parts p nothing             = "not a request\n"
  after-the-parts p (just (parts , ns)) = answered p parts (read-all ns)

  by : Maybe (List Nat) → String
  by (just (p ∷ k ∷ ns)) = after-the-parts p (parted k ns)
  by _                   = "not a request\n"

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every []       = ""
  every (l ∷ ls) = line l & every ls
