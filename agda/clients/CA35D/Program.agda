{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35D, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   t    this step's test: the verdict on what is known by position, an answer to each question that it lacks,
--        and the verdict again
--   h    the same, but with CA34H's verdict in the end, for the same ledger
--   T, H the first verdict only
--   c    CA33F's client with those earlier blocks that gain and a look after each triple. All pairs are tested by position first
--   l    the same client, and then for its ledger CA34H's verdict and what t prints
-- The first number says how many solves lie between two looks at the limits (0: only between the rounds). Then come the
-- parts with their number first, and the family as in CA31R.Program. Only c and l read what comes before the family.
--   A verdict is 0 and the number, or 1, the four blocks that it names and how many more such groups there are, or 2 and how
-- many pairs and how many triples are lacking. How many answers were given comes between two verdicts. For c and l first the
-- limits in the end, and how many solves were paid.
module CA35D.Program where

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
open import CA30R.Spend using (Question)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (upper-first)
open import CA32D.Many using (if-gaining)
open import CA32E.Ready using (with-zeros)
open import CA32E.Right using (answered-with)
open import CA33F.Tail using (module Dropping ; ledger)
open import CA34H.Cliques using () renaming (verdict to verdict-before)
open import CA34H.Program using (period-of ; long ; how-many ; as-number ; zeros-of)
open import CA35D.Triples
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

data Blocks : Set where
  blocks : (j n : Nat) → Family (Block j) n → Blocks

private
  finished : Blocks → List Nat → Maybe Blocks
  finished q []      = just q
  finished q (_ ∷ _) = nothing

  read-all : List Nat → Maybe Blocks
  read-all ns = a-number ns then λ j ns → a-number ns then λ n ns → a-family j n ns then λ as ns → finished (blocks j n as) ns

------------------------------------------------------------------------
in-numbers : Verdict n → List Nat → List Nat
in-numbers (number-is u)                ns = 0 ∷ u ∷ ns
in-numbers (uncovered (four a b c e) fs) ns = 1 ∷ as-number a ∷ as-number b ∷ as-number c ∷ as-number e ∷ long fs ∷ ns
in-numbers (lacking q qs)               ns = 2 ∷ how-many (q ∷ qs) 0 0 ns

lacks : Verdict n → List (Question n)
lacks (lacking q qs) = q ∷ qs
lacks _              = []

Test : Set
Test = {n : Nat} → Family Nat n → Ledger n → Verdict n

module _ {j n : Nat} (as : Family (Block j) n) where

  -- This step's verdict. What it lacks is solved, and then one of the tests is made.
  completed : Test → Family Nat n → Ledger n → List Nat
  completed test ns t = by (verdict ns t)
    where
    by : Verdict n → List Nat
    by v = in-numbers v (long (lacks v) ∷ in-numbers (test ns (answered-with joint tuples as ns (lacks v) t)) [])

  by-position-only : Hints n → (Family Nat n → Ledger n → List Nat) → List Nat
  by-position-only zeros f = from (each tuples as)
    where
    from : Family Nat n → List Nat
    from ns = f ns (with-zeros zeros (fresh ns))

  after-client : Hints n → Maybe Nat → List Nat → (Family Nat n → Ledger n → List Nat) → List Nat
  after-client zeros period parts f = from (each tuples as)
    where
    from : Family Nat n → List Nat
    from ns = after (C.add-all parts (C.start zeros , 0))
      where
      module C = Dropping if-gaining 0 joint tuples as ns upper-first period
      all : List Nat → Nat
      all []       = 0
      all (p ∷ ps) = p + all ps
      after : C.Client × Nat → List Nat
      after (c , left) = lowest (C.best c) ∷ highest (C.best c) ∷ (all parts - left) ∷ f ns (ledger (C.ledger-of c))

served : Char → (period : Nat) → List Nat → Blocks → String
served 't' _ _     (blocks j n as) = shown (by-position-only as (zeros-of as) (completed as verdict))
served 'h' _ _     (blocks j n as) = shown (by-position-only as (zeros-of as) (completed as verdict-before))
served 'T' _ _     (blocks j n as) = shown (by-position-only as (zeros-of as) λ ns t → in-numbers (verdict ns t) [])
served 'H' _ _     (blocks j n as) = shown (by-position-only as (zeros-of as) λ ns t → in-numbers (verdict-before ns t) [])
served 'c' p parts (blocks j n as) = shown (after-client as (zeros-of as) (period-of p) parts λ _ _ → [])
served 'l' p parts (blocks j n as) = shown (after-client as (zeros-of as) (period-of p) parts λ ns t → in-numbers (verdict-before ns t) (completed as verdict ns t))
served _   _ _     _               = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = by (numbers (suc (long cs)) cs)
  where
  answered : Nat → List Nat → Maybe Blocks → String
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
