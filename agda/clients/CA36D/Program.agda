{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36D, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   c    CA35S's client and its limits
--   r    the same client, and its limits by region
-- The first number says how many solves lie between two looks at the client's limits (0: only between the rounds), and the second is the budget for
-- probes. Then comes the family as in CA31R.Program, and then how many parts the credit has, and these.
-- The answer after each part: CA35S's limits, the limits by region (for c the same ones again), how many probes were paid, and how many solves are left.
-- With a big letter R there comes in the end the number of regions, and for each one its two limits, how many members it has, and their names. Then
-- each question that was paid with their number first, the earliest first: 0 and the pair, or 1 and the triple.
module CA36D.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Language using (Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA21J.Tuples using (Selection)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Limits ; from-to)
open import CA30R.Program using (shown)
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (upper-first)
open import CA32D.Many using (if-gaining)
open import CA33F.Tail using (Asked ; question)
open import CA34H.Program using (period-of ; long ; as-number ; zeros-of)
open import CA36D.Client
open import CA36D.Regions using (regions)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

private variable
  j n : Nat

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

data Request : Set where
  request : (j n : Nat) → Family (Block j) n → (parts : List Nat) → Request

private
  -- The parts are the rest of the line. Their number must be right.
  finished : (j n : Nat) → Family (Block j) n → Nat → List Nat → Maybe Request
  finished j n as k ns = by k ns
    where
    by : Nat → List Nat → Maybe Request
    by zero    []       = just (request j n as ns)
    by (suc k) (_ ∷ ms) = by k ms
    by _       _        = nothing

  read-all : List Nat → Maybe Request
  read-all ns = a-number ns then λ j ns → a-number ns then λ n ns → a-family j n ns then λ as ns → a-number ns then λ k ns → finished j n as k ns

------------------------------------------------------------------------
-- The latest question is the first of the list.
in-order : List (Asked n) → List Nat → List Nat
in-order []       ns = ns
in-order (q ∷ qs) ns = in-order qs (by (question q))
  where
  by : Question _ → List Nat
  by (pair a b)     = 0 ∷ as-number a ∷ as-number b ∷ ns
  by (triple a b c) = 1 ∷ as-number a ∷ as-number b ∷ as-number c ∷ ns

each-one : List (List (Var n) × Limits) → List Nat → List Nat
each-one []                          ns = ns
each-one ((g , from-to l h) ∷ gs) ns = l ∷ h ∷ long g ∷ members g
  where
  members : List (Var _) → List Nat
  members []       = each-one gs ns
  members (i ∷ others) = as-number i ∷ members others

data What : Set where
  as-before by-regions in-full : What

module _ {j n : Nat} (as : Family (Block j) n) (zeros : Hints n) (period : Maybe Nat) (allowed : Nat) (what : What) where

  answers : Family Nat n → List Nat → List Nat
  answers ns parts = each-part parts (opening zeros allowed , 0)
    where
    open Regional if-gaining 0 joint tuples as ns upper-first period

    in-the-end : State → List Nat
    in-the-end s = by what
      where
      by : What → List Nat
      by in-full = long (regions (its-ledger s)) ∷ each-one (each-region if-gaining ns (its-ledger s) (regions (its-ledger s))) (long (paid s) ∷ in-order (paid s) [])
      by _       = []

    -- The two pairs of limits. The second one has the first one in it, which is computed once.
    looked : What → State → Limits → List Nat → List Nat
    looked w s k@(from-to l h) more = by w
      where
      with-second : Limits → List Nat
      with-second (from-to l′ h′) = l ∷ h ∷ l′ ∷ h′ ∷ more
      by : What → List Nat
      by as-before = with-second k
      by _         = with-second (by-region if-gaining ns (its-ledger s) k)

    each-part : List Nat → State × Nat → List Nat
    each-part []       (s , _) = in-the-end s
    each-part (a ∷ ps) w       = after (spend-more a w)
      where
      after : State × Nat → List Nat
      after (s , left) = looked what s (limits s) (probed s ∷ left ∷ each-part ps (s , left))

served : Char → (period allowed : Nat) → Request → String
served e p b (request j n as parts) = by e
  where
  numbered : What → String
  numbered w = shown (answers as (zeros-of as) (period-of p) b w (each tuples as) parts)
  by : Char → String
  by 'c' = numbered as-before
  by 'r' = numbered by-regions
  by 'R' = numbered in-full
  by _   = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = by (numbers (suc (long cs)) cs)
  where
  answered : Nat → Nat → Maybe Request → String
  answered p b nothing  = "not a request\n"
  answered p b (just q) = served e p b q

  by : Maybe (List Nat) → String
  by (just (p ∷ b ∷ ns)) = answered p b (read-all ns)
  by _                   = "not a request\n"

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every []       = ""
  every (l ∷ ls) = line l & every ls
