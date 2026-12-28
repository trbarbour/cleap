{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32P, what computes: a way out for four members, when CA31R's client can't decide.
--
-- The question how much all four share has an allowance of its own, apart from that for pairs and
-- triples. Before it is asked, the six pairs and the four triples are completed from the ordinary
-- allowance. A question whose number the ledger has already isn't paid again. Then
--   * if the limits meet with this, the question isn't asked;
--   * if some triple is empty, the four share nothing, and it isn't asked either;
--   * otherwise it is asked, once.
-- The number is the sum of singles and triples, less the sum of pairs and the four. There is one
-- subtraction, at the end.
--
-- If the ordinary allowance is too small, what was paid stays in the ledger, and one can go on later.

module CA32P.Escape where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Var)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31E.Resume using (meets ; unasked)
open import CA31R.Client using (narrower)
open import CA31R.Tight using (Step ; bounds ; module Tight)

private variable
  n : Nat

p₁ p₂ p₃ p₄ : Var 4
p₁ = inr (inr (inr (inl tt)))
p₂ = inr (inr (inl tt))
p₃ = inr (inl tt)
p₄ = inl tt

-- As in Four.agda
six-pairs four-triples : List (Question 4)
six-pairs    = pair p₁ p₂ ∷ pair p₁ p₃ ∷ pair p₁ p₄ ∷ pair p₂ p₃ ∷ pair p₂ p₄ ∷ pair p₃ p₄ ∷ []
four-triples = triple p₁ p₂ p₃ ∷ triple p₁ p₂ p₄ ∷ triple p₁ p₃ p₄ ∷ triple p₂ p₃ p₄ ∷ []

------------------------------------------------------------------------
-- 1. The number that a ledger has for a question that isn't worth a solve

Order : Nat → Set
Order n = Var n × (Var n × Var n)

-- A solved triple is stored for one order of its members only.
found : Ledger n → Order n → Nat
found t (a , b , c) = found-third a (thirds (look t b c))

most-found : Ledger n → Order n → List (Order n) → Nat
most-found t o []        = found t o
most-found t o (o′ ∷ os) = larger (found t o) (most-found t o′ os)

other-orders : (a b c : Var n) → List (Order n)
other-orders a b c = (a , c , b) ∷ (b , a , c) ∷ (b , c , a) ∷ (c , a , b) ∷ (c , b , a) ∷ []

known : Family Nat n → Ledger n → Question n → Nat
known ns t (pair a b)     = low (look t a b)
known ns t (triple a b c) = larger (certain ns t a b c) (most-found t (a , b , c) (other-orders a b c))

------------------------------------------------------------------------

total : List Nat → Nat
total []       = 0
total (x ∷ xs) = from x xs
  where
  from : Nat → List Nat → Nat
  from x []       = x
  from x (y ∷ ys) = x + from y ys

some-zero : List Nat → Bool
some-zero []             = false
some-zero (zero ∷ xs)    = true
some-zero (suc _ ∷ xs)   = some-zero xs

-- All numbers, or the allowance is used up
data Counted (n : Nat) : Set where
  full  : List Nat → Ledger n → Nat → Counted n
  short : Ledger n → Counted n

with-number : Nat → Counted n → Counted n
with-number v (full vs t left) = full (v ∷ vs) t left
with-number v (short t)        = short t

record Outcome (n : Nat) : Set where
  constructor outcome
  field
    reached : Ledger n
    around  : Limits
    left    : Nat            -- of the solves for pairs and triples
    spare   : Nat            -- of the questions for all four
open Outcome public

exactly : Nat → Limits
exactly u = from-to u u

stored : Ledger n → Question n → Nat → Ledger n
stored t (pair a b)     = pair-solved t a b
stored t (triple a b c) = triple-solved t a b c

module _ {X : Set} (meet : X → X → X) (number : X → Nat) where

  answer : Family X n → Question n → Nat
  answer xs (pair a b)     = number (meet (at xs a) (at xs b))
  answer xs (triple a b c) = number (meet (meet (at xs a) (at xs b)) (at xs c))

  all-four : Family X 4 → Nat
  all-four xs = number (meet (meet (meet (at xs p₁) (at xs p₂)) (at xs p₃)) (at xs p₄))

  module Count (xs : Family X n) (ns : Family Nat n) where

    mutual

      count : List (Question n) → Ledger n → Nat → Counted n
      count []       t left = full [] t left
      count (q ∷ qs) t left = count-if q qs t left (unasked ns t q)

      count-if : Question n → List (Question n) → Ledger n → Nat → Bool → Counted n
      count-if q qs t left       false = with-number (known ns t q) (count qs t left)
      count-if q qs t zero       true  = short t
      count-if q qs t (suc left) true  = paid-for q qs t left (answer xs q)

      -- The answer is an argument, so it is worked out once.
      paid-for : Question n → List (Question n) → Ledger n → Nat → Nat → Counted n
      paid-for q qs t left v = with-number v (count qs (stored t q v) left)

  module Attempt (xs : Family X 4) (ns : Family Nat 4) where
    open Count xs ns

    singles : Nat
    singles = total (at ns p₁ ∷ at ns p₂ ∷ at ns p₃ ∷ at ns p₄ ∷ [])

    -- Given are the sums of the pairs and of the triples, whether a triple is empty, and whether the limits meet.
    decide : Ledger 4 → Limits → Nat → Nat → (pairs triples : Nat) → (empty meet : Bool) → Outcome 4
    decide t k left s ps ts _     true  = outcome t k left (suc s)
    decide t k left s ps ts true  false = outcome t (exactly ((singles + ts) - ps)) left (suc s)
    decide t k left s ps ts false false = outcome t (exactly ((singles + ts) - (ps + all-four xs))) left s

    not-enough : Limits → Nat → Ledger 4 → Outcome 4
    not-enough k s t = outcome t (narrower k (bounds ns t)) 0 (suc s)

    after-triples : Limits → Nat → Nat → Counted 4 → Outcome 4
    after-triples k s ps (short t)        = not-enough k s t
    after-triples k s ps (full ts t left) = with-limits (narrower k (bounds ns t))
      where
      with-limits : Limits → Outcome 4
      with-limits k = decide t k left s ps (total ts) (some-zero ts) (meets k)

    after-pairs : Limits → Nat → Counted 4 → Outcome 4
    after-pairs k s (short t)        = not-enough k s t
    after-pairs k s (full ps t left) = after-triples k s (total ps) (count four-triples t left)

    -- What is known, the best limits, the solves for pairs and triples, and the questions for all four
    attempt : Ledger 4 → Limits → Nat → Nat → Outcome 4
    attempt t k left zero    = outcome t k left 0
    attempt t k left (suc s) = choose (meets k) (outcome t k left (suc s)) (after-pairs k s (count six-pairs t left))

  -- CA31R's client with these parts, and then the way out with what they leave and `more` solves
  module Opened (steps : List Step) (period : Maybe Nat) where

    after-parts : List Nat → (more spare : Nat) → Family X 4 → Outcome 4
    after-parts parts more spare xs = from (each number xs)
      where
      from : Family Nat 4 → Outcome 4
      from ns = by (T.add-all parts (T.start , 0))
        where
        module T = Tight meet number xs ns steps period
        by : T.Account → Outcome 4
        by (c , left) = Attempt.attempt xs ns (T.ledger-of c) (T.best c) (left + more) spare

module Blocks {j : Nat} = Opened {Block j} joint tuples
