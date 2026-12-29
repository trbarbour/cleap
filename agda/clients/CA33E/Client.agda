{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33E, what computes, second part: the interval read off a ledger, and CA32P's way out for four
-- members with it.
--
--   * `read` says which pairs and triples have no exact answer in the ledger, or gives the limits.
--   * `attempt` completes the pairs and triples from the ordinary allowance, as CA32P does. Then the
--     question for all four is asked only if the interval has more than one number, and only if it is
--     allowed. Without an allowance for it the limits are those of the interval.
--
-- CA32P's two tests, whether CA31R's limits meet and whether a triple is empty, aren't made here.
-- An empty triple makes the interval 0 to 0.

module CA33E.Client where

open import Kics.Base
open import CA13D.Arithmetic using (choose)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Spend using (Question)
open import CA31E.Resume using (meets ; unasked)
open import CA31R.Client using (narrower)
open import CA31R.Tight using (Step ; bounds ; module Tight)
open import CA32P.Escape hiding (module Attempt ; module Opened ; module Blocks)
open import CA33E.Interval

-- The singles in a family, the pairs and the triples in CA32P's order
proper-of : Family Nat 4 → List Nat → List Nat → Proper
proper-of ns (wx ∷ wy ∷ wz ∷ xy ∷ xz ∷ yz ∷ _) (wxy ∷ wxz ∷ wyz ∷ xyz ∷ _) = proper (at ns p₁) (at ns p₂) (at ns p₃) (at ns p₄) wx wy wz xy xz yz wxy wxz wyz xyz
proper-of ns _ _ = proper 0 0 0 0 0 0 0 0 0 0 0 0 0 0

------------------------------------------------------------------------
-- 1. Reading only

data Told : Set where
  needs : Question 4 → List (Question 4) → Told      -- without an exact answer
  tells : (all-four union : Limits) → Told

module _ (ns : Family Nat 4) (t : Ledger 4) where

  without-answer : List (Question 4) → List (Question 4)
  without-answer []       = []
  without-answer (q ∷ qs) = choose (unasked ns t q) (q ∷ without-answer qs) (without-answer qs)

  answers : List (Question 4) → List Nat
  answers []       = []
  answers (q ∷ qs) = known ns t q ∷ answers qs

  told : List (Question 4) → Proper → Told
  told (q ∷ qs) _ = needs q qs
  told []       c = tells (four-limits c) (union-limits c)

  read : Told
  read = told (without-answer (six-pairs ++ four-triples)) (proper-of ns (answers six-pairs) (answers four-triples))

------------------------------------------------------------------------
-- 2. The way out

module Settle {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X 4) (ns : Family Nat 4) where
  open Count meet number xs ns

  -- With whether the interval has one number
  settle-if : Ledger 4 → Limits → (left : Nat) → Proper → (spare : Nat) → Bool → Outcome 4
  settle-if t k left c s       true  = outcome t (union-limits c) left s
  settle-if t k left c zero    false = outcome t (narrower k (union-limits c)) left zero
  settle-if t k left c (suc s) false = outcome t (exactly (union-with c (all-four meet number xs))) left s

  settle : Ledger 4 → Limits → (left spare : Nat) → Proper → Outcome 4
  settle t k left s c = settle-if t k left c s (meets (four-limits c))

  not-enough : Limits → Nat → Ledger 4 → Outcome 4
  not-enough k s t = outcome t (narrower k (bounds ns t)) 0 s

  after-triples : Limits → Nat → List Nat → Counted 4 → Outcome 4
  after-triples k s ps (short t)        = not-enough k s t
  after-triples k s ps (full ts t left) = settle t k left s (proper-of ns ps ts)

  after-pairs : Limits → Nat → Counted 4 → Outcome 4
  after-pairs k s (short t)        = not-enough k s t
  after-pairs k s (full ps t left) = after-triples k s ps (count four-triples t left)

  -- As in CA32P: what is known, the best limits, the solves for pairs and triples, and the questions for all four
  attempt : Ledger 4 → Limits → Nat → Nat → Outcome 4
  attempt t k left s = choose (meets k) (outcome t k left s) (after-pairs k s (count six-pairs t left))

-- CA31R's client with these parts, and then the way out with what they leave and `more` solves
module Opened {X : Set} (meet : X → X → X) (number : X → Nat) (steps : List Step) (period : Maybe Nat) where

  after-parts : List Nat → (more spare : Nat) → Family X 4 → Outcome 4
  after-parts parts more spare xs = from (each number xs)
    where
    from : Family Nat 4 → Outcome 4
    from ns = by (T.add-all parts (T.start , 0))
      where
      module T = Tight meet number xs ns steps period
      by : T.Account → Outcome 4
      by (c , left) = Settle.attempt meet number xs ns (T.ledger-of c) (T.best c) (left + more) spare

module Blocks {j : Nat} = Opened {Block j} joint tuples
