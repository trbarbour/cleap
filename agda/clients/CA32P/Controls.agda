{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32P, closed cases with numbers written by hand: the two families that pairs and triples
-- can't tell apart, what is given back, and wrong ways to go on.
module CA32P.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13H.Language using (Var ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Controls using (x-true ; by-table)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31D.Controls using (even-sum ; odd-sum)
open import CA31R.Controls using (one-too-many ; same-answers)
open import CA31R.Right using () renaming (module OfBlocks to Old)
open import CA31R.Tight using (three-first ; module Tight)
open import CA32P.Escape

private variable
  j n : Nat

-- CA31R's client with so many solves, `more` solves for the way out, and questions for the four:
-- the limits, the solves and the questions that are left
run : Nat → Nat → Nat → Family (Block j) 4 → Limits × (Nat × Nat)
run given more spare as = by (Blocks.after-parts three-first nothing (given ∷ []) more spare as)
  where
  by : Outcome 4 → Limits × (Nat × Nat)
  by o = around o , left o , Outcome.spare o

------------------------------------------------------------------------
-- 1. The two families with 7 and 8 tuples. With all pairs and triples the limits are 7 and 8 for
-- both. One question for the four decides.

decides : (run 10 0 1 even-sum ≡ (from-to 7 7 , 0 , 0)) × ((run 10 0 1 odd-sum ≡ (from-to 8 8 , 0 , 0)) × ((run 10 0 0 even-sum ≡ (from-to 7 8 , 0 , 0)) × (run 10 0 0 odd-sum ≡ (from-to 7 8 , 0 , 0))))
decides = refl , refl , refl , refl

numbers : (by-table even-sum ≡ 7) × (by-table odd-sum ≡ 8)
numbers = refl , refl

-- The client may have solved a part, or nothing. Then the way out completes the pairs and triples.
completes : (run 4 6 1 even-sum ≡ (from-to 7 7 , 0 , 0)) × (run 0 12 3 odd-sum ≡ (from-to 8 8 , 2 , 2))
completes = refl , refl

-- Too few solves: the question for the four isn't asked, and is left. One can go on from the
-- ledger that was reached, and the solves so far aren't paid again.
goes-on : let ns = each tuples even-sum
              o  = Attempt.attempt joint tuples even-sum ns (fresh ns) (from-to 0 16) 7 1
              o′ = Attempt.attempt joint tuples even-sum ns (reached o) (around o) 3 1 in
          (left o ≡ 0) × ((Outcome.spare o ≡ 1) × ((around o′ ≡ from-to 7 7) × ((left o′ ≡ 0) × (Outcome.spare o′ ≡ 0))))
goes-on = refl , refl , refl , refl , refl

------------------------------------------------------------------------
-- 2. What is given back

-- The limits met before: nothing is used up.
all-alike : Family (Block 2) 4
all-alike = (((tt , x-true) , x-true) , x-true) , x-true

already-known : (run 3 5 1 all-alike ≡ (from-to 2 2 , 5 , 1)) × (by-table all-alike ≡ 2)
already-known = refl , refl

-- A triple is empty. So the four share nothing, and the question is left, though the limits of the
-- pairs and triples don't meet.
private
  x y z : Var 3
  x = inl tt
  y = inr (inl tt)
  z = inr (inr (inl tt))

  says : Problem 3 → Block 3
  says = block 3 (((tt , z) , y) , x)

empty-triple : Family (Block 3) 4
empty-triple = (((tt , says (z is false ∷ [])) , says (y ≐ z ∷ [])) , says (x ≐ z ∷ [])) , says (y ≢ x ∷ [])

not-asked : (run 10 0 0 empty-triple ≡ (from-to 6 7 , 0 , 0)) × ((run 10 0 1 empty-triple ≡ (from-to 7 7 , 0 , 1)) × (by-table empty-triple ≡ 7))
not-asked = refl , refl , refl

-- CA31R's client stops here after nine solves, with a triple that can't make its upper limit
-- smaller. The way out needs that triple, and pays it with the solve that was left.
one-more : (run 10 0 0 one-too-many ≡ (from-to 27 28 , 1 , 0)) × ((run 10 0 1 one-too-many ≡ (from-to 28 28 , 0 , 0)) × (by-table one-too-many ≡ 28))
one-more = refl , refl , refl

------------------------------------------------------------------------
-- 3. Wrong on purpose

-- The fourth number can't be inferred. The two families have the same singles, pairs and triples, so
-- after any questions in any order their ledgers are the same. The four share 1 tuple and 0.
fourth : Family (Block j) 4 → Nat
fourth = all-four joint tuples

fourths : (fourth even-sum ≡ 1) × (fourth odd-sum ≡ 0)
fourths = refl , refl

no-inference : (rule : Ledger 4 → Nat) (qs : List (Question 4)) →
               rule (Old.all-solved even-sum odd-sum refl same-answers three-first nothing even-sum qs (fresh (each tuples even-sum))) ≡ fourth even-sum →
               rule (Old.all-solved even-sum odd-sum refl same-answers three-first nothing odd-sum qs (fresh (each tuples even-sum))) ≡ fourth odd-sum → ⊥
no-inference = Old.no-rule even-sum odd-sum refl same-answers three-first nothing 1 0 λ ()

-- The pairs taken off before the triples are added: 4 times 2 less 12 stops at 0. The sum is 6, and
-- the number is 2.
sums : Family (Block j) 4 → Nat × (Nat × Nat)
sums as = total-of six-pairs , total-of four-triples , Attempt.singles joint tuples as (each tuples as)
  where
  total-of : List (Question 4) → Nat
  total-of qs = total (each-answer qs)
    where
    each-answer : List (Question 4) → List Nat
    each-answer []       = []
    each-answer (q ∷ qs) = answer joint tuples as q ∷ each-answer qs

too-early : let ps , ts , ss = sums all-alike in ((((ss - ps) + ts) - fourth all-alike) ≡ 6) × (((ss + ts) - (ps + fourth all-alike)) ≡ 2)
too-early = refl , refl

-- The four are asked for before the triples are complete. CA31R's client left out the first triple,
-- and the ledger is sure of 0 for it. It has 2 tuples. So the sum is 26, below the lower limit 27.
sure-of : List Nat
sure-of = each-one four-triples
  where
  ns = each tuples one-too-many
  reached-by : Ledger 4
  reached-by = T.ledger-of (fst (T.resume 10 T.start))
    where module T = Tight joint tuples one-too-many ns three-first nothing
  each-one : List (Question 4) → List Nat
  each-one []       = []
  each-one (q ∷ qs) = known ns reached-by q ∷ each-one qs

left-out : (sure-of ≡ 0 ∷ 2 ∷ 1 ∷ 2 ∷ []) × ((answer joint tuples one-too-many (triple p₁ p₂ p₃) ≡ 2)
         × (let ps , ts , ss = sums one-too-many in (((ss + total sure-of) - (ps + fourth one-too-many)) ≡ 26) × (((ss + ts) - (ps + fourth one-too-many)) ≡ 28)))
left-out = refl , refl , refl , refl
