{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25N, closed sequences with results written by hand, and sequences that keep no allowance.
module CA25N.Controls where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime
open import CA20L.Controls using (size)
open import CA20L.Priced using (values)
open import CA20L.Product using (pair)
open import CA23K.Inspect using (Finding ; apart ; inspect)
open import CA23K.Shapes using (line ; late)
open import CA25N.Purse
open import CA25N.Restored
open import CA25N.Series
open import CA25N.Shapes

-- Two lines of two splits have five nodes each and are apart: ten looks and 2 · 2 comparisons. In
-- `bad` the second line ends with the first line's top key: ten looks and 2 + 2 + 2 comparisons.
good bad bare : Job Nat Nat
good = job (line true 2) (line false 2) 9 []
bad  = job (line true 2) (late 2) 9 []
bare = job (ret 1) (ret 2) 9 []

------------------------------------------------------------------------
-- 1. Used and left are together what there was, call by call and in all.

mixed : List (Job Nat Nat)
mixed = good ∷ bad ∷ good ∷ []

mixed-bills : (bills whole (purse 30 30) mixed ≡ purse 10 4 ∷ purse 10 6 ∷ purse 10 4 ∷ []) × (in-the-end whole (purse 30 30) mixed ≡ purse 0 16)
mixed-bills = refl , refl
mixed-found : (found whole (purse 30 30) mixed ≡ true ∷ false ∷ true ∷ []) × (found whole (purse 29 30) mixed ≡ true ∷ false ∷ false ∷ [])
mixed-found = refl , refl
one-look-short : (bills whole (purse 29 30) mixed ≡ purse 10 4 ∷ purse 10 6 ∷ purse 9 4 ∷ []) × (in-the-end whole (purse 29 30) mixed ≡ purse 0 16)
one-look-short = refl , refl

------------------------------------------------------------------------
-- 2. The first pair is found apart and takes all the comparisons. Then no tree is read any more,
--    though 90 looks are left. CA23K's test would read on up to the second tree's first key.

goods : List (Job Nat Nat)
goods = good ∷ good ∷ good ∷ []

used-up : (found whole (purse 100 4) goods ≡ true ∷ false ∷ false ∷ [])
        × ((bills whole (purse 100 4) goods ≡ purse 10 4 ∷ nothing-spent ∷ nothing-spent ∷ []) × (in-the-end whole (purse 100 4) goods ≡ purse 90 0))
used-up = refl , refl , refl
would-read-on : used 90 0 (first good) (second good) ≡ purse 6 0
would-read-on = refl
-- What this gives up: two trees without a split could still be found apart for nothing.
given-up : (finds whole (purse 9 0) bare ≡ Finding.no-compares 9) × (inspect 9 0 (first bare) (second bare) ≡ apart 7 0)
given-up = refl , refl

-- The answers don't depend on any of it.
good-pairs : List (Nat × Nat)
good-pairs = (2 , 2) ∷ (2 , 1) ∷ (2 , 0) ∷ (1 , 2) ∷ (1 , 1) ∷ (1 , 0) ∷ (0 , 2) ∷ (0 , 1) ∷ (0 , 0) ∷ []
bad-pairs : List (Nat × Nat)
bad-pairs = (2 , 2) ∷ (2 , 1) ∷ (2 , 0) ∷ (1 , 2) ∷ (1 , 1) ∷ (1 , 100) ∷ (0 , 2) ∷ (0 , 1) ∷ (0 , 100) ∷ []
mixed-answers : List (Outcome (Nat × Nat))
mixed-answers = outcome good-pairs exhausted ∷ outcome bad-pairs exhausted ∷ outcome good-pairs exhausted ∷ []
same-answers : (each result (Pairs.series whole (purse 30 30) mixed) ≡ mixed-answers) × ((each result (Pairs.series whole (purse 100 4) mixed) ≡ mixed-answers)
             × ((each result (Pairs.series whole (purse 0 0) mixed) ≡ mixed-answers) × (each result (Pairs.series (at-most (purse 10 5)) (purse 25 9) mixed) ≡ mixed-answers)))
same-answers = refl , refl , refl , refl

------------------------------------------------------------------------
-- 3. Two tests that fail late take everything. With a limit for each, something is left for the
--    third pair. The limit is no gift: what isn't there isn't granted.

late-ones : List (Job Nat Nat)
late-ones = bad ∷ bad ∷ good ∷ []

without-limit : (found whole (purse 100 12) late-ones ≡ false ∷ false ∷ false ∷ []) × (bills whole (purse 100 12) late-ones ≡ purse 10 6 ∷ purse 10 6 ∷ nothing-spent ∷ [])
without-limit = refl , refl
with-limit : (found (at-most (purse 10 4)) (purse 100 12) late-ones ≡ false ∷ false ∷ true ∷ []) × (bills (at-most (purse 10 4)) (purse 100 12) late-ones ≡ purse 10 4 ∷ purse 10 4 ∷ purse 10 4 ∷ [])
with-limit = refl , refl
no-gift : (granted (at-most (purse 10 4)) (purse 7 90) ≡ purse 7 4) × (held (at-most (purse 10 4)) (purse 7 90) ≡ purse 0 86)
no-gift = refl , refl

------------------------------------------------------------------------
-- 4. Wrong: the comparisons are given back before each call, and the looks are not. Three pairs use
--    three times the comparisons of the allowance. No answer shows it.

Keeps : Again → Set
Keeps again = (p : Purse) (js : List (Job Nat Nat)) → Within (total (used-by again whole p p js)) p

bads : List (Job Nat Nat)
bads = bad ∷ bad ∷ bad ∷ []

given-back-bills : (total (used-by comparisons-again whole (purse 100 6) (purse 100 6) bads) ≡ purse 30 18) × ((total (used-by both-again whole (purse 10 6) (purse 10 6) bads) ≡ purse 30 18)
                 × (total (used-by as-left whole (purse 100 6) (purse 100 6) bads) ≡ purse 10 6))
given-back-bills = refl , refl , refl

private
  too-many : (r c : Nat) → suc (c + r) ≡ 0 → ⊥
  too-many r c ()
  down : Nat → Nat
  down zero    = zero
  down (suc n) = n
  six-less : Purse → Nat
  six-less p = down (down (down (down (down (down (compares p))))))

comparisons-not-kept : Keeps comparisons-again → ⊥
comparisons-not-kept h = let r , e = h (purse 100 6) bads in too-many (compares r) 11 (cong six-less e)
both-not-kept : Keeps both-again → ⊥
both-not-kept h = let r , e = h (purse 100 6) bads in too-many (compares r) 11 (cong six-less e)

no-answer-shows-it : each result (Given-back.series-by (λ _ b → b) (λ _ a _ b → a , b) values comparisons-again whole (purse 100 6) (purse 100 6) bads)
                   ≡ each result (Pairs.series whole (purse 100 6) bads)
no-answer-shows-it = refl

------------------------------------------------------------------------
-- 5. A dear test beside a search that is cut at once: 2^12 ends and three units of fuel.

dear : Job Nat Nat
dear = job (line true 3) (wide-late 12) 3 []

dear-bills : (bills (at-most (purse 20 50)) (purse 50 1000) (dear ∷ dear ∷ dear ∷ dear ∷ []) ≡ purse 20 36 ∷ purse 20 36 ∷ purse 10 9 ∷ nothing-spent ∷ [])
           × (size (answers (search 3 [] (pair (first dear) (second dear)))) ≡ 0)
dear-bills = refl , refl
