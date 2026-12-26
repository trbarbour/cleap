{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26N, closed cases with results written by hand: records that just fit, records that
-- don't, what each costs, and a record that is cut short instead of given up.
module CA26N.Controls where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime
open import CA13I.Replay using (trace)
open import CA20L.Priced using (Priced ; priced ; gather ; select ; values ; walk)
open import CA20L.Product using (pair)
open import CA24N.Reach using (size)
open import CA24N.Reuse using (its-keys)
open import CA13A.Stream using (yield ; done)
open import CA26N.Building
open import CA26N.Flow using (in-flow)
open import CA26N.Scoped

private variable
  A B X : Set

a b c d : ID
a = false ∷ false ∷ []
b = false ∷ true ∷ []
c = true ∷ false ∷ []
d = true ∷ true ∷ []

one-two five-six : Tree Nat
one-two  = choice a (ret 1) (ret 2)
five-six = choice b (ret 5) (ret 6)

-- The pairs, and the entries that were made for them
priced-pairs : Nat → Nat → Decisions → Tree Nat → Tree Nat → Outcome (Nat × Nat) × Nat
priced-pairs l n δ t u = Limited-pairs.in-scope l n δ t u , Limited-pairs.in-scope-cost l n δ t u

------------------------------------------------------------------------
-- 1. A record of two entries, with room for two, for one and for none

four : Outcome (Nat × Nat)
four = outcome ((1 , 5) ∷ (1 , 6) ∷ (2 , 5) ∷ (2 , 6) ∷ []) exhausted

just-fits : priced-pairs 2 3 [] one-two five-six ≡ (four , 2)
just-fits = refl
-- One entry is made and thrown away.
given-up : priced-pairs 1 3 [] one-two five-six ≡ (four , 1)
given-up = refl
no-room : priced-pairs 0 3 [] one-two five-six ≡ (four , 0)
no-room = refl

in-turn-too : (in-flow 2 3 [] one-two five-six ≡ yield (1 , 5) (yield (1 , 6) (yield (2 , 5) (yield (2 , 6) (done exhausted)))))
            × (in-flow 1 3 [] one-two five-six ≡ yield (1 , 5) (yield (1 , 6) (yield (2 , 5) (yield (2 , 6) (done exhausted)))))
in-turn-too = refl , refl

-- The search after a record that was given up starts at the success, with its fuel and way.
own-states : Limited-traces.in-scope 1 3 [] one-two five-six ≡
  outcome (trace (1 , 5) ((b , false) ∷ (a , false) ∷ []) 1 ∷ trace (1 , 6) ((b , true) ∷ (a , false) ∷ []) 1
         ∷ trace (2 , 5) ((b , false) ∷ (a , true) ∷ []) 1 ∷ trace (2 , 6) ((b , true) ∷ (a , true) ∷ []) 1 ∷ []) exhausted
own-states = refl

------------------------------------------------------------------------
-- 2. A record that is too large, and smaller ones below it that fit. The success 1 uses the first
--    record, which would have four entries. Where `b` is decided, two are enough. The three
--    successes cost two entries each, so the bound is reached.

nested wide : Tree Nat
nested = choice a (ret 1) (choice b (ret 2) (ret 3))
wide   = choice b (choice c (ret 5) (ret 6)) (choice c (ret 7) (ret 8))

all-eight : Outcome (Nat × Nat)
all-eight = outcome ((1 , 5) ∷ (1 , 6) ∷ (1 , 7) ∷ (1 , 8) ∷ (2 , 5) ∷ (2 , 6) ∷ (3 , 7) ∷ (3 , 8) ∷ []) exhausted

inner-fit : priced-pairs 2 4 [] nested wide ≡ (all-eight , 6)
inner-fit = refl
all-fit : priced-pairs 4 4 [] nested wide ≡ (all-eight , 8)
all-fit = refl
bound-reached : times (successes 4 [] nested) 2 ≡ 6
bound-reached = refl

------------------------------------------------------------------------
-- 3. Fuel, status and the caller's decisions don't depend on the room.

rooms : (Nat → Set) → Set
rooms P = P 0 × (P 1 × P 9)

still-cut : rooms λ l → Limited-pairs.in-scope l 2 [] nested wide ≡ outcome [] cut
still-cut = refl , refl , refl
decided-before : rooms λ l → Limited-pairs.in-scope l 1 ((b , true) ∷ []) five-six wide ≡ outcome ((6 , 7) ∷ (6 , 8) ∷ []) exhausted
decided-before = refl , refl , refl

------------------------------------------------------------------------
-- 4. Wrong: the record keeps the entries that found room, and is used all the same.

cut-short : Nat → Priced X → Priced X
cut-short l (priced xs g) = priced (few l xs) g
  where
  few : Nat → List _ → List _
  few zero    xs       = []
  few (suc l) []       = []
  few (suc l) (x ∷ xs) = x ∷ few l xs

from-short : Nat → Nat → Tree Nat → Outcome Nat
from-short l n u = select (λ _ x → x) n (cut-short l (gather (λ _ x → x) n 0 [] [] u))
ShortIsEnough : Set
ShortIsEnough = (l n : Nat) (u : Tree Nat) → from-short l n u ≡ search n [] u
pairs-lost : ShortIsEnough → ⊥
pairs-lost h with cong (λ o → size (answers o)) (h 1 1 five-six)
... | ()

------------------------------------------------------------------------
-- 5. Entries aren't work. This tree has no answer, so its record fits without any room, and it has
--    been searched to the end. `visits` counts the ways that were tried.

barren : List ID → Tree Nat
barren []       = fail
barren (i ∷ is) = choice i (barren is) (barren is)

visits : Nat → Decisions → Tree Nat → Nat
visits n δ t = size (answers (search n δ (failures t)))
  where
  failures : Tree Nat → Tree Nat
  failures (ret _)        = fail
  failures (choice i t u) = choice i (failures t) (failures u)
  failures fail           = ret 0

no-entries : (Limited-pairs.in-scope-cost 0 9 [] one-two (barren (b ∷ c ∷ d ∷ [])) ≡ 0) × (visits 8 [] (barren (b ∷ c ∷ d ∷ [])) ≡ 8)
no-entries = refl , refl
