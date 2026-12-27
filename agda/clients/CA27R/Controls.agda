{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27R, closed cases with results written by hand, and what goes wrong without each premise.
module CA27R.Controls where

open import Kics.Base
open import Kics.Runtime
open import Kics.Types
open import Meaning.Demand using (Exp ; ∅ ; _▸_ ; nat ; _⊗_)
open import Search.Programs using (numᴸ)
open import CA10F.Workload using (triangleᴱ ; triangleᴸ)
open import CA13A.Stream using (yield ; done)
open import CA21N.Programs using (capturedᴱ ; capturedᴸ ; besideᴸ ; besideᴱ)
open import CA26M.Controls using (counts ; flat-number ; no-word ; hidden)
open import CA26M.Forecast using (all-still)
open import CA26M.Order using (tops)
open import CA26M.Programs using (earlyᴱ ; earlyᴸ ; lateᴱ ; lateᴸ)
open import CA26N.Scoped using (times ; successes)
open import CA27R.Choice
open import CA27R.Programs

Source : Set
Source = Exp (∅ ▸ nat) (nat ⊗ nat)

-- The values for a number, from the first supply
at : (Supply → Natᴸ → Pairᴸ) → Nat → Pairᴸ
at f p = f (left []) (numᴸ p)

-- The usual choice, with `unknown` taken as the ordinary product
usual : Source → Product
usual e = Chosen.choice-made (where-it-pays ordinary) e (all-still ∅ (∅ ▸ nat))

-- The entries that are made with fuel for everything
made : Product → Nat → Pairᴸ → Nat
made p l v = entries p l 9 [] (fst (fields v)) (snd (fields v))

------------------------------------------------------------------------
-- 1. The number 1, so `x` is 1 or 0

five : List (Nat × Nat)
five = (1 , 1) ∷ (1 , 0) ∷ (0 , 1) ∷ (0 , 0) ∷ (0 , 0) ∷ []

-- With room, with one entry too few and with none, and for every forecast
same-answers : let ans = λ (p : Product) l → pairs p l 3 [] (fst (fields (at capturedᴸ 1))) (snd (fields (at capturedᴸ 1))) in
               (ans ordinary 0 ≡ outcome five exhausted) × ((ans limited 2 ≡ outcome five exhausted) × ((ans limited 1 ≡ outcome five exhausted) × (ans limited 0 ≡ outcome five exhausted)))
same-answers = refl , refl , refl , refl

chosen-in-order : Chosen.chosen-in-turn (where-it-pays ordinary) barrenᴱ (all-still ∅ (∅ ▸ nat)) 1 3 [] (at barrenᴸ 1)
                ≡ yield (1 , 1) (yield (1 , 0) (yield (0 , 0) (done exhausted)))
chosen-in-order = refl

------------------------------------------------------------------------
-- 2. The entries for the number 2. The records have three, two and one.

fits-exactly : made limited 3 (at capturedᴸ 2) ≡ 6
fits-exactly = refl
-- The first record is given up after two entries, and the search does its work.
one-too-few : made limited 2 (at capturedᴸ 2) ≡ 5
one-too-few = refl
nothing-allowed : made limited 0 (at capturedᴸ 2) ≡ 0
nothing-allowed = refl

for-each-choice : (made (usual capturedᴱ) 3 (at capturedᴸ 2) ≡ 6) × ((made (usual earlyᴱ) 3 (at earlyᴸ 2) ≡ 6) × ((made (usual triangleᴱ) 3 (at triangleᴸ 2) ≡ 0) × (made (usual lateᴱ) 3 (at lateᴸ 2) ≡ 0)))
for-each-choice = refl , refl , refl , refl

------------------------------------------------------------------------
-- 3. A right forecast and no reuse: as many entries as for `captured`, three records, and three
--    successes to use them.

barren-pays : (usual barrenᴱ ≡ limited) × ((made limited 3 (at barrenᴸ 2) ≡ 6) × (counts 9 [] (fields (at barrenᴸ 2)) ≡ (3 , 3)))
barren-pays = refl , refl , refl

captured-gains : counts 9 [] (fields (at capturedᴸ 2)) ≡ (3 , 6)
captured-gains = refl

------------------------------------------------------------------------
-- 4. THE BOUND NEEDS THE FORECAST. There are three ways through the shared draws of `late`. With
--    three entries for each there would be nine, and there are 18: the shared draws come last, so
--    all is made again for each of the first field's own three numbers.

without-forecast : (made limited 3 (at lateᴸ 2) ≡ 18) × (made limited 3 (at earlyᴸ 2) ≡ 6)
without-forecast = refl , refl

------------------------------------------------------------------------
-- 5. A WRONG WORD OF THE CALLER costs entries and no answer. `hidden` is `suc (upTo 2)`. Said to hold
--    nothing but choices, it has one way through its draws, and there are more records than one.

said-flat not-said : Product
said-flat = Chosen.choice-made (where-it-pays ordinary) besideᴱ (tt , flat-number)
not-said  = Chosen.choice-made (where-it-pays ordinary) besideᴱ (tt , no-word)

wrong-word : (said-flat ≡ limited) × (not-said ≡ ordinary)
wrong-word = refl , refl

more-than-said : (times (successes 9 [] (tops hidden)) 4 ≡ 4) × (made said-flat 4 (besideᴸ (left []) hidden) ≡ 18)
more-than-said = refl , refl
