{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36F, closed cases with numbers written by hand. Six blocks on three bits x, y and z, the oldest first:
--   x is 0  |  y is 0  |  z is 0  |  x and y agree  |  all three agree, by a hidden name  |  everything
module CA36F.Controls where

open import Kics.Base
open import CA13H.Language using (Var ; _is_ ; _≐_ ; _≢_)
open import CA15C.Finite using (size)
open import CA27F.Union using (Block ; block)
open import CA29D.Forest using (Family)
open import CA35E.Controls using (three ; x ; y ; z)
open import CA36F.Batch
open import CA36F.Right using (batch-right)

pattern m₆ = inl tt
pattern m₅ = inr (inl tt)
pattern m₄ = inr (inr (inl tt))
pattern m₃ = inr (inr (inr (inl tt)))
pattern m₂ = inr (inr (inr (inr (inl tt))))
pattern m₁ = inr (inr (inr (inr (inr (inl tt)))))

-- The newest of four names is hidden, and the three positions agree with it.
all-agree : Block 3
all-agree = block 4 (((tt , inr (inr (inr (inl tt)))) , inr (inr (inl tt))) , inr (inl tt))
  (inl tt ≐ inr (inr (inr (inl tt))) ∷ inl tt ≐ inr (inr (inl tt)) ∷ inl tt ≐ inr (inl tt) ∷ [])

six : Family (Block 3) 6
six = (((((tt , three (x is false ∷ [])) , three (y is false ∷ [])) , three (z is false ∷ [])) , three (x ≐ y ∷ [])) , all-agree) , three []

groups-of : Plan 6 → List Nat
groups-of = each-of size

------------------------------------------------------------------------
-- 1. One group. The first three blocks share 000 only. The three requests come back in their order, the second one twice, and once with its
-- members in another order.

asked : List (Four 6)
asked = four m₁ m₂ m₃ m₄ ∷ four m₁ m₂ m₄ m₆ ∷ four m₁ m₂ m₃ m₅ ∷ four m₆ m₄ m₂ m₁ ∷ four m₁ m₂ m₄ m₆ ∷ []

in-order : (batch six (by-prefix asked) asked ≡ 1 ∷ 2 ∷ 1 ∷ 2 ∷ 2 ∷ []) × (batch six (by-frequency asked) asked ≡ 1 ∷ 2 ∷ 1 ∷ 2 ∷ 2 ∷ [])
in-order = refl , refl

------------------------------------------------------------------------
-- 2. Three requests that share their three newest members. By the oldest three there are three groups of one, and by frequency there is one group.

common-last : List (Four 6)
common-last = four m₁ m₄ m₅ m₆ ∷ four m₂ m₄ m₅ m₆ ∷ four m₃ m₄ m₅ m₆ ∷ []

frequency-finds-it : (groups-of (by-prefix common-last) ≡ 1 ∷ 1 ∷ 1 ∷ []) × (groups-of (by-frequency common-last) ≡ 3 ∷ [])
frequency-finds-it = refl , refl

their-replies : (batch six (by-prefix common-last) common-last ≡ 1 ∷ 1 ∷ 1 ∷ []) × (batch six (by-frequency common-last) common-last ≡ 1 ∷ 1 ∷ 1 ∷ [])
their-replies = refl , refl

-- Three requests of which each two share only two members. Nothing can be grouped, and without groups of one all are fresh.
apart : List (Four 6)
apart = four m₁ m₂ m₃ m₄ ∷ four m₁ m₂ m₅ m₆ ∷ four m₃ m₄ m₅ m₆ ∷ []

nothing-shared : (groups-of (by-frequency apart) ≡ 1 ∷ 1 ∷ 1 ∷ []) × ((without-single (by-frequency apart) ≡ []) × (batch six (without-single (by-frequency apart)) apart ≡ 1 ∷ 1 ∷ 1 ∷ []))
nothing-shared = refl , refl , refl

-- A pair is a group, and one request beside it isn't.
pair-stays : groups-of (without-single (by-prefix (four m₁ m₂ m₃ m₄ ∷ four m₁ m₄ m₅ m₆ ∷ four m₃ m₂ m₁ m₆ ∷ []))) ≡ 2 ∷ []
pair-stays = refl

-- The four ways to write a request have its members, each with another one last.
ways-tidy : each-of tidy (ways {6} (four m₁ m₂ m₃ m₄)) ≡ four m₁ m₂ m₃ m₄ ∷ four m₁ m₂ m₃ m₄ ∷ four m₁ m₂ m₃ m₄ ∷ four m₁ m₂ m₃ m₄ ∷ []
ways-tidy = refl

------------------------------------------------------------------------
-- 3. One request, and none

alone : (batch six (by-frequency (four m₂ m₃ m₅ m₆ ∷ [])) (four m₂ m₃ m₅ m₆ ∷ []) ≡ 1 ∷ []) × (batch six (by-frequency []) [] ≡ [])
alone = refl , refl

------------------------------------------------------------------------
-- 4. A plan about other requests, and one that has a request in it twice. The replies stay right.

other-plan : batch six ((four m₂ m₃ m₄ m₅ ∷ four m₂ m₃ m₄ m₅ ∷ []) ∷ [] ∷ (four m₆ m₂ m₁ m₄ ∷ []) ∷ []) asked ≡ 1 ∷ 2 ∷ 1 ∷ 2 ∷ 2 ∷ []
other-plan = refl

for-all : (p : Plan 6) (fs : List (Four 6)) → batch six p fs ≡ fresh-all six fs
for-all = batch-right six

------------------------------------------------------------------------
-- 5. Three blocks without a common tuple: x is 0, y is 0, and x and y differ. Fourth blocks aren't looked at.

empty-three : Family (Block 3) 5
empty-three = ((((tt , three (x is false ∷ [])) , three (y is false ∷ [])) , three (x ≢ y ∷ [])) , all-agree) , three []

groups-of-five : Plan 5 → List Nat
groups-of-five = each-of size

empty-asked : List (Four 5)
empty-asked = four m₅′ m₄′ m₃′ m₂′ ∷ four m₅′ m₄′ m₃′ m₁′ ∷ []
  where
  m₁′ = inl tt
  m₂′ = inr (inl tt)
  m₃′ = inr (inr (inl tt))
  m₄′ = inr (inr (inr (inl tt)))
  m₅′ = inr (inr (inr (inr (inl tt))))

none-shared : (groups-of-five (by-frequency empty-asked) ≡ 2 ∷ []) × (batch empty-three (by-frequency empty-asked) empty-asked ≡ 0 ∷ 0 ∷ [])
none-shared = refl , refl
