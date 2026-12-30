{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34N, closed cases, each computed by Agda: a place whose fuel is 10^9, zero or a neighbour, as the text
-- of one place and in the text of several, with answers written by hand. The comparison in Before would go
-- through 10^9 units here.
module CA34N.Controls where

open import Kics.Base
open import Kics.Runtime using (Decisions)
open import CA14C.Program using (map)
open import CA22B.Text using (write)
open import CA23G.Cursor using (ask)
open import CA29C.Controls using (one)
open import CA30I.Reader using (shown ; after)
open import CA32I.Controls using (fork ; fork-numbers)
open import CA32I.Saved using (Here ; Refusal ; other-version ; other-plan ; other-run ; malformed ; block)
import CA33I.Together as Several
open import CA34N.Restore
open import CA34N.Right using (onward)

billion : Nat
billion = 1000000000

-- CA32I's `fork`, with the fuel g and one more first decision or none. The place is the row 1 0 on the left.
one-text : Nat → List Nat → List Nat
one-text g given = 1 ∷ (fork-numbers ++ g ∷ (given ++ 1 ∷ 1 ∷ 1 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ []))

no-given : List Nat
no-given = 0 ∷ []

from-one : (f : Nat) → List Nat → Refusal ⊎ List (List Bool)
from-one f ns = onward fork f [] 9 (restore fork f [] (write ns))

rest-of-fork : List (List Bool)
rest-of-fork = (true ∷ false ∷ []) ∷ (true ∷ []) ∷ []

same-fuel : (from-one billion (one-text billion no-given) ≡ inr rest-of-fork) × (from-one 5 (one-text 5 no-given) ≡ inr rest-of-fork)
same-fuel = refl , refl

other-fuels : (from-one billion (one-text 999999999 no-given) ≡ inl other-run) × (from-one 999999999 (one-text billion no-given) ≡ inl other-run)
            × (from-one billion (one-text 0 no-given) ≡ inl other-run) × (from-one 0 (one-text billion no-given) ≡ inl other-run) × (from-one 0 (one-text 1 no-given) ≡ inl other-run)
other-fuels = refl , refl , refl , refl , refl

-- The same fuel isn't enough: here `one` was decided before. And with a fuel of 0 the text is right, but the place isn't paid for.
others-stay : (from-one billion (one-text billion (1 ∷ 1 ∷ 1 ∷ 0 ∷ [])) ≡ inl other-run) × (from-one 0 (one-text 0 no-given) ≡ inl Refusal.no-such-place)
            × (from-one billion (2 ∷ []) ≡ inl malformed)
others-stay = refl , refl , refl

------------------------------------------------------------------------
-- Several places: the same one, and the row 1 1 on the left

more-text : Nat → List Nat
more-text g = 2 ∷ (fork-numbers ++ g ∷ 0 ∷ 2 ∷ (1 ∷ 1 ∷ 1 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ (1 ∷ 1 ∷ 1 ∷ 1 ∷ 2 ∷ 1 ∷ 1 ∷ [])))

from-all : (f : Nat) → List Nat → Several.Unfit ⊎ List (Maybe (List (List Bool)))
from-all f ns = by (opened fork f [] (write ns))
  where
  from : Maybe (Here fork f []) → Maybe (List (List Bool))
  from nothing  = nothing
  from (just s) = just (ask (shown f) (after f) 9 (just s))
  by : Several.Unfit ⊎ List (Maybe (Here fork f [])) → Several.Unfit ⊎ List (Maybe (List (List Bool)))
  by (inl r)  = inl r
  by (inr hs) = inr (map from hs)

several : (from-all billion (more-text billion) ≡ inr (just rest-of-fork ∷ just ((true ∷ []) ∷ []) ∷ []))
        × (from-all billion (more-text 999999999) ≡ inl Several.other-run) × (from-all 999999999 (more-text billion) ≡ inl Several.other-run)
several = refl , refl , refl
