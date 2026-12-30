{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34N, the part that runs: CA32I's way back from the text of one place, and CA33I's from the text of
-- several, with the fuel compared by the builtin `_==_`. When this was written, CA31I's `same-nat`, which both
-- use, took one unit off both numbers until one of them was zero (Before). Since then it is the builtin too, so
-- theirs are as fast. All types and all other functions are theirs.
module CA34N.Restore where

open import Agda.Builtin.Nat using (_==_)
open import Kics.Base
open import Kics.Runtime using (Decisions)
open import CA14C.Program using (map)
open import CA19B.Plan using (Plan)
open import CA22B.Text using (Symbol)
open import CA31I.Place using (Place ; Slip ; slip ; if-same ; same-given)
import CA32I.Saved as One
import CA33I.Together as Several
open One using (Code ; Here ; meaning ; same-plan)

-- The fuel and the first decisions of a text, and those of the request
same-run : Nat → Decisions → Nat → Decisions → Bool
same-run f δ g ε = (g == f) && same-given ε δ

admit : {A : Set} (f : Nat) (δ : Decisions) (p : Plan A) → Slip → Maybe (Place f δ p)
admit f δ p (slip g ε π bs) = if-same (same-run f δ g ε) π bs

module _ (c : Code) (f : Nat) (δ : Decisions) where

  -- One place, as CA32I.Saved
  compared : Bool → Bool → Slip → One.Refusal ⊎ Here c f δ
  compared false _     z = inl One.other-version
  compared true  false z = inl One.other-plan
  compared true  true  z = One.arrived c f δ (admit f δ (meaning c) z)

  known : Maybe One.Saved → One.Refusal ⊎ Here c f δ
  known nothing                  = inl One.malformed
  known (just (One.saved v d z)) = compared (v == One.this-version) (same-plan c d) z

  restore : List Symbol → One.Refusal ⊎ Here c f δ
  restore text = known (One.decode text)

  -- Several places, as CA33I.Together
  all-known : Maybe Several.Bundle → Several.Unfit ⊎ List (Maybe (Here c f δ))
  all-known nothing                                            = inl Several.malformed
  all-known (just (Several.bundle (Several.header v d g ε) zs)) =
    Several.compared c f δ (v == Several.this-version) (same-plan c d) (same-run f δ g ε) zs

  opened : List Symbol → Several.Unfit ⊎ List (Maybe (Here c f δ))
  opened text = all-known (Several.decode text)
