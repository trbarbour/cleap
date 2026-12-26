{-# OPTIONS --safe --cubical-compatible #-}

-- With one name for the local bits of both alternatives, the client that asks for both
-- finds fewer rows.
-- expect: UnequalTerms
-- because: 0 != 8 of type Nat
module CA19D.Aliased where

open import Kics.Base
open import CA13H.Language using (Var; Problem; _is_; _≐_)
open import CA15D.Answer using (Answer)
open import CA15D.Listed using (readout; readout?)
open import CA18C.Regions using (restrict)
open import CA19D.Spec
open import CA19D.Hide
open import CA19D.Counts using (left-open)
open import CA19D.Apart
open import CA19D.Controls

accepted : size (readout? (map? (both-hidden 1 1) (joint follows₁ opposes₁ open₃))) ≡ 8
accepted = refl

refused : size (readout? (map? (both-hidden 1 1) (beside-by follows₁ opposes₁ aliased open₃))) ≡ 8
refused = refl
