{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24P: the copy with the shorter list is taken for CA19F's interface, as the one
-- with the same keys is. With fuel for the six keys of the sum it knows more.
-- expect: UnequalTerms
-- because: CA15E.Prune.Told.it-is Kics.Outcome.Status.exhausted !=
module CA24P.SameTold where

open import Kics.Base
import CA19F.Package as Landed
open import CA19F.Queries using (wider-offer)
open import CA20F.Controls using (four)
open import CA20F.Use using (the-sum's)
open import CA24P.Package

accepted : ask-quick 99 6 same-keys wider-offer [] (four 4 3 4 2) ≡ Landed.ask-quick 99 6 wider-offer [] (four 4 3 4 2)
accepted = refl

wrong : ask-quick 99 6 (shorter the-sum's) wider-offer [] (four 4 3 4 2) ≡ Landed.ask-quick 99 6 wider-offer [] (four 4 3 4 2)
wrong = refl
