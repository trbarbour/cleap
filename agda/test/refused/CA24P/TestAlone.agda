{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24P: a copy that reads the status from the one test alone. Where nothing was
-- skipped CA19F knows the status without fuel for the unused keys, and this copy doesn't.
-- expect: UnequalTerms
-- because: CA15E.Prune.Told.not-known !=
module CA24P.TestAlone where

open import Kics.Base
open import CA19F.Package using (route; ask-quick)
open import CA19F.Queries using (wider-offer)
open import CA20F.Controls using (four)
open import CA24P.Controls using (test-alone)

accepted : test-alone 6 (route wider-offer [] (four 4 3 4 2)) ≡ snd (ask-quick 99 6 wider-offer [] (four 4 3 4 2))
accepted = refl

wrong : test-alone 0 (route wider-offer [] (four 0 3 0 0)) ≡ snd (ask-quick 99 0 wider-offer [] (four 0 3 0 0))
wrong = refl
