{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23Q: one reason for every unknown status. Without evidence no key was counted, so
-- more fuel wouldn't help.
-- expect: UnequalTerms
-- because: CA20F.Judge.too-little-fuel != CA20F.Judge.no-evidence of type
module CA23Q.OneReason where

open import Kics.Base
open import CA20F.Judge using (Verdict; why)
open import CA20F.Use using (none; ask-quick)
open import CA20F.Controls using (four)
open import CA19F.Queries using (wider-offer)
open import CA22L.Judge using (has-fuel)
open import CA23Q.Use
open import CA23Q.Controls using (one-reason)

landed : Verdict
landed = snd (ask-quick 99 6 none wider-offer [] (four 4 3 4 2))

accepted : if-covered (has-fuel nothing 6) (why nothing) ≡ landed
accepted = refl

wrong : one-reason (has-fuel nothing 6) ≡ landed
wrong = refl
