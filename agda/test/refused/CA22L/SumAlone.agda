{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22L: the sum's keys have fuel, so the status is said to be `exhausted`. The part
-- that was walked is cut, behind the guard, where the answer reads a draw of its own.
-- expect: UnequalTerms
-- because: Kics.Outcome.Status.exhausted != Kics.Outcome.Status.cut
module CA22L.SumAlone where

open import Kics.Base
open import CA20F.Judge using (Verdict)
open import CA20F.Queries using (carried-offer)
open import CA20F.Controls using (four; carried-at)
open import CA20F.Use using (the-sum's; ask-quick)
open import CA22L.Use
open import CA22L.Controls using (sum-alone)

landed : Verdict
landed = snd (ask-quick 99 3 the-sum's carried-offer [] (four 2 3 2 1))

accepted : snd (ask-quick-once 99 3 the-sum's carried-offer [] (four 2 3 2 1)) ≡ landed
accepted = refl

wrong : sum-alone 3 (carried-at 2 3 2 1) ≡ landed
wrong = refl
