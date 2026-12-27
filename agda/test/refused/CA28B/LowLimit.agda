{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28B: a limit that is one less than the longest announcement. The search stops before
-- the budget at which the status is lost, and says that it never is.
-- expect: UnequalTerms
-- because: never
module CA28B.LowLimit where

open import Kics.Base
open import CA19F.Package using (Route; hints-for; plain)
open import CA20F.Use using (all-draws; priced)
open import CA28B.Controls using (at-the-limit)
open import CA28B.Use

with-limit : Nat → Route → Loss
with-limit limit (hints-for t P) = halve (knows-with 1 t P (priced all-draws P) (keys draws P)) limit
with-limit limit plain           = never

accepted : with-limit 1 at-the-limit ≡ first-loss one-by-one draws all-draws 1 at-the-limit
accepted = refl

wrong : with-limit 0 at-the-limit ≡ first-loss one-by-one draws all-draws 1 at-the-limit
wrong = refl
