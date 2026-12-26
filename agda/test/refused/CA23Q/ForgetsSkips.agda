{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23Q: the one test without the question whether anything was skipped. Three draws
-- are unused and have no fuel, but the search has ended.
-- expect: UnequalTerms
-- because: Verdict.unknown too-little-fuel != Verdict.it-is exhausted of type
module CA23Q.ForgetsSkips where

open import Kics.Base
open import Kics.Runtime using (exhausted)
open import CA15E.Prune using (Skip)
open import CA20F.Judge using (Verdict; too-little-fuel)
open import CA20F.Use using (all-draws; ask-quick)
open import CA20F.Controls using (four)
open import CA19F.Queries using (wider-offer)
open import CA23Q.Use
open import CA23Q.Controls using (forgets-skips)

landed : Verdict
landed = snd (ask-quick 99 0 all-draws wider-offer [] (four 0 3 0 0))

accepted : says-late {0} {Nat} exhausted [] false too-little-fuel ≡ landed
accepted = refl

wrong : forgets-skips {0} {Nat} exhausted [] false too-little-fuel ≡ landed
wrong = refl
