{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA36P: the list of keys from before the decisions, used after them. The status isn't known at once then.
-- expect: UnequalTerms
-- because: not-known != it-is exhausted
module CA36P.OldList where

open import Kics.Base
open import Kics.Runtime using (exhausted)
open import CA15E.Prune using (it-is)
open import CA19F.Program using (keys-of)
open import CA28O.Preset using (resolve-point)
open import CA31A.Stock using (yes)
open import CA34A.Asked using (x-is)
open import CA34Q.Mapped using (derived-names)
open import CA35A.Controls using (not-equal)
open import CA35A.Settling using (the-test)
open import CA35P.Skip using (quick-on)

private
  before = the-test [] 2 9 0
  after  = resolve-point (derived-names [] 2 9 0 ((x-is 2 , yes) ∷ not-equal)) before

neighbour : snd (quick-on 9 1 9 after (keys-of after)) ≡ it-is exhausted
neighbour = refl

refused : snd (quick-on 9 1 9 after (keys-of before)) ≡ it-is exhausted
refused = refl
