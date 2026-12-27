{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27O: the improved mode is claimed to know that a search with keys on different
-- branches ends as soon as it does. The evidence counts keys that no way has together.
-- expect: UnequalTerms
-- because: CA20F.Judge.unknown
module CA27O.BranchesKnown where

open import Kics.Base
open import Kics.Runtime using (exhausted)
open import CA20F.Judge using (it-is)
open import CA20F.Use using (the-sum's)
open import CA27O.Controls using (three; with-both)
open import CA27O.Queries using (forked-offer)
open import CA27O.Right using (reply)
open import CA27O.Use using (by-index)

accepted : snd (reply 99 3 by-index with-both forked-offer [] (three 2 1 1) the-sum's) ≡ it-is exhausted
accepted = refl

wrong : snd (reply 99 2 by-index with-both forked-offer [] (three 2 1 1) the-sum's) ≡ it-is exhausted
wrong = refl
