{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25C: the results of the query that pays 9 are packed as a handle for the one that
-- pays 4. The constructor is public, but it asks for a proof, and these results aren't what
-- the other query gives (`Controls.stale-query`).
-- expect: UnequalTerms
-- because: ((4 , zero) ∷
module CA25C.OtherQuery where

open import Kics.Base
open import CA19F.Queries using (wider-offer)
open import CA20F.Controls using (four)
open import CA20F.Use using (the-sum's)
open import CA25C.Controls using (both-indexes; kept-for)
open import CA25C.Session

accepted : Handle 99 6 both-indexes the-sum's wider-offer [] (four 4 0 4 2)
accepted = handle (kept-for 99 6 the-sum's 4) refl

wrong : Handle 99 6 both-indexes the-sum's wider-offer [] (four 4 0 4 2)
wrong = handle (kept-for 99 6 the-sum's 9) refl
