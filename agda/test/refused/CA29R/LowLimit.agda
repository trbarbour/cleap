{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29R: a limit of 0 for a query that announces one constraint. Nothing is tried then,
-- and the search says that the status is never lost.
-- expect: UnequalTerms
-- because: never !=
module CA29R.LowLimit where

open import Kics.Base
open import CA19F.Package using (Route; hints-for; plain)
open import CA20F.Use using (all-draws; priced)
open import CA28B.Controls using (at-the-limit)
open import CA29R.Search
open import CA29R.Use

with-limit : Nat → Route → Loss
with-limit limit (hints-for t P) = double (knows-with 1 t P (priced all-draws P) (keys draws P)) limit
with-limit limit plain           = never

accepted : with-limit 1 at-the-limit ≡ doubled heights draws all-draws 1 at-the-limit
accepted = refl

wrong : with-limit 0 at-the-limit ≡ doubled heights draws all-draws 1 at-the-limit
wrong = refl
