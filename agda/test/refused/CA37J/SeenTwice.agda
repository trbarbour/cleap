{-# OPTIONS --safe --cubical-compatible #-}

-- A second step from the text of 20, after a step from it had led to 40. A history doesn't go on in
-- this way. From the text of 40 it does.
-- expect: UnequalTerms
-- because: Symbol.d4 != Symbol.d2 of type Symbol
module CA37J.SeenTwice where

open import Kics.Base
open import CA11J.Rounds using (Request)
open import CA22B.Text using (Symbol)
open import CA22M.Client using (Shown)
open import CA35I.Bundles using (bundle; bundles)
open import CA36J.Stops using (Kept)
open import CA37J.Controls using (at)

again : {rs : List Request} {os : List (Shown (Nat × Nat))} → Kept bundles (bundle 1 4 1) 0 rs os (at 40) → Kept bundles (bundle 1 4 1) 0 rs os (at 20)
again k = k
