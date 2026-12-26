{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21K: a function that takes the report apart once and doesn't look at the skipped
-- subtrees. It saves work too, and says `exhausted` where the status isn't known.
-- expect: UnequalTerms
-- because: not-known
module CA21K.SkippedForgotten where

open import Kics.Base
open import Kics.Runtime using (Tree)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (∅; _▸_; nat)
open import Search.Programs using (numᴸ)
open import CA15E.Prune
open import CA19F.Package using (Route; hints-for; plain; route; tree; quick; report-at)
open import CA19F.Queries using (wider-offer)
open import CA21K.Once

forgetful : {n : Nat} {A : Set} → Report n A → List A × Told
forgetful (report xs w _ _ _) = xs , tells w true

careless : (k m : Nat) → Route → Tree (Nat × Nat) → List (Nat × Nat) × Told
careless k m (hints-for n P) T = forgetful (report-at k m n P)
careless k m plain           T = quick-once k m plain T

private
  γ : Envᴸ (∅ ▸ nat ▸ nat ▸ nat ▸ nat)
  γ = (((tt , numᴸ 4) , numᴸ 3) , numᴸ 4) , numᴸ 2
  r = route wider-offer [] γ
  T = tree wider-offer [] γ

accepted : quick-once 99 6 r T ≡ quick 99 6 r T
accepted = refl

wrong : careless 99 6 r T ≡ quick 99 6 r T
wrong = refl
