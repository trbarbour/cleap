{-# OPTIONS --safe --cubical-compatible #-}

-- After a first reading with a gap the decisions are the same and their order isn't, so the law with equal lists isn't for it.
-- expect: UnequalTerms
-- because: Meaning.Demand.Natᵖ.⊥ᵖ ≡ Meaning.Demand.wholeᴺ 0
module CA16D.OrderAcrossGap where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import CA13G.Source
open import CA13G.Observe
open import CA13G.Correspond using (listᴸ)
open import CA13G.Boundary
open import CA13G.Cases using (finds; stop; _and_)
open import CA16D.State
open import CA16D.ReadOn
open import CA16D.Source
open import CA16D.Restart
open import CA16D.Cases

open Gap
open import CA13G.Same using (_⊢_≋_)
open import Link.Follow using (Corresponds)

control : Corresponds [] in-turns tt at-once tt
control = read-twice-≈ twoCoins second-only first-only both-of-them joins []

wrong : [] ⊢ (in-turns , tt) ≋ (at-once , tt)
wrong = read-twice twoCoins second-only first-only both-of-them ((0 , refl) , (0 , refl) , tt) joins []
