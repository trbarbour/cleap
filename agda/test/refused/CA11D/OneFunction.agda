{-# OPTIONS --safe --cubical-compatible #-}

-- The square commutes at each position. It isn't an equation between the two functions,
-- which would need extensionality, and nothing here claims it.
-- expect: UnequalTerms
-- because: of type v ∈ answers (CA10B.Provider.searchᴿ m δ t)
module CA11D.OneFunction where

open import Kics.Base
open import Kics.Runtime
open import CA11D.Square

module _ {A : Set} (n m : Nat) (p : n ≤ m) (δ : Decisions) (t : Tree A) {v : A} where

  at-each : (x : v ∈ answers (search n δ t)) → grow-turn n m p δ t x ≡ turn-grow n m p δ t x
  at-each = tree-square n m p δ t

  as-functions : grow-turn n m p δ t {v} ≡ turn-grow n m p δ t
  as-functions = refl
