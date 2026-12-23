{-# OPTIONS --safe --cubical-compatible #-}

-- The two sides next to each other: the source meaning, computed without the
-- runtime, and the search over the generated programs, run without the meaning.
-- These are examples. The theorem for all programs is the task of CA4.
module Agreement where

open import Kics.Base
open import Kics.Runtime
import Kics.Examples as G
open import Kics.Examples using (Natᴸ; Pairᴸ; observeNat; observePair)
open import Meaning.Answers using (results)
open import Meaning.Contract

numbers : (Supply → Natᴸ) → List Nat
numbers f = fst (runAll (observeNat (f [])))

pairs : (Supply → Pairᴸ) → List (Nat × Nat)
pairs f = fst (runAll (observePair (f [])))

_ : results coin ≡ numbers G.coinᴸ
_ = refl
_ : results sharedCoin ≡ numbers G.sharedCoinᴸ
_ = refl
_ : results freshCoins ≡ numbers G.freshCoinsᴸ
_ = refl
_ : results ignoredCoin ≡ numbers G.ignoredCoinᴸ
_ = refl
_ : results ignoredFailure ≡ numbers G.ignoredFailureᴸ
_ = refl
_ : results sharedPair ≡ pairs G.sharedPairᴸ
_ = refl
_ : results unusedFailure ≡ numbers G.unusedFailureᴸ
_ = refl
_ : results freshPair ≡ pairs G.freshPairᴸ
_ = refl
_ : results twoWayPair ≡ pairs G.twoWayPairᴸ
_ = refl
