{-# OPTIONS --safe --cubical-compatible #-}

-- The two ends joined. The translation proves that the program of an entry has the
-- derivations of the entry's source term. That term is the handwritten one
-- (CA12H.Entries). So the program has the derivations of the HANDWRITTEN term, which
-- knows no generator. What is trusted of the readers of declarations is then nothing:
-- they have proposed two terms, and both have been judged.
module CA12H.Joined where

open import Kics.Base
open import Kics.Examples
open import Link.Correct using (closed-correct)
open import Link.Derive using (derive)
open import Link.Places using (TranslatesFor)
open import Link.Statement using (Agrees)
open import Meaning.Demand using (nat; _⊗_)
open import Translated using (coinᵗ; +ᵗ)
open import CA12H.Entries using (programOf)
import CA12H.Expected as Hand

private
  sharedCoinᵗ : TranslatesFor links sharedCoin
  sharedCoinᵗ = derive ((quote coinᴱ , quote coinᵗ) ∷ (quote +ᴱ , quote +ᵗ) ∷ []) links sharedCoin
  freshCoinsᵗ : TranslatesFor links freshCoins
  freshCoinsᵗ = derive ((quote coinᴱ , quote coinᵗ) ∷ (quote +ᴱ , quote +ᵗ) ∷ []) links freshCoins
  twoWayPairᵗ : TranslatesFor links twoWayPair
  twoWayPairᵗ = derive [] links twoWayPair

shared-correct : Agrees Hand.sharedCoin (programOf links sharedCoin) observeNat
shared-correct = closed-correct (programOf links sharedCoin) (sharedCoinᵗ [])
fresh-correct : Agrees Hand.freshCoins (programOf links freshCoins) observeNat
fresh-correct = closed-correct (programOf links freshCoins) (freshCoinsᵗ [])
equal-correct : Agrees Hand.twoWayPair (programOf links twoWayPair) observePair
equal-correct = closed-correct (programOf links twoWayPair) (twoWayPairᵗ [])
