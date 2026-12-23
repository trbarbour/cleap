{-# OPTIONS --safe --cubical-compatible #-}

-- expect: UnequalTerms
-- because: has type 1 ∈ 0 ∷ 2 ∷ []
-- This file is refused with the generator as it is. scripts/check.sh also checks it
-- with a fault inside the generator: in `liftArgs`, all arguments of a call are
-- given the same supply. There it must be accepted. Replaying that generator finds
-- nothing, since it makes the same body again (`AgreesFor` replays the whole
-- registry first), and the independent meaning refutes the statement.
module SharedSupply where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies
open import Kics.Examples hiding (one)
open import Link.Statement
open import Link.Component
open import Link.Translate using (Region; Tr)
open import Link.Correct using (closed-correct)
open import Meaning.Demand hiding (join)
open import Meaning.Answers using (results; results≅)

-- `coin + coin` has the answer 1 in the source, and the program has lost it.
one≢zero : 0 ≡ 1 → ⊥
one≢zero e = subst (λ { zero → ⊤ ; (suc _) → ⊥ }) e tt

no-one : 1 ∈ (0 ∷ 2 ∷ []) → ⊥
no-one (inl e)       = one≢zero e
no-one (inr (inl e)) = subst (λ { (suc (suc _)) → ⊤ ; _ → ⊥ }) e tt

coins-disagree : AgreesFor links freshCoins → ⊥
coins-disagree f = no-one (from (snd (runAll (observeNat (freshCoinsᴸ [])))) (to (f 1) (to (results≅ freshCoinsᴱ 1) (inr (inl refl)))))

-- So no translation relates the two, whatever regions it names.
no-translation : (A : Region) → Tr ∅ nat freshCoinsᴱ (λ _ → freshCoinsᴸ []) A → ⊥
no-translation A t = coins-disagree (closed-correct freshCoinsᴸ t)

-- The two calls of `other` in one pair choose together.
off-diagonal : (0 , 1) ∈ ((0 , 0) ∷ (1 , 1) ∷ []) → ⊥
off-diagonal (inl e)       = one≢zero (cong snd e)
off-diagonal (inr (inl e)) = one≢zero (sym (cong fst e))

others-disagree : AgreesFor links twoOthers → ⊥
others-disagree f = off-diagonal (from (snd (runAll (observePair (twoOthersᴸ [])))) (to (f (0 , 1)) (to (results≅ twoOthersᴱ (0 , 1)) (inr (inl refl)))))

-- What the proof of a caller would need is false for the places used here.
one-place : Supply → Supply → Set
one-place s s′ = twoOthersᴸ [] ≡ shareᴸ (coinᴸ (left (left []))) λ x → pairᴸ (otherᴸ s x) (otherᴸ s′ x)

same-place : Σ Supply λ s → one-place s s × (Separate s s → ⊥)
same-place = left (left (right [])) , refl , λ f → f _ (own _) (own _)
