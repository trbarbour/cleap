{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11A, a client of two providers of one source expression. It uses the three
-- things that CA10A's interface offers: a score, the place of an answer, and absence.
-- It is told no query, tree, fuel or scheduler, and it can't ask for one. With the
-- proposed split (agda/ca11a/proposed.patch) it doesn't import one either.
module CA11A.Consumer where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime using (Outcome; answers; status; Status; exhausted; cut; Exhausted)
open import Meaning.Demand using (Ty; nat; _⊗_; Exp; ∅; Val; _yields_)
open import CA9C.Observers using (fold; adding; adding-comm)
open import CA10A.Answers
open import CA10A.Consumer
open import CA10A.Scores using (one-score)

private
  finished? : {A : Set} (r : Outcome A) → Maybe (Exhausted (status r))
  finished? r = go (status r)
    where
    go : (s : Status) → Maybe (Exhausted s)
    go exhausted = just tt
    go cut       = nothing

------------------------------------------------------------------------
-- A score

weight : (τ : Ty) → Val τ → Nat
weight nat     n       = n
weight (σ ⊗ τ) (a , b) = weight σ a + weight τ b

total : {τ : Ty} → Outcome (Val τ) → Nat
total {τ} r = fold adding (weight τ) (answers r)

-- One number for both, and only where both have finished: that they agree is part of
-- the answer, and comes from the two certificates alone.
common-total : {τ : Ty} {e : Exp ∅ τ} (p q : Provided {τ} e) → Maybe (Σ Nat λ n → (total {τ} (result p) ≡ n) × (total {τ} (result q) ≡ n))
common-total {τ} p q with finished? (result p) | finished? (result q)
... | just x | just y = just (total {τ} (result q) , one-score (evidence p) (evidence q) x y adding adding-comm (weight τ) , refl)
... | _      | _      = nothing

------------------------------------------------------------------------
-- Absence

same-value : (τ : Ty) → Discrete (Val τ)
same-value nat     m       n       = m ≟ n
same-value (σ ⊗ τ) (a , b) (c , d) with same-value σ a c | same-value τ b d
... | yes p | yes q = yes (paired p q)
  where
  paired : {A B : Set} {a c : A} {b d : B} → a ≡ c → b ≡ d → (a , b) ≡ (c , d)
  paired refl refl = refl
... | no n  | _     = no λ e → n (cong fst e)
... | yes _ | no n  = no λ e → n (cong snd e)

listed? : (τ : Ty) (v : Val τ) (vs : List (Val τ)) → Dec (v ∈ vs)
listed? τ v []       = no λ ()
listed? τ v (w ∷ ws) with same-value τ w v | listed? τ v ws
... | yes e | _     = yes (inl e)
... | no _  | yes m = yes (inr m)
... | no n  | no k  = no λ { (inl e) → n e ; (inr m) → k m }

-- What one provider says about a value. The types keep each verdict honest, and the
-- third is for a run that was cut without listing it (CA11A.Controls.cut-says-nothing).
data Verdict {τ : Ty} (e : Exp ∅ τ) (v : Val τ) : Set where
  present : _yields_ {τ} e v → Verdict e v
  absent′ : (_yields_ {τ} e v → ⊥) → Verdict e v
  unknown : Verdict e v

ask : {τ : Ty} {e : Exp ∅ τ} → Provided {τ} e → (v : Val τ) → Verdict {τ} e v
ask {τ} (provided r a) v with listed? τ v (answers r) | finished? r
... | yes m | _       = present (founded a m)
... | no n  | just x  = absent′ (absent a x v n)
... | no _  | nothing = unknown
