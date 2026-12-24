{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11A: why absence needs a finished run, and what the client says without one.
module CA11A.Controls where

open import Kics.Base
open import Kics.Runtime using (Outcome; answers; status; Exhausted)
open import Kics.Examples using (twoWayPairᴱ)
open import Meaning.Demand
open import CA10A.Answers
open import CA10A.Consumer
open import CA11A.Consumer
open import CA11A.Empty

-- The expression written by hand is the one that the generator gives for `twoWayPair`.
_ : twice ≡ twoWayPairᴱ
_ = refl

-- If a certificate and an unlisted value were enough for absence, zero would yield no zero.
cut-says-nothing : ({τ : Ty} {e : Exp ∅ τ} {r : Outcome (Val τ)} → Answers {τ} e r → (v : Val τ) → (v ∈ answers r → ⊥) → _yields_ {τ} e v → ⊥) → ⊥
cut-says-nothing claim = claim (empty-cut zeroᵉ) 0 (λ ()) refl

-- With the run finished it is a theorem of the interface.
finished-says : {τ : Ty} {e : Exp ∅ τ} {r : Outcome (Val τ)} → Answers {τ} e r → Exhausted (status r) → (v : Val τ) → (v ∈ answers r → ⊥) → _yields_ {τ} e v → ⊥
finished-says a = absent a

-- For any program and any value, asking the empty cut gives neither verdict.
empty-cut-unknown : {τ : Ty} (e : Exp ∅ τ) (v : Val τ) → ask (nothing-yet {τ} e) v ≡ unknown
empty-cut-unknown e v = refl
