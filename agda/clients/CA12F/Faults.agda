{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12F, part 5. Four faults in the passing of arguments, put in by hand, at three and
-- four arguments. Each program has an answer that the source hasn't, or the other way
-- round. So no translation relates the two, whatever regions it names. That the rule
-- itself refuses them, with a passing twin, is shown in test/refused/CA12F.
module CA12F.Faults where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Examples hiding (one)
open import Meaning.Demand using (∅; nat; _⊗_; Exp; zeroᵉ; sucᵉ; pairᵉ; failᵉ; call; ε; _▹_)
open import Meaning.Answers using (results; results≅)
open import Link.Statement using (Agrees)
open import Link.Read
open import Link.Translate using (Region; Tr; below)
open import Link.Correct using (closed-correct; value-eq)
open import Link.Places using (Translates; TranslatesFor; zero⁺; suc⁺; fail⁺; call⁺; no-args⁺; pair⁺)
open import Translated using (coinᵗ)
open import CA12F.Spine
open import CA12F.Programs

private
  found : Pairᴸ → List (Nat × Nat)
  found t = fst (runAll (observePair t))

  -- That `v` isn't in a list, by comparing it with each entry.
  Without : Nat × Nat → List (Nat × Nat) → Set
  Without v []       = ⊤
  Without v (w ∷ ws) with value-eq (nat ⊗ nat) w v
  ... | yes _ = ⊥
  ... | no _  = Without v ws

  absent : (v : Nat × Nat) (ws : List (Nat × Nat)) → Without v ws → v ∈ ws → ⊥
  absent v (w ∷ ws) o m with value-eq (nat ⊗ nat) w v
  absent v (w ∷ ws) () m       | yes _
  absent v (w ∷ ws) o  (inl e) | no n = n e
  absent v (w ∷ ws) o  (inr m) | no n = absent v ws o m

  -- A source answer that the program hasn't.
  lost : {e : Exp ∅ (nat ⊗ nat)} (t : Pairᴸ) (v : Nat × Nat) → v ∈ results e → Without v (found t) → (A : Region) → Tr ∅ (nat ⊗ nat) e (λ _ → t) A → ⊥
  lost {e} t v m none A tr = absent v (found t) none (from (snd (runAll (observePair t))) (to (closed-correct (λ _ → t) tr v) (to (results≅ e v) m)))

  numberᵗ : ∀ {Γ} (s : Supply) → Tr Γ nat (sucᵉ zeroᵉ) (λ _ → sucᴸ zeroᴸ) (below s)
  numberᵗ s = suc⁺ s (zero⁺ (left s))

  coin-called : ∀ {Γ} (s : Supply) → Tr Γ nat (call coinᴱ ε) (λ _ → coinᴸ (left s)) (below s)
  coin-called s = call⁺ s (no-args⁺ (right s)) (coinᵗ (left s))

------------------------------------------------------------------------
-- 1. Two slots exchanged

swappedᴸ : Supply → Natᴸ → Natᴸ → Natᴸ → Pairᴸ
swappedᴸ s a b c = threeᴸ s b a c

-- `three 0 1 0` is (1 , 2), and the exchange makes it (2 , 1).
swapped-found : found (swappedᴸ [] zeroᴸ (sucᴸ zeroᴸ) zeroᴸ) ≡ (2 , 1) ∷ []
swapped-found = refl

not-swapped : Translates threeᴱ swappedᴸ → ⊥
not-swapped t = lost (swappedᴸ (left []) zeroᴸ (sucᴸ zeroᴸ) zeroᴸ) (1 , 2) (inl refl) tt _
  (call-of {f = swappedᴸ} [] (ε⁺ ▹⁺ zero⁺ (place 0 (right [])) ▹⁺ numberᵗ (place 1 (right [])) ▹⁺ zero⁺ (place 2 (right []))) t)

------------------------------------------------------------------------
-- 2. Two arguments with one supply. In `freshThree` these are the first two slots. In
-- `lateFour` they are the second and the fourth, where no rule for two arguments looks.

private
  coin₀ coin₁ coin₃ : Natᴸ
  coin₀ = coinᴸ (left (place 0 (right [])))
  coin₁ = coinᴸ (left (place 1 (right [])))
  coin₃ = coinᴸ (left (place 3 (right [])))

-- These are the places that the generator uses.
_ : freshThreeᴸ [] ≡ threeᴸ (left []) coin₀ coin₁ failᴺ
_ = refl
_ : lateFourᴸ [] ≡ fourᴸ (left []) (sucᴸ zeroᴸ) coin₁ (pairᴸ failᴺ failᴺ) coin₃
_ = refl

collided-three collided-four : Pairᴸ
collided-three = threeᴸ (left []) coin₀ coin₀ failᴺ
collided-four  = fourᴸ (left []) (sucᴸ zeroᴸ) coin₁ (pairᴸ failᴺ failᴺ) coin₁

collided-three-found : found collided-three ≡ (1 , 0) ∷ (2 , 3) ∷ []
collided-three-found = refl
collided-four-found : found collided-four ≡ (2 , 3) ∷ (2 , 4) ∷ (0 , 3) ∷ (1 , 4) ∷ []
collided-four-found = refl

no-collided-three : (A : Region) → Tr ∅ (nat ⊗ nat) freshThreeᴱ (λ _ → collided-three) A → ⊥
no-collided-three = lost collided-three (1 , 2) (inr (inl refl)) tt

no-collided-four : (A : Region) → Tr ∅ (nat ⊗ nat) lateFourᴱ (λ _ → collided-four) A → ⊥
no-collided-four = lost collided-four (0 , 4) (inr (inr (inr (inl refl)))) tt

------------------------------------------------------------------------
-- 3. An argument with the supply of the callee. `four` chooses at `left s`.

own-choice : ID
own-choice = left (left [])
_ : lateFourᴸ [] ≡ pairᴸ (choiceᴺ own-choice (sucᴸ (sucᴸ zeroᴸ)) coin₁) (sucᴸ (sucᴸ (_+ᴸ_ (left (left (left (right (left []))))) coin₃ (sucᴸ zeroᴸ))))
_ = refl

-- The coin of the last slot is now one choice with that of the callee.
collided-callee : Pairᴸ
collided-callee = fourᴸ (left []) (sucᴸ zeroᴸ) coin₁ (pairᴸ failᴺ failᴺ) (coinᴸ own-choice)
callee-found : found collided-callee ≡ (2 , 3) ∷ (0 , 4) ∷ (1 , 4) ∷ []
callee-found = refl

no-collided-callee : (A : Region) → Tr ∅ (nat ⊗ nat) lateFourᴱ (λ _ → collided-callee) A → ⊥
no-collided-callee = lost collided-callee (2 , 4) (inr (inl refl)) tt

------------------------------------------------------------------------
-- 4. An ignored argument forced before the callee runs, only as far as its first constructor

forcing : Natᴸ → Pairᴸ → Pairᴸ
forcing zeroᴸ           r = r
forcing (sucᴸ _)        r = r
forcing (choiceᴺ i a b) r = choiceᴾ i (forcing a r) (forcing b r)
forcing failᴺ           r = failᴾ

eagerᴸ : Supply → Natᴸ → Natᴸ → Natᴸ → Pairᴸ
eagerᴸ s a b c = forcing c (threeᴸ s a b c)

-- On arguments that have values the two can't be told apart. A failure loses the answer,
-- and a choice doubles it.
eager-values : (s : Supply) (a b n : Natᴸ) → (eagerᴸ s a b zeroᴸ ≡ threeᴸ s a b zeroᴸ) × (eagerᴸ s a b (sucᴸ n) ≡ threeᴸ s a b (sucᴸ n))
eager-values s a b n = refl , refl
eager-found : (found (eagerᴸ [] zeroᴸ zeroᴸ failᴺ) ≡ []) × (found (eagerᴸ [] zeroᴸ zeroᴸ (coinᴸ (right []))) ≡ (1 , 0) ∷ (1 , 0) ∷ [])
eager-found = refl , refl

not-eager : Translates threeᴱ eagerᴸ → ⊥
not-eager t = lost (eagerᴸ (left []) zeroᴸ zeroᴸ failᴺ) (1 , 0) (inl refl) tt _
  (call-of {f = eagerᴸ} [] (ε⁺ ▹⁺ zero⁺ (place 0 (right [])) ▹⁺ zero⁺ (place 1 (right [])) ▹⁺ fail⁺ (place 2 (right [])) λ _ → refl) t)
