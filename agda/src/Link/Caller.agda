{-# OPTIONS --safe --cubical-compatible #-}

-- One caller that needs all of the interface: it binds `x` once, gives it to two
-- components, and its client observes the pair of their results,
--   bind x ⇐ a inn pair (f₁ x) (f₂ x).
-- The two demand `x` one after the other, and each may choose for itself in
-- between. `caller` is the correspondence for every `a`, `f₁` and `f₂` that
-- satisfy the interface.
module Link.Caller where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies using (Below)
open import Kics.Examples using (Natᴸ; Pairᴸ; pairᴸ; observeNat; observePair)
open import Meaning.Demand hiding (join)
open import Meaning.Answers using (firstOr; secondOr)
open import Meaning.Approximation
open import Meaning.Decisions
open import Meaning.Narrow
open import Link.Runs
open import Link.Component
open import Link.Statement using (Agrees; flip≅)

------------------------------------------------------------------------
-- The observation of a pair, field by field

fields : (δ : Decisions) (t u : Natᴸ) (v : Nat × Nat)
       → Derivation δ (observePair (pairᴸ t u)) v
       ≅ Σ (Starts δ t (wholeᴺ (fst v))) λ x → Starts (fst x) u (wholeᴺ (snd v))
fields δ t u v = observed δ t _ v
  ∘≅ Σ≅ (λ x → Σ≅ λ ω → ×≅ id≅ (observed ω u (λ y → ret (x , y)) v))
  ∘≅ iso (λ { (_ , ω , a , _ , θ , b , refl) → (ω , a) , (θ , b) })
         (λ { ((ω , a) , (θ , b)) → fst v , ω , a , snd v , θ , b , refl })
         (λ { (_ , ω , a , _ , θ , b , refl) → refl })
         (λ _ → refl)

------------------------------------------------------------------------
-- The source rule for this caller, with each premise at its exact demand

module _ (e₁ e₂ : Exp (∅ ▸ nat) nat) (a : Exp ∅ nat) where

  -- `x` has the value `q`, and the two uses demand `q₁` and `q₂` of it.
  Rule : Natᵖ → Natᵖ → Set
  Rule p₁ p₂ = Σ Natᵖ λ q → (tt ⊢ a ⇓? (tt , q))
             × Σ Natᵖ λ q₁ → Σ Natᵖ λ q₂ → Joined q₁ q₂ q × (Uses e₁ q₁ p₁ × Uses e₂ q₂ p₂)

  private
    At : Natᵖ → Natᵖ → Exp (∅ ▸ nat) nat → Natᵖ → Set
    At q q₁ e p = (tt , q) ⊢ e ⇓ ((tt , q₁) , p)

    exact-demand : (q q₁ q₂ p₁ p₂ : Natᵖ) → ((joinᴺ q₁ q₂ ≡ q) × (At q q₁ e₁ p₁ × At q q₂ e₂ p₂)) ≅ (Joined q₁ q₂ q × (Uses e₁ q₁ p₁ × Uses e₂ q₂ p₂))
    exact-demand q q₁ q₂ p₁ p₂ = iso
      (λ { (j , d , c) → (snd (demand-below e₁ d) , snd (demand-below e₂ c) , j) ,
             narrow e₁ (tt , q₁) (tt , reflᴺ q₁) d , narrow e₂ (tt , q₂) (tt , reflᴺ q₂) c })
      (λ { ((x , y , j) , d , c) → j , narrow e₁ (tt , q) (tt , x) d , narrow e₂ (tt , q) (tt , y) c })
      (λ { (j , d , c) → cong (j ,_) (pair≡ (narrow-back e₁ _ _ d) (narrow-back e₂ _ _ c)) })
      (λ { (j , d , c) → pair≡ (joined-prop q₁ q₂ q _ _) (pair≡ (narrow-back e₁ _ _ d) (narrow-back e₂ _ _ c)) })

    -- What is observed was demanded.
    demanded : (e : Exp (∅ ▸ nat) nat) (q q₁ p : Natᵖ) → Some nat p → ((tt , q) ⊢ e ⇓? ((tt , q₁) , p)) ≅ At q q₁ e p
    demanded e q q₁ p s = iso
      (λ { (inl u) → ⊥-elim (subst (Some nat) (sym (cong snd u)) s) ; (inr d) → d }) inr
      (λ { (inl u) → ⊥-elim (subst (Some nat) (sym (cong snd u)) s) ; (inr d) → refl }) (λ _ → refl)

    Premises : Yield ∅ (nat ⊗ nat) → Set
    Premises y = Σ Natᵖ λ q → (tt ⊢ a ⇓? (tt , q)) × Σ (Natᵖ × Natᵖ) λ { (q₁ , p₁) → ((tt , q) ⊢ e₁ ⇓? ((tt , q₁) , p₁))
               × Σ (Natᵖ × Natᵖ) λ { (q₂ , p₂) → ((tt , q) ⊢ e₂ ⇓? ((tt , q₂) , p₂)) × ((joinᴺ q₁ q₂ ≡ q) × ((tt , pairᵖ p₁ p₂) ≡ y)) } }

    premises : (y : Yield ∅ (nat ⊗ nat)) → (tt ⊢ bindᵉ a (pairᵉ e₁ e₂) ⇓ y) ≅ Premises y
    premises y = iso
      (λ { ((_ , q) , d , _ , (((_ , q₁) , p₁) , k , ((_ , q₂) , p₂) , l , refl) , j , u) → q , d , (q₁ , p₁) , k , (q₂ , p₂) , l , j , u })
      (λ { (q , d , (q₁ , p₁) , k , (q₂ , p₂) , l , j , u) → (tt , q) , d , _ , (((tt , q₁) , p₁) , k , ((tt , q₂) , p₂) , l , refl) , j , u })
      (λ { ((_ , q) , d , _ , (((_ , q₁) , p₁) , k , ((_ , q₂) , p₂) , l , refl) , j , u) → refl })
      (λ _ → refl)

    fixed : (p₁ p₂ : Natᵖ) → Premises (tt , pairᵖ p₁ p₂) ≅ Σ Natᵖ λ q → (tt ⊢ a ⇓? (tt , q)) × Σ Natᵖ λ q₁ → Σ Natᵖ λ q₂ →
              (joinᴺ q₁ q₂ ≡ q) × (((tt , q) ⊢ e₁ ⇓? ((tt , q₁) , p₁)) × ((tt , q) ⊢ e₂ ⇓? ((tt , q₂) , p₂)))
    fixed p₁ p₂ = iso (out _) (back p₁ p₂) (out-back _ refl) (λ _ → refl)
      where
      Fixed : Natᵖ → Natᵖ → Set
      Fixed p₁ p₂ = Σ Natᵖ λ q → (tt ⊢ a ⇓? (tt , q)) × Σ Natᵖ λ q₁ → Σ Natᵖ λ q₂ →
              (joinᴺ q₁ q₂ ≡ q) × (((tt , q) ⊢ e₁ ⇓? ((tt , q₁) , p₁)) × ((tt , q) ⊢ e₂ ⇓? ((tt , q₂) , p₂)))
      One : Yield ∅ (nat ⊗ nat) → Set
      One y = Fixed (firstOr ⊥ᵖ (snd y)) (secondOr ⊥ᵖ (snd y))
      out : (y : Yield ∅ (nat ⊗ nat)) → Premises y → One y
      out y (q , d , (q₁ , p₁) , k , (q₂ , p₂) , l , j , refl) = q , d , q₁ , q₂ , j , k , l
      back : (p₁ p₂ : Natᵖ) → Fixed p₁ p₂ → Premises (tt , pairᵖ p₁ p₂)
      back p₁ p₂ (q , d , q₁ , q₂ , j , k , l) = q , d , (q₁ , p₁) , k , (q₂ , p₂) , l , j , refl
      out-back : (y : Yield ∅ (nat ⊗ nat)) (e : (tt , pairᵖ (firstOr ⊥ᵖ (snd y)) (secondOr ⊥ᵖ (snd y))) ≡ y) (x : Premises y)
               → subst Premises e (back _ _ (out y x)) ≡ x
      out-back y e (q , d , (q₁ , p₁) , k , (q₂ , p₂) , l , j , refl) =
        cong (λ e → subst Premises e (q , d , (q₁ , p₁) , k , (q₂ , p₂) , l , j , refl)) (yields-same e refl)
        where
        yields-same : {x y : Yield ∅ (nat ⊗ nat)} → Prop (x ≡ y)
        yields-same = unique yield-eq

  rule≅ : (p₁ p₂ : Natᵖ) → Some nat p₁ → Some nat p₂ → Rule p₁ p₂ ≅ (tt ⊢ bindᵉ a (pairᵉ e₁ e₂) ⇓ (tt , pairᵖ p₁ p₂))
  rule≅ p₁ p₂ s₁ s₂ = flip≅ (premises _ ∘≅ fixed p₁ p₂ ∘≅ Σ≅ λ q → ×≅ id≅ (Σ≅ λ q₁ → Σ≅ λ q₂ →
    ×≅ id≅ (×≅ (demanded e₁ q q₁ p₁ s₁) (demanded e₂ q q₂ p₂ s₂)) ∘≅ exact-demand q q₁ q₂ p₁ p₂))

------------------------------------------------------------------------
-- The caller. The three supplies are any that share no identity.

module _ {e₁ e₂ : Exp (∅ ▸ nat) nat} {f₁ f₂ : Supply → Natᴸ → Natᴸ} {a : Exp ∅ nat} {g : Supply → Natᴸ}
  (C₁ : Component e₁ f₁) (C₂ : Component e₂ f₂) (A : Closed a g)
  (s₀ s₁ s₂ : Supply) (apart₀₁ : Separate s₀ s₁) (apart₀₂ : Separate s₀ s₂) (apart₁₂ : Separate s₁ s₂) where

  private
    x : Natᴸ
    x = g s₀

    foreign₁ : Foreign s₁ x
    foreign₁ i o = apart₀₁ i (Closed.holds A s₀ i o)

    foreign₂ : Foreign s₂ x
    foreign₂ i o = apart₀₂ i (Closed.holds A s₀ i o)

    module _ (p₁ p₂ : Natᵖ) where
      -- The first demand: some of `x`, and a derivation of `f₁`.
      First : Set
      First = Σ Natᵖ λ q → Starts? [] x q × Uses e₁ q p₁

      first : Starts [] (f₁ s₁ x) p₁ ≅ First
      first = Component.runs C₁ s₁ x [] p₁ (clear s₁) foreign₁

      -- All that has been decided then, and the decisions in `x` alone.
      all shared : First → Decisions
      all    b = fst (from first b)
      shared b = fst (fst (snd b))

      -- The first component has decided nothing that the second one allocates.
      still-clear : (b : First) → Clear s₂ (all b)
      still-clear b i below with from first b
      ... | ω , r = outside [] ω (f₁ s₁ x) p₁ (go-on [] _ r) i λ o → neither (Component.holds C₁ s₁ x i o)
        where
        neither : (i inside x) ⊎ Below s₁ i → ⊥
        neither (inl o) = foreign₂ i o below
        neither (inr b) = apart₁₂ i b below

      -- In `x`, it has decided what its demand of `x` has.
      agree : (b : First) → Agree x (all b) (shared b)
      agree b = Component.seen C₁ s₁ x [] p₁ (clear s₁) foreign₁ b

      second : (b : First) → Starts (all b) (f₂ s₂ x) p₂ ≅ Σ Natᵖ λ q → Starts? (shared b) x q × Uses e₂ q p₂
      second b = Component.runs C₂ s₂ x (all b) p₂ (still-clear b) foreign₂
        ∘≅ Σ≅ λ q → ×≅ (elsewhere (all b) (shared b) x q (agree b)) id≅

      -- The two demands of `x` are one.
      one-demand : Σ First (λ b → Σ Natᵖ λ q → Starts? (shared b) x q × Uses e₂ q p₂) ≅ Rule e₁ e₂ a p₁ p₂
      one-demand = iso
          (λ { ((q₁ , (θ , r) , d) , (q₂ , (ω , r′) , d′)) → (q₁ , q₂ , d , d′) , ω , θ , r , r′ })
          (λ { ((q₁ , q₂ , d , d′) , ω , θ , r , r′) → (q₁ , (θ , r) , d) , (q₂ , (ω , r′) , d′) })
          (λ _ → refl) (λ _ → refl)
        ∘≅ Σ≅ (λ { (q₁ , q₂ , _) → Σ≅ λ ω → shared-demand [] ω x q₁ q₂ })
        ∘≅ iso
          (λ { ((q₁ , q₂ , d , d′) , ω , q , r , j) → q , (ω , r) , q₁ , q₂ , j , d , d′ })
          (λ { (q , (ω , r) , q₁ , q₂ , j , d , d′) → (q₁ , q₂ , d , d′) , ω , q , r , j })
          (λ _ → refl) (λ _ → refl)
        ∘≅ Σ≅ λ q → ×≅ (closed? A s₀ [] q (clear s₀)) id≅

      both-fields : Σ (Starts [] (f₁ s₁ x) p₁) (λ r → Starts (fst r) (f₂ s₂ x) p₂) ≅ Rule e₁ e₂ a p₁ p₂
      both-fields = flip≅ (along first (λ r → Starts (fst r) (f₂ s₂ x) p₂)) ∘≅ Σ≅ second ∘≅ one-demand

  caller : (v : Nat × Nat) → (bindᵉ a (pairᵉ e₁ e₂) yields v) ≅ Derivation [] (observePair (pairᴸ (f₁ s₁ x) (f₂ s₂ x))) v
  caller v = flip≅ (fields [] (f₁ s₁ x) (f₂ s₂ x) v ∘≅ both-fields (wholeᴺ (fst v)) (wholeᴺ (snd v)) ∘≅ rule≅ e₁ e₂ a _ _ (whole-some (fst v)) (whole-some (snd v)))
    where
    whole-some : (n : Nat) → Some nat (wholeᴺ n)
    whole-some zero    = tt
    whole-some (suc _) = tt
