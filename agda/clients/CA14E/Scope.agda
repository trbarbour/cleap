{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14E, part 1. A match on a pair that stands beneath ordinary binders, in the
-- source. `binding e s` binds `e`, once, for all of `s`. The rule is that of `bindᵉ`,
-- word for word, and at the bottom stands CA12G's rule for the match. So in the arm of
-- a match beneath one binder the second field is `here`, the first `there here`, and the
-- outer variable `there (there here)`. No tree, supply or program is mentioned here.
module CA14E.Scope where

open import Kics.Base
open import Kics.Bag
open import Meaning.Demand
open import Meaning.Answers
open import Meaning.Approximation
open import Meaning.Decisions
open import CA12G.Source

data Scoped : Ctx → Ty → Set where
  matching : ∀ {Γ τ} → Matchᴾ Γ τ → Scoped Γ τ
  binding  : ∀ {Γ σ τ} → Exp Γ σ → Scoped (Γ ▸ σ) τ → Scoped Γ τ

------------------------------------------------------------------------
-- The rule

infix 3 _⊢_⇓ˢ_
_⊢_⇓ˢ_ : {Γ : Ctx} {τ : Ty} → Env Γ → Scoped Γ τ → Yield Γ τ → Set
ρ ⊢ matching m ⇓ˢ y = ρ ⊢ m ⇓ᴾ y
_⊢_⇓ˢ_ {Γ} {τ} ρ (binding {σ = σ} e s) y =
  Σ (Yield Γ σ) λ { (Δ , q) → (ρ ⊢ e ⇓? (Δ , q)) × Σ (Yield (Γ ▸ σ) τ) λ { ((Θ , q′) , p) → ((ρ , q) ⊢ s ⇓ˢ ((Θ , q′) , p)) ×
  ((q′ ≡ q) × ((join Γ Δ Θ , p) ≡ y)) } }

infix 3 _yieldsˢ_
_yieldsˢ_ : {τ : Ty} → Scoped ∅ τ → Val τ → Set
_yieldsˢ_ {τ} s v = tt ⊢ s ⇓ˢ (tt , whole τ v)

-- The bag of derivations, by the same rule.
⟦_⟧ˢ : {Γ : Ctx} {τ : Ty} → Scoped Γ τ → Env Γ → List (Yield Γ τ)
⟦ matching m ⟧ˢ ρ = ⟦ m ⟧ᴾ ρ
⟦_⟧ˢ {Γ} (binding {σ = σ} e s) ρ = each (⟦ e ⟧? ρ) λ { (Δ , q) → each (⟦ s ⟧ˢ (ρ , q)) λ { ((Θ , q′) , p) →
  keep (_≟ᵖ_ {σ} q′ q) (join Γ Δ Θ , p) } }

derivationsˢ : {Γ : Ctx} {τ : Ty} (s : Scoped Γ τ) (ρ : Env Γ) (y : Yield Γ τ) → y ∈ ⟦ s ⟧ˢ ρ ≅ (ρ ⊢ s ⇓ˢ y)
derivationsˢ (matching m) ρ y = derivationsᴾ m ρ y
derivationsˢ (binding {σ = σ} e s) ρ y = ∈-each (⟦ e ⟧? ρ) _ ∘≅ Σ≅ λ { (Δ , q) → ×≅ (derivations? e ρ _)
  (∈-each (⟦ s ⟧ˢ (ρ , q)) _ ∘≅ Σ≅ λ { ((Θ , q′) , p) → ×≅ (derivationsˢ s (ρ , q) _)
  (∈-keep (_≟ᵖ_ {σ} q′ q) (unique (_≟ᵖ_ {σ}))) }) }

------------------------------------------------------------------------
-- It demands no more than there is, and something is demanded of it

some-scoped : {Γ : Ctx} {τ : Ty} (s : Scoped Γ τ) {ρ : Env Γ} {y : Yield Γ τ} → ρ ⊢ s ⇓ˢ y → Some τ (snd y)
some-scoped (matching m)  d = match-some m d
some-scoped (binding e s) (_ , _ , _ , k , _ , refl) = some-scoped s k

below-scoped : {Γ : Ctx} {τ : Ty} (s : Scoped Γ τ) {ρ : Env Γ} {y : Yield Γ τ} → ρ ⊢ s ⇓ˢ y → AtMostᴱ Γ (fst y) ρ
below-scoped (matching m) d = match-below m d
below-scoped {Γ} (binding e s) {ρ} (_ , d , _ , k , _ , refl) = joinᴱ-least Γ _ _ ρ (demand-below? e d) (fst (below-scoped s k))

------------------------------------------------------------------------
-- A derivation is its choices, as for the other constructs

Sameˢ : {Γ : Ctx} {τ : Ty} (s : Scoped Γ τ) {ρ θ : Env Γ} {y z : Yield Γ τ} → ρ ⊢ s ⇓ˢ y → θ ⊢ s ⇓ˢ z → Set
Sameˢ (matching m)  d c = Sameᴾ m d c
Sameˢ (binding e s) (_ , d , _ , k , _) (_ , c , _ , l , _) = Same? e d c × Sameˢ s k l

demand-onceˢ : {Γ : Ctx} {τ : Ty} (s : Scoped Γ τ) {ρ θ : Env Γ} {y z : Yield Γ τ} (d : ρ ⊢ s ⇓ˢ y) (c : θ ⊢ s ⇓ˢ z)
             → Fitsᴱ Γ ρ θ → Sameˢ s d c → snd y ≡ snd z → fst y ≡ fst z
demand-onceˢ (matching m) d c f s q = match-demand-once m d c f s q
demand-onceˢ {Γ} (binding e b) (_ , d , _ , k , u , refl) (_ , c , _ , l , x , refl) f (s , t) q =
  both-yes (join Γ) (demand-once? e d c f s (trans (sym u) (trans (cong snd inside) x))) (cong fst inside)
  where inside = demand-onceˢ b k l (f , yields-fit? e d c f s) t q

private
  All : {A : Set} → (A → Set) → Set
  All {A} P = Σ A P

  at-one : {A : Set} {P : A → Set} → Discrete A → {a : A} (p q : P a) → _≡_ {A = All P} (a , p) (a , q) → p ≡ q
  at-one {A} {P} _≟_ {a} p q e = trans (sym (cong (λ r → subst P r p) (unique _≟_ (cong fst e) refl))) (over (a , p) (a , q) e)
    where
    over : (u v : All P) (e : u ≡ v) → subst P (cong fst e) (snd u) ≡ snd v
    over u .u refl = refl

  from-one : {A : Set} {P : A → Set} {a : A} {p q : P a} → p ≡ q → _≡_ {A = All P} (a , p) (a , q)
  from-one refl = refl

unique-scoped : {Γ : Ctx} {τ : Ty} (s : Scoped Γ τ) {ρ : Env Γ} {y : Yield Γ τ} (d c : ρ ⊢ s ⇓ˢ y) → Sameˢ s d c → d ≡ c

private
  onceˢ : {Γ : Ctx} {τ : Ty} (s : Scoped Γ τ) {ρ : Env Γ} {y z : Yield Γ τ} (d : ρ ⊢ s ⇓ˢ y) (c : ρ ⊢ s ⇓ˢ z)
        → Sameˢ s d c → snd y ≡ snd z → _≡_ {A = All (ρ ⊢ s ⇓ˢ_)} (y , d) (z , c)
  onceˢ {Γ} s {ρ} d c x q = go (pair≡ (demand-onceˢ s d c (fitsᴱ-refl Γ ρ) x q) q) d c x
    where
    go : ∀ {y z} → y ≡ z → (d : ρ ⊢ s ⇓ˢ y) (c : ρ ⊢ s ⇓ˢ z) → Sameˢ s d c → _≡_ {A = All (ρ ⊢ s ⇓ˢ_)} (y , d) (z , c)
    go refl d c x = from-one (unique-scoped s d c x)

unique-scoped (matching m) d c s = unique-match m d c s
unique-scoped {Γ} {τ} (binding {σ = σ} e b) {ρ} d c s = at-one (yield-eq {Γ} {τ}) d c (once-binding d c s refl)
  where
  -- What is bound has the same derivation, and then the rest has.
  once-binding : ∀ {y z} (d : ρ ⊢ binding e b ⇓ˢ y) (c : ρ ⊢ binding e b ⇓ˢ z) → Sameˢ (binding e b) d c → snd y ≡ snd z
               → _≡_ {A = All (ρ ⊢ binding e b ⇓ˢ_)} (y , d) (z , c)
  once-binding ((_ , v) , d , _ , k , u , refl) ((_ , w) , c , _ , l , x , refl) (s , t) q = go (_ , d) (_ , c) (once? e d c s v≡w) k l u x t q
    where
    v≡w : v ≡ w
    v≡w = trans (sym u) (trans (cong snd (demand-onceˢ b k l (fitsᴱ-refl Γ ρ , yields-fit? e d c (fitsᴱ-refl Γ ρ) s) t q)) x)
    go : (d c : All (ρ ⊢ e ⇓?_)) → d ≡ c → {y z : Yield (Γ ▸ σ) τ} (k : (ρ , snd (fst d)) ⊢ b ⇓ˢ y) (l : (ρ , snd (fst c)) ⊢ b ⇓ˢ z)
       → (u : snd (fst y) ≡ snd (fst d)) (x : snd (fst z) ≡ snd (fst c)) → Sameˢ b k l → snd y ≡ snd z
       → _≡_ {A = All (ρ ⊢ binding e b ⇓ˢ_)} (_ , fst d , snd d , _ , k , u , refl) (_ , fst c , snd c , _ , l , x , refl)
    go d .d refl {y} {z} k l u x t q = inner (y , k) (z , l) (onceˢ b k l t q) u x
      where
      inner : (k l : All ((ρ , snd (fst d)) ⊢ b ⇓ˢ_)) → k ≡ l → (u : snd (fst (fst k)) ≡ snd (fst d)) (x : snd (fst (fst l)) ≡ snd (fst d))
            → _≡_ {A = All (ρ ⊢ binding e b ⇓ˢ_)} (_ , fst d , snd d , _ , snd k , u , refl) (_ , fst d , snd d , _ , snd l , x , refl)
      inner k .k refl u x = cong (λ u → _ , fst d , snd d , _ , snd k , u , refl) (unique (_≟ᵖ_ {σ}) u x)
