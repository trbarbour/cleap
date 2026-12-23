{-# OPTIONS --safe --cubical-compatible #-}

-- The meaning of `Meaning.Demand`, computed: the bag of all derivations of an
-- expression, by recursion on the expression. There is no budget, since a
-- program of this language always ends, and no identity of a choice anywhere.
-- `derivations` proves that the positions in the bag are, one to one, the
-- derivations of the judgement.
module Meaning.Answers where

open import Kics.Base
open import Kics.Bag
open import Meaning.Demand

------------------------------------------------------------------------
-- Equality of partial values can be decided

pred : Natᵖ → Natᵖ
pred (sucᵖ p) = p
pred p        = p

Is-⊥ Is-zero Is-suc : Natᵖ → Set
Is-⊥ ⊥ᵖ = ⊤
Is-⊥ _  = ⊥
Is-zero zeroᵖ = ⊤
Is-zero _     = ⊥
Is-suc (sucᵖ _) = ⊤
Is-suc _        = ⊥

_≟ᴺ_ : Discrete Natᵖ
⊥ᵖ     ≟ᴺ ⊥ᵖ     = yes refl
⊥ᵖ     ≟ᴺ zeroᵖ  = no λ e → subst Is-⊥ e tt
⊥ᵖ     ≟ᴺ sucᵖ q = no λ e → subst Is-⊥ e tt
zeroᵖ  ≟ᴺ ⊥ᵖ     = no λ e → subst Is-zero e tt
zeroᵖ  ≟ᴺ zeroᵖ  = yes refl
zeroᵖ  ≟ᴺ sucᵖ q = no λ e → subst Is-zero e tt
sucᵖ p ≟ᴺ ⊥ᵖ     = no λ e → subst Is-suc e tt
sucᵖ p ≟ᴺ zeroᵖ  = no λ e → subst Is-suc e tt
sucᵖ p ≟ᴺ sucᵖ q with p ≟ᴺ q
... | yes e = yes (cong sucᵖ e)
... | no ¬e = no λ e → ¬e (cong pred e)

both-yes : {A B C : Set} (f : A → B → C) {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
both-yes f refl refl = refl

Is-none Is-pair : {A B : Set} → Pairᵖ A B → Set
Is-none none = ⊤
Is-none _    = ⊥
Is-pair none = ⊥
Is-pair _    = ⊤

firstOr : {A B : Set} → A → Pairᵖ A B → A
firstOr d none        = d
firstOr d (pairᵖ a b) = a

secondOr : {A B : Set} → B → Pairᵖ A B → B
secondOr d none        = d
secondOr d (pairᵖ a b) = b

_≟ᵖ_ : {τ : Ty} → Discrete (Part τ)
_≟ᵖ_ {nat}   = _≟ᴺ_
_≟ᵖ_ {σ ⊗ τ} none        none        = yes refl
_≟ᵖ_ {σ ⊗ τ} none        (pairᵖ _ _) = no λ e → subst Is-none e tt
_≟ᵖ_ {σ ⊗ τ} (pairᵖ _ _) none        = no λ e → subst Is-pair e tt
_≟ᵖ_ {σ ⊗ τ} (pairᵖ a b) (pairᵖ c d) with _≟ᵖ_ {σ} a c | _≟ᵖ_ {τ} b d
... | yes p | yes q = yes (both-yes pairᵖ p q)
... | no ¬p | _     = no λ e → ¬p (cong (firstOr a) e)
... | yes _ | no ¬q = no λ e → ¬q (cong (secondOr b) e)

_≟ᴱ_ : {Γ : Ctx} → Discrete (Env Γ)
_≟ᴱ_ {∅}     tt      tt      = yes refl
_≟ᴱ_ {Γ ▸ τ} (ρ , p) (θ , q) with _≟ᴱ_ {Γ} ρ θ | _≟ᵖ_ {τ} p q
... | yes e | yes f = yes (both-yes _,_ e f)
... | no ¬e | _     = no λ g → ¬e (cong fst g)
... | yes _ | no ¬f = no λ g → ¬f (cong snd g)

------------------------------------------------------------------------
-- The bag of derivations. Each line follows the rule of the same name.

⟦_⟧  : ∀ {Γ τ} → Exp Γ τ → Env Γ → List (Yield Γ τ)
⟦_⟧? : ∀ {Γ τ} → Exp Γ τ → Env Γ → List (Yield Γ τ)
⟦_⟧* : ∀ {Γ Δ} → Args Γ Δ → Env Γ → List (Env Γ × Env Δ)

recursion  : (Γ : Ctx) (τ : Ty) → List (Yield Γ τ) → (Natᵖ → Part τ → List (Yield (Γ ▸ nat ▸ τ) τ))
           → Natᵖ → List (RecYield Γ τ)
recursion? : (Γ : Ctx) (τ : Ty) → List (Yield Γ τ) → (Natᵖ → Part τ → List (Yield (Γ ▸ nat ▸ τ) τ))
           → Natᵖ → List (RecYield Γ τ)

⟦_⟧? {Γ} {τ} e ρ = (unused Γ , nothingOf τ) ∷ ⟦ e ⟧ ρ

⟦ var {τ = τ} x ⟧ ρ = each (parts τ (value x ρ)) λ p → one (only x p , p)
⟦_⟧ {Γ} zeroᵉ ρ     = one (unused Γ , zeroᵖ)
⟦ sucᵉ e ⟧ ρ        = each (⟦ e ⟧? ρ) λ { (Δ , p) → one (Δ , sucᵖ p) }
⟦_⟧ {Γ} (pairᵉ a b) ρ =
  each (⟦ a ⟧? ρ) λ { (Δ , p) → each (⟦ b ⟧? ρ) λ { (Θ , q) → one (join Γ Δ Θ , pairᵖ p q) } }
⟦ a ⁇ᵉ b ⟧ ρ        = ⟦ a ⟧ ρ ++ ⟦ b ⟧ ρ
⟦ failᵉ ⟧ ρ         = []
⟦_⟧ {Γ} (bindᵉ {σ = σ} e b) ρ =
  each (⟦ e ⟧? ρ) λ { (Δ , q) → each (⟦ b ⟧ (ρ , q)) λ { ((Θ , q′) , p) →
  keep (_≟ᵖ_ {σ} q′ q) (join Γ Δ Θ , p) } }
⟦ call {Δ = Φ} f as ⟧ ρ =
  each (⟦ as ⟧* ρ) λ { (Δ , qs) → each (⟦ f ⟧ qs) λ { (qs′ , p) → keep (_≟ᴱ_ {Φ} qs′ qs) (Δ , p) } }
⟦_⟧ {Γ} {τ} (rec e z s) ρ =
  each (⟦ e ⟧ ρ) λ { (Δ , m) →
  each (recursion Γ τ (⟦ z ⟧ ρ) (λ n r → ⟦ s ⟧ ((ρ , n) , r)) m) λ { (Θ , m′ , p) →
  keep (m′ ≟ᴺ m) (join Γ Δ Θ , p) } }

⟦_⟧* {Γ} ε        ρ = one (unused Γ , tt)
⟦_⟧* {Γ} (as ▹ a) ρ =
  each (⟦ as ⟧* ρ) λ { (Δ , qs) → each (⟦ a ⟧? ρ) λ { (Θ , q) → one (join Γ Δ Θ , (qs , q)) } }

recursion? Γ τ z s m = (unused Γ , ⊥ᵖ , nothingOf τ) ∷ recursion Γ τ z s m

recursion Γ τ z s ⊥ᵖ       = []
recursion Γ τ z s zeroᵖ    = each z λ { (Δ , p) → one (Δ , zeroᵖ , p) }
recursion Γ τ z s (sucᵖ m) =
  each (recursion? Γ τ z s m) λ { (Δ , m′ , r) → each (s m r) λ { (((Θ , n) , r′) , p) →
  keep (_≟ᵖ_ {τ} r′ r) (join Γ Δ Θ , sucᵖ (joinᴺ m′ n) , p) } }

------------------------------------------------------------------------
-- The bag holds each derivation exactly once

derivations  : ∀ {Γ τ} (e : Exp Γ τ) (ρ : Env Γ) (y : Yield Γ τ) → y ∈ ⟦ e ⟧ ρ ≅ (ρ ⊢ e ⇓ y)
derivations? : ∀ {Γ τ} (e : Exp Γ τ) (ρ : Env Γ) (y : Yield Γ τ) → y ∈ ⟦ e ⟧? ρ ≅ (ρ ⊢ e ⇓? y)
derivations* : ∀ {Γ Δ} (as : Args Γ Δ) (ρ : Env Γ) (y : Env Γ × Env Δ) → y ∈ ⟦ as ⟧* ρ ≅ (ρ ⊢* as ⇓ y)

module _ (Γ : Ctx) (τ : Ty)
  {z : List (Yield Γ τ)} {Z : Yield Γ τ → Set} (z≅ : ∀ y → y ∈ z ≅ Z y)
  {s : Natᵖ → Part τ → List (Yield (Γ ▸ nat ▸ τ) τ)} {S : Natᵖ → Part τ → Yield (Γ ▸ nat ▸ τ) τ → Set}
  (s≅ : ∀ n r y → y ∈ s n r ≅ S n r y) where

  recursions  : (m : Natᵖ) (y : RecYield Γ τ) → y ∈ recursion Γ τ z s m ≅ Recursion Γ τ Z S m y
  recursions? : (m : Natᵖ) (y : RecYield Γ τ) → y ∈ recursion? Γ τ z s m ≅ Recursion? Γ τ Z S m y
  recursions? m y = id≅ ⊎≅ recursions m y
  recursions ⊥ᵖ       y = id≅
  recursions zeroᵖ    y = ∈-each z _ ∘≅ Σ≅ λ { (Δ , p) → ×≅ (z≅ _) ∈-one }
  recursions (sucᵖ m) y = ∈-each (recursion? Γ τ z s m) _ ∘≅ Σ≅ λ { (Δ , m′ , r) → ×≅ (recursions? m _)
    (∈-each (s m r) _ ∘≅ Σ≅ λ { (((Θ , n) , r′) , p) → ×≅ (s≅ m r _)
    (∈-keep (_≟ᵖ_ {τ} r′ r) (unique (_≟ᵖ_ {τ}))) }) }

derivations? e ρ y = id≅ ⊎≅ derivations e ρ y

derivations (var {τ = τ} x) ρ y = ∈-each (parts τ (value x ρ)) _ ∘≅ Σ≅ λ p → ×≅ id≅ ∈-one
derivations zeroᵉ ρ y       = ∈-one
derivations (sucᵉ e) ρ y    = ∈-each (⟦ e ⟧? ρ) _ ∘≅ Σ≅ λ { (Δ , p) → ×≅ (derivations? e ρ _) ∈-one }
derivations (pairᵉ a b) ρ y = ∈-each (⟦ a ⟧? ρ) _ ∘≅ Σ≅ λ { (Δ , p) → ×≅ (derivations? a ρ _)
  (∈-each (⟦ b ⟧? ρ) _ ∘≅ Σ≅ λ { (Θ , q) → ×≅ (derivations? b ρ _) ∈-one }) }
derivations (a ⁇ᵉ b) ρ y    = ∈-++ (⟦ a ⟧ ρ) ∘≅ (derivations a ρ y ⊎≅ derivations b ρ y)
derivations failᵉ ρ y       = id≅
derivations (bindᵉ {σ = σ} e b) ρ y = ∈-each (⟦ e ⟧? ρ) _ ∘≅ Σ≅ λ { (Δ , q) → ×≅ (derivations? e ρ _)
  (∈-each (⟦ b ⟧ (ρ , q)) _ ∘≅ Σ≅ λ { ((Θ , q′) , p) → ×≅ (derivations b (ρ , q) _)
  (∈-keep (_≟ᵖ_ {σ} q′ q) (unique (_≟ᵖ_ {σ}))) }) }
derivations (call {Δ = Φ} f as) ρ y = ∈-each (⟦ as ⟧* ρ) _ ∘≅ Σ≅ λ { (Δ , qs) → ×≅ (derivations* as ρ _)
  (∈-each (⟦ f ⟧ qs) _ ∘≅ Σ≅ λ { (qs′ , p) → ×≅ (derivations f qs _)
  (∈-keep (_≟ᴱ_ {Φ} qs′ qs) (unique (_≟ᴱ_ {Φ}))) }) }
derivations {Γ} {τ} (rec e z s) ρ y = ∈-each (⟦ e ⟧ ρ) _ ∘≅ Σ≅ λ { (Δ , m) → ×≅ (derivations e ρ _)
  (∈-each (recursion Γ τ (⟦ z ⟧ ρ) _ m) _ ∘≅ Σ≅ λ { (Θ , m′ , p) →
  ×≅ (recursions Γ τ (derivations z ρ) (λ n r → derivations s ((ρ , n) , r)) m _)
  (∈-keep (m′ ≟ᴺ m) (unique _≟ᴺ_)) }) }

derivations* ε        ρ y = ∈-one
derivations* (as ▹ a) ρ y = ∈-each (⟦ as ⟧* ρ) _ ∘≅ Σ≅ λ { (Δ , qs) → ×≅ (derivations* as ρ _)
  (∈-each (⟦ a ⟧? ρ) _ ∘≅ Σ≅ λ { (Θ , q) → ×≅ (derivations? a ρ _) ∈-one }) }

------------------------------------------------------------------------
-- The answers of a whole program: the values that are complete

completeᴺ : Natᵖ → List Nat
completeᴺ ⊥ᵖ       = []
completeᴺ zeroᵖ    = one zero
completeᴺ (sucᵖ p) = each (completeᴺ p) λ n → one (suc n)

complete : (τ : Ty) → Part τ → List (Val τ)
complete nat     p           = completeᴺ p
complete (σ ⊗ τ) none        = []
complete (σ ⊗ τ) (pairᵖ p q) = each (complete σ p) λ a → each (complete τ q) λ b → one (a , b)

results : ∀ {τ} → Exp ∅ τ → List (Val τ)
results {τ} e = each (⟦ e ⟧ tt) λ { (_ , p) → complete τ p }

private
  none≅ : {A B : Set} → (A → ⊥) → (B → ⊥) → A ≅ B
  none≅ f g = iso (λ a → ⊥-elim (f a)) (λ b → ⊥-elim (g b)) (λ a → ⊥-elim (f a)) (λ b → ⊥-elim (g b))

  Σ-at : {A : Set} {a : A} {B : A → Set} → Σ A (λ x → (x ≡ a) × B x) ≅ B a
  Σ-at {a = a} {B} = iso (λ { (_ , e , b) → subst B e b }) (λ b → a , refl , b)
    (λ { (_ , refl , b) → refl }) (λ b → refl)

  pair-eta : {A B : Set} {x y : A × B} (e : x ≡ y) → both-yes _,_ (cong fst e) (cong snd e) ≡ e
  pair-eta refl = refl

  one-pair : {A B : Set} {a a′ : A} {b b′ : B} → ((a ≡ a′) × (b ≡ b′)) ≅ ((a , b) ≡ (a′ , b′))
  one-pair = iso (λ { (p , q) → both-yes _,_ p q }) (λ e → cong fst e , cong snd e)
    (λ { (refl , refl) → refl }) pair-eta

  part-pair : {σ τ : Ty} {a a′ : Part σ} {b b′ : Part τ}
            → ((a ≡ a′) × (b ≡ b′)) ≅ (pairᵖ a b ≡ pairᵖ a′ b′)
  part-pair {σ} {τ} {a} {b = b} = iso (λ { (p , q) → both-yes pairᵖ p q })
    (λ e → cong (firstOr a) e , cong (secondOr b) e)
    (λ { (refl , refl) → refl }) (λ e → unique (_≟ᵖ_ {σ ⊗ τ}) _ e)

  back : {A B : Set} → A ≅ B → B ≅ A
  back f = iso (from f) (to f) (to-from f) (from-to f)

  swap× : {A B : Set} → A × B ≅ B × A
  swap× = iso (λ { (a , b) → b , a }) (λ { (b , a) → a , b }) (λ _ → refl) (λ _ → refl)

  before : Nat → Nat
  before zero    = zero
  before (suc n) = n

  suc≅ : {m n : Nat} → (m ≡ n) ≅ (suc m ≡ suc n)
  suc≅ = iso (cong suc) (cong before) (λ _ → unique _≟_ _ _) (λ _ → unique _≟_ _ _)

  sucᵖ≅ : {m n : Natᵖ} → (m ≡ n) ≅ (sucᵖ m ≡ sucᵖ n)
  sucᵖ≅ = iso (cong sucᵖ) (cong pred) (λ _ → unique _≟ᴺ_ _ _) (λ _ → unique _≟ᴺ_ _ _)

private
  zero≢suc : {n : Nat} → zero ≡ suc n → ⊥
  zero≢suc e = subst (λ { zero → ⊤ ; (suc _) → ⊥ }) e tt

  suc≢zero : {n : Nat} → suc n ≡ zero → ⊥
  suc≢zero e = zero≢suc (sym e)

  zeros : {e : zero ≡ zero} → e ≡ refl
  zeros {e} = unique _≟_ e refl

completeᴺ≅ : (p : Natᵖ) (v : Nat) → v ∈ completeᴺ p ≅ (p ≡ wholeᴺ v)
completeᴺ≅ ⊥ᵖ       zero    = none≅ (λ ()) (λ e → subst Is-⊥ e tt)
completeᴺ≅ ⊥ᵖ       (suc v) = none≅ (λ ()) (λ e → subst Is-⊥ e tt)
completeᴺ≅ zeroᵖ    zero    = iso (λ _ → refl) (λ _ → inl refl)
  (λ { (inl e) → cong inl (sym zeros) }) (λ e → unique _≟ᴺ_ refl e)
completeᴺ≅ zeroᵖ    (suc v) = none≅ (λ { (inl e) → zero≢suc e }) (λ e → subst Is-zero e tt)
completeᴺ≅ (sucᵖ p) zero    =
  none≅ (λ m → step (to (∈-each (completeᴺ p) (λ n → one (suc n))) m)) (λ e → subst Is-suc e tt)
  where
  step : Σ Nat (λ n → (n ∈ completeᴺ p) × (zero ∈ one (suc n))) → ⊥
  step (_ , _ , inl e) = suc≢zero e
completeᴺ≅ (sucᵖ p) (suc v) =
  ∈-each (completeᴺ p) (λ n → one (suc n))
  ∘≅ Σ≅ (λ n → swap× ∘≅ ×≅ (∈-one ∘≅ back suc≅) id≅)
  ∘≅ Σ-at ∘≅ completeᴺ≅ p v ∘≅ sucᵖ≅

complete≅ : (τ : Ty) (p : Part τ) (v : Val τ) → v ∈ complete τ p ≅ (p ≡ whole τ v)
complete≅ nat     p           v       = completeᴺ≅ p v
complete≅ (σ ⊗ τ) none        (a , b) = none≅ (λ ()) (λ e → subst Is-none e tt)
complete≅ (σ ⊗ τ) (pairᵖ p q) (a , b) =
  ∈-each (complete σ p) _ ∘≅ Σ≅ (λ x → ×≅ id≅ (∈-each (complete τ q) _
    ∘≅ Σ≅ (λ y → swap× ∘≅ ×≅ (∈-one ∘≅ back one-pair) id≅ ∘≅ regroup) ∘≅ pull) ∘≅ exchange)
  ∘≅ Σ-at ∘≅ rest
  where
  regroup : {A B C : Set} → (A × B) × C ≅ A × (B × C)
  regroup = iso (λ { ((a , b) , c) → a , b , c }) (λ { (a , b , c) → (a , b) , c }) (λ _ → refl) (λ _ → refl)
  pull : {A B : Set} {C : B → Set} → Σ B (λ y → A × C y) ≅ A × Σ B C
  pull = iso (λ { (y , a , c) → a , y , c }) (λ { (a , y , c) → y , a , c }) (λ _ → refl) (λ _ → refl)
  exchange : {A B C : Set} → A × (B × C) ≅ B × (A × C)
  exchange = iso (λ { (a , b , c) → b , a , c }) (λ { (b , a , c) → a , b , c }) (λ _ → refl) (λ _ → refl)
  rest : (a ∈ complete σ p) × Σ (Val τ) (λ y → (y ≡ b) × (y ∈ complete τ q)) ≅ (pairᵖ p q ≡ whole (σ ⊗ τ) (a , b))
  rest = ×≅ (complete≅ σ p a) (Σ-at ∘≅ complete≅ τ q b) ∘≅ part-pair {σ} {τ}

-- The bag of results holds each derivation of each complete value exactly once.
results≅ : ∀ {τ} (e : Exp ∅ τ) (v : Val τ) → v ∈ results e ≅ (e yields v)
results≅ {τ} e v =
  ∈-each (⟦ e ⟧ tt) _
  ∘≅ Σ≅ (λ { (tt , p) → swap× ∘≅ ×≅ (complete≅ τ p v ∘≅ at-tt) (derivations e tt _) })
  ∘≅ Σ-at
  where
  at-tt : {p q : Part τ} → (p ≡ q) ≅ ((tt , p) ≡ (tt , q))
  at-tt = iso (cong (tt ,_)) (cong snd) (λ { refl → refl }) eta
    where
    eta : {A : Set} {x y : ⊤ × A} (e : x ≡ y) → cong (tt ,_) (cong snd e) ≡ e
    eta refl = refl
