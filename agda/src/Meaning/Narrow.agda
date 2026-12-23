{-# OPTIONS --safe --cubical-compatible #-}

-- A derivation depends only on the part of its environment that it demands: any
-- environment that holds that part has the same derivations with that demand. So
-- a component can be described at exactly what it demands, and used where more
-- of the value has been evaluated for someone else.
module Meaning.Narrow where

open import Kics.Base
open import Kics.Bag
open import Meaning.Demand
open import Meaning.Approximation
open import Meaning.Decisions

atMostᴱ-trans : (Γ : Ctx) (Δ Θ ρ : Env Γ) → AtMostᴱ Γ Δ Θ → AtMostᴱ Γ Θ ρ → AtMostᴱ Γ Δ ρ
atMostᴱ-trans ∅       Δ       Θ       ρ       x        y        = tt
atMostᴱ-trans (Γ ▸ τ) (Δ , p) (Θ , q) (ρ , r) (x , x′) (y , y′) = atMostᴱ-trans Γ Δ Θ ρ x y , atMost-trans τ p q r x′ y′

value-below : {Γ : Ctx} {τ : Ty} (x : Var Γ τ) (p : Part τ) (θ : Env Γ) → AtMostᴱ Γ (only x p) θ → AtMost τ p (value x θ)
value-below here      p (θ , q) (_ , b) = b
value-below (there x) p (θ , q) (b , _) = value-below x p θ b

private
  -- What two premises demand together is in `θ`, so what each demands is.
  both-in : (Γ : Ctx) (Δ Θ ρ θ : Env Γ) → AtMostᴱ Γ Δ ρ → AtMostᴱ Γ Θ ρ → AtMostᴱ Γ (join Γ Δ Θ) θ → AtMostᴱ Γ Δ θ × AtMostᴱ Γ Θ θ
  both-in Γ Δ Θ ρ θ x y j = atMostᴱ-trans Γ Δ _ θ (joinᴱ-left Γ Δ Θ ρ x y) j , atMostᴱ-trans Γ Θ _ θ (joinᴱ-right Γ Δ Θ ρ x y) j

  via : (Γ : Ctx) {A : Set} (f : A → Env Γ) {a b : A} (θ : Env Γ) → a ≡ b → AtMostᴱ Γ (f b) θ → AtMostᴱ Γ (f a) θ
  via Γ f θ e = subst (λ a → AtMostᴱ Γ (f a) θ) (sym e)

module _ {Γ : Ctx} {τ : Ty} (ρ θ : Env Γ) {Z Z′ : Yield Γ τ → Set} {S S′ : Natᵖ → Part τ → Yield (Γ ▸ nat ▸ τ) τ → Set}
  (belowZ : ∀ {y} → Z y → AtMostᴱ Γ (fst y) ρ)
  (belowS : ∀ {n r y} → S n r y → AtMostᴱ (Γ ▸ nat ▸ τ) (fst y) ((ρ , n) , r))
  (inZ : ∀ {y} → AtMostᴱ Γ (fst y) θ → Z y → Z′ y)
  (inS : ∀ {n r y} → AtMostᴱ (Γ ▸ nat ▸ τ) (fst y) ((θ , n) , r) → S n r y → S′ n r y) where

  narrowR  : (m : Natᵖ) {y : RecYield Γ τ} → AtMostᴱ Γ (fst y) θ → Recursion Γ τ Z S m y → Recursion Γ τ Z′ S′ m y
  narrowR? : (m : Natᵖ) {y : RecYield Γ τ} → AtMostᴱ Γ (fst y) θ → Recursion? Γ τ Z S m y → Recursion? Γ τ Z′ S′ m y
  narrowR? m b (inl e) = inl e
  narrowR? m b (inr d) = inr (narrowR m b d)
  narrowR ⊥ᵖ       b ()
  narrowR zeroᵖ    b (y , d , e) = y , inZ (via Γ fst θ e b) d , e
  narrowR (sucᵖ m) b (y , d , w , k , u , e) =
    y , narrowR? m (fst in-θ) d , w , inS ((snd in-θ , snd (fst (belowS k))) , snd (belowS k)) k , u , e
    where
    in-ρ : {y : RecYield Γ τ} → Recursion? Γ τ Z S m y → AtMostᴱ Γ (fst y) ρ
    in-ρ (inl refl) = unused-below Γ ρ
    in-ρ (inr d)    = recursion-below ρ belowZ belowS m d
    in-θ = both-in Γ _ _ ρ θ (in-ρ d) (fst (fst (belowS k))) (via Γ fst θ e b)

  module _ {Z₀ : Yield Γ τ → Set} {S₀ : Natᵖ → Part τ → Yield (Γ ▸ nat ▸ τ) τ → Set}
    {ZZ : ∀ {y z} → Z y → Z₀ z → Set} {SS : ∀ {n r n′ r′ y z} → S n r y → S₀ n′ r′ z → Set}
    {ZZ′ : ∀ {y z} → Z′ y → Z₀ z → Set} {SS′ : ∀ {n r n′ r′ y z} → S′ n r y → S₀ n′ r′ z → Set}
    (sameZ : ∀ {y z} (b : AtMostᴱ Γ (fst y) θ) (d : Z y) (c : Z₀ z) → ZZ d c → ZZ′ (inZ b d) c)
    (sameS : ∀ {n r n′ r′ y z} (b : AtMostᴱ (Γ ▸ nat ▸ τ) (fst y) ((θ , n) , r)) (d : S n r y) (c : S₀ n′ r′ z) → SS d c → SS′ (inS b d) c)
    where

    narrowR-same  : (m m′ : Natᵖ) {y z : RecYield Γ τ} (b : AtMostᴱ Γ (fst y) θ) (d : Recursion Γ τ Z S m y) (c : Recursion Γ τ Z₀ S₀ m′ z)
                  → SameR ZZ SS m m′ d c → SameR ZZ′ SS′ m m′ (narrowR m b d) c
    narrowR?-same : (m m′ : Natᵖ) {y z : RecYield Γ τ} (b : AtMostᴱ Γ (fst y) θ) (d : Recursion? Γ τ Z S m y) (c : Recursion? Γ τ Z₀ S₀ m′ z)
                  → SameR? ZZ SS m m′ d c → SameR? ZZ′ SS′ m m′ (narrowR? m b d) c
    narrowR?-same m m′ b (inl _) c       s = tt
    narrowR?-same m m′ b (inr _) (inl _) s = tt
    narrowR?-same m m′ b (inr d) (inr c) s = narrowR-same m m′ b d c s
    narrowR-same ⊥ᵖ       m′        b () c s
    narrowR-same zeroᵖ    ⊥ᵖ        b d () s
    narrowR-same zeroᵖ    zeroᵖ     b (_ , d , _) (_ , c , _) s = sameZ _ d c s
    narrowR-same zeroᵖ    (sucᵖ m′) b d c s = tt
    narrowR-same (sucᵖ m) ⊥ᵖ        b d () s
    narrowR-same (sucᵖ m) zeroᵖ     b d c s = tt
    narrowR-same (sucᵖ m) (sucᵖ m′) b (_ , d , _ , k , _) (_ , c , _ , l , _) (s , t) = narrowR?-same m m′ _ d c s , sameS _ k l t

narrow  : ∀ {Γ τ} (e : Exp Γ τ) {ρ : Env Γ} (θ : Env Γ) {y : Yield Γ τ} → AtMostᴱ Γ (fst y) θ → ρ ⊢ e ⇓ y → θ ⊢ e ⇓ y
narrow? : ∀ {Γ τ} (e : Exp Γ τ) {ρ : Env Γ} (θ : Env Γ) {y : Yield Γ τ} → AtMostᴱ Γ (fst y) θ → ρ ⊢ e ⇓? y → θ ⊢ e ⇓? y
narrow* : ∀ {Γ Φ} (as : Args Γ Φ) {ρ : Env Γ} (θ : Env Γ) {y : Env Γ × Env Φ} → AtMostᴱ Γ (fst y) θ → ρ ⊢* as ⇓ y → θ ⊢* as ⇓ y
narrow {Γ} {τ} (var x) θ b (p , m , e) =
  p , parts-from τ p (value x θ) (fst (parts-to τ p _ m)) (value-below x p θ (via Γ fst θ e b)) , e
narrow zeroᵉ θ b e = e
narrow {Γ} (sucᵉ a) θ b (y , d , e) = y , narrow? a θ (via Γ fst θ e b) d , e
narrow {Γ} (pairᵉ a c) {ρ} θ b (y , d , z , k , e) = y , narrow? a θ (fst i) d , z , narrow? c θ (snd i) k , e
  where i = both-in Γ _ _ ρ θ (demand-below? a d) (demand-below? c k) (via Γ fst θ e b)
narrow (a ⁇ᵉ c) θ b (inl d) = inl (narrow a θ b d)
narrow (a ⁇ᵉ c) θ b (inr d) = inr (narrow c θ b d)
narrow failᵉ θ b ()
narrow {Γ} (bindᵉ a c) {ρ} θ b (y , d , z , k , u , e) = y , narrow? a θ (fst i) d , z , narrow c (θ , snd y) (snd i , snd (demand-below c k)) k , u , e
  where i = both-in Γ _ _ ρ θ (demand-below? a d) (fst (demand-below c k)) (via Γ fst θ e b)
narrow {Γ} (call f as) θ b (y , d , z , k , u , e) = y , narrow* as θ (via Γ fst θ e b) d , z , k , u , e
narrow {Γ} (rec a z s) {ρ} θ b (y , d , w , k , u , e) = y , narrow a θ (fst i) d , w , narrowR ρ θ (demand-below z) (demand-below s) (narrow z θ) (narrow s _) (snd y) (snd i) k , u , e
  where i = both-in Γ _ _ ρ θ (demand-below a d) (recursion-below ρ (demand-below z) (demand-below s) (snd y) k) (via Γ fst θ e b)
narrow? a θ b (inl e) = inl e
narrow? a θ b (inr d) = inr (narrow a θ b d)
narrow* ε θ b e = e
narrow* {Γ} (as ▹ a) {ρ} θ b (y , d , z , k , e) = y , narrow* as θ (fst i) d , z , narrow? a θ (snd i) k , e
  where i = both-in Γ _ _ ρ θ (demand-below* as d) (demand-below? a k) (via Γ fst θ e b)

-- It keeps every decision.
narrow-same  : ∀ {Γ τ} (e : Exp Γ τ) {ρ θ η : Env Γ} {y z : Yield Γ τ} (b : AtMostᴱ Γ (fst y) θ) (d : ρ ⊢ e ⇓ y) (c : η ⊢ e ⇓ z)
             → Same e d c → Same e (narrow e θ b d) c
narrow-same? : ∀ {Γ τ} (e : Exp Γ τ) {ρ θ η : Env Γ} {y z : Yield Γ τ} (b : AtMostᴱ Γ (fst y) θ) (d : ρ ⊢ e ⇓? y) (c : η ⊢ e ⇓? z)
             → Same? e d c → Same? e (narrow? e θ b d) c
narrow-same* : ∀ {Γ Φ} (as : Args Γ Φ) {ρ θ η : Env Γ} {y z : Env Γ × Env Φ} (b : AtMostᴱ Γ (fst y) θ) (d : ρ ⊢* as ⇓ y) (c : η ⊢* as ⇓ z)
             → Same* as d c → Same* as (narrow* as θ b d) c
narrow-same (var x) b d c s = tt
narrow-same zeroᵉ b d c s = tt
narrow-same (sucᵉ a) b (_ , d , _) (_ , c , _) s = narrow-same? a _ d c s
narrow-same (pairᵉ a a′) b (_ , d , _ , k , _) (_ , c , _ , l , _) (s , t) = narrow-same? a _ d c s , narrow-same? a′ _ k l t
narrow-same (a ⁇ᵉ a′) b (inl d) (inl c) s = narrow-same a b d c s
narrow-same (a ⁇ᵉ a′) b (inr d) (inr c) s = narrow-same a′ b d c s
narrow-same (a ⁇ᵉ a′) b (inl d) (inr c) ()
narrow-same (a ⁇ᵉ a′) b (inr d) (inl c) ()
narrow-same failᵉ b () c s
narrow-same (bindᵉ a a′) b (_ , d , _ , k , _) (_ , c , _ , l , _) (s , t) = narrow-same? a _ d c s , narrow-same a′ _ k l t
narrow-same (call f as) b (_ , d , _ , k , _) (_ , c , _ , l , _) (s , t) = narrow-same* as _ d c s , t
narrow-same (rec a z r) {ρ} {θ} b ((_ , m) , d , _ , k , _) ((_ , m′) , c , _ , l , _) (s , t) = narrow-same a _ d c s ,
  narrowR-same ρ θ (demand-below z) (demand-below r) (narrow z θ) (narrow r _) (narrow-same z) (narrow-same r) m m′ _ k l t
narrow-same? a b (inl _) c       s = tt
narrow-same? a b (inr _) (inl _) s = tt
narrow-same? a b (inr d) (inr c) s = narrow-same a b d c s
narrow-same* ε b d c s = tt
narrow-same* (as ▹ a) b (_ , d , _ , k , _) (_ , c , _ , l , _) (s , t) = narrow-same* as _ d c s , narrow-same? a _ k l t

-- So the derivations with one demand are the same in every environment that holds it.
narrow-back : ∀ {Γ τ} (e : Exp Γ τ) {ρ θ : Env Γ} {y : Yield Γ τ} (b : AtMostᴱ Γ (fst y) ρ) (b′ : AtMostᴱ Γ (fst y) θ) (d : ρ ⊢ e ⇓ y)
            → narrow e ρ b (narrow e θ b′ d) ≡ d
narrow-back e b b′ d = unique-derivation e _ d (narrow-same e b (narrow e _ b′ d) d (narrow-same e b′ d d (same-refl e d)))

narrow≅ : ∀ {Γ τ} (e : Exp Γ τ) {ρ θ : Env Γ} {y : Yield Γ τ} → AtMostᴱ Γ (fst y) ρ → AtMostᴱ Γ (fst y) θ → (ρ ⊢ e ⇓ y) ≅ (θ ⊢ e ⇓ y)
narrow≅ e {ρ} {θ} b b′ = iso (narrow e θ b′) (narrow e ρ b) (narrow-back e b b′) (narrow-back e b′ b)
