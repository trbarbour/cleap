{-# OPTIONS --safe --cubical-compatible #-}

-- What a derivation counts. `unique-derivation`: for a given environment and a
-- given requested part, two derivations that nowhere decide the same choice
-- differently are one derivation. So a derivation is its decisions, and nothing
-- administrative is counted. Two ways to one answer, as in `0 ⁇ 0`, differ in a
-- decision and stay two.
module Meaning.Decisions where

open import Kics.Base
open import Kics.Bag
open import Meaning.Demand
open import Meaning.Answers using (pred; firstOr; secondOr; both-yes; _≟ᴱ_)
open import Meaning.Approximation

------------------------------------------------------------------------
-- Parts that may be parts of one value

Fitsᴺ : Natᵖ → Natᵖ → Set
Fitsᴺ ⊥ᵖ       q        = ⊤
Fitsᴺ zeroᵖ    ⊥ᵖ       = ⊤
Fitsᴺ zeroᵖ    zeroᵖ    = ⊤
Fitsᴺ zeroᵖ    (sucᵖ q) = ⊥
Fitsᴺ (sucᵖ p) ⊥ᵖ       = ⊤
Fitsᴺ (sucᵖ p) zeroᵖ    = ⊥
Fitsᴺ (sucᵖ p) (sucᵖ q) = Fitsᴺ p q

Fits : (τ : Ty) → Part τ → Part τ → Set
Fits nat     p           q           = Fitsᴺ p q
Fits (σ ⊗ τ) none        q           = ⊤
Fits (σ ⊗ τ) (pairᵖ a b) none        = ⊤
Fits (σ ⊗ τ) (pairᵖ a b) (pairᵖ c d) = Fits σ a c × Fits τ b d

fits-⊥ : (p : Natᵖ) → Fitsᴺ p ⊥ᵖ
fits-⊥ ⊥ᵖ       = tt
fits-⊥ zeroᵖ    = tt
fits-⊥ (sucᵖ p) = tt

fits-nothing : (τ : Ty) (p : Part τ) → Fits τ p (nothingOf τ)
fits-nothing nat     p           = fits-⊥ p
fits-nothing (σ ⊗ τ) none        = tt
fits-nothing (σ ⊗ τ) (pairᵖ a b) = tt

nothing-fits : (τ : Ty) (q : Part τ) → Fits τ (nothingOf τ) q
nothing-fits nat     q = tt
nothing-fits (σ ⊗ τ) q = tt

fitsᴺ-refl : (p : Natᵖ) → Fitsᴺ p p
fitsᴺ-refl ⊥ᵖ       = tt
fitsᴺ-refl zeroᵖ    = tt
fitsᴺ-refl (sucᵖ p) = fitsᴺ-refl p

fits-refl : (τ : Ty) (p : Part τ) → Fits τ p p
fits-refl nat     p           = fitsᴺ-refl p
fits-refl (σ ⊗ τ) none        = tt
fits-refl (σ ⊗ τ) (pairᵖ a b) = fits-refl σ a , fits-refl τ b

fitsᴺ-below : (p q r s : Natᵖ) → p ⊑ᴺ r → q ⊑ᴺ s → Fitsᴺ r s → Fitsᴺ p q
fitsᴺ-below ⊥ᵖ       q        r        s        x y f = tt
fitsᴺ-below zeroᵖ    ⊥ᵖ       r        s        x y f = tt
fitsᴺ-below zeroᵖ    zeroᵖ    r        s        x y f = tt
fitsᴺ-below zeroᵖ    (sucᵖ q) zeroᵖ    (sucᵖ s) x y f = f
fitsᴺ-below (sucᵖ p) ⊥ᵖ       r        s        x y f = tt
fitsᴺ-below (sucᵖ p) zeroᵖ    (sucᵖ r) zeroᵖ    x y f = f
fitsᴺ-below (sucᵖ p) (sucᵖ q) (sucᵖ r) (sucᵖ s) x y f = fitsᴺ-below p q r s x y f

fits-below : (τ : Ty) (p q r s : Part τ) → AtMost τ p r → AtMost τ q s → Fits τ r s → Fits τ p q
fits-below nat     p           q           r           s           x y f = fitsᴺ-below p q r s x y f
fits-below (σ ⊗ τ) none        q           r           s           x y f = tt
fits-below (σ ⊗ τ) (pairᵖ a b) none        r           s           x y f = tt
fits-below (σ ⊗ τ) (pairᵖ a b) (pairᵖ c d) (pairᵖ a′ b′) (pairᵖ c′ d′) (x , x′) (y , y′) (f , f′) =
  fits-below σ a c a′ c′ x y f , fits-below τ b d b′ d′ x′ y′ f′

------------------------------------------------------------------------
-- The same for environments

AtMostᴱ Fitsᴱ : (Γ : Ctx) → Env Γ → Env Γ → Set
AtMostᴱ ∅       Δ       ρ       = ⊤
AtMostᴱ (Γ ▸ τ) (Δ , p) (ρ , q) = AtMostᴱ Γ Δ ρ × AtMost τ p q
Fitsᴱ ∅       ρ       θ       = ⊤
Fitsᴱ (Γ ▸ τ) (ρ , p) (θ , q) = Fitsᴱ Γ ρ θ × Fits τ p q

unused-below : (Γ : Ctx) (ρ : Env Γ) → AtMostᴱ Γ (unused Γ) ρ
unused-below ∅       ρ       = tt
unused-below (Γ ▸ τ) (ρ , p) = unused-below Γ ρ , nothing-atMost τ p

joinᴱ-least : (Γ : Ctx) (Δ Θ ρ : Env Γ) → AtMostᴱ Γ Δ ρ → AtMostᴱ Γ Θ ρ → AtMostᴱ Γ (join Γ Δ Θ) ρ
joinᴱ-least ∅       Δ       Θ       ρ       x        y        = tt
joinᴱ-least (Γ ▸ τ) (Δ , p) (Θ , q) (ρ , r) (x , x′) (y , y′) = joinᴱ-least Γ Δ Θ ρ x y , join-least τ p q r x′ y′

joinᴱ-left : (Γ : Ctx) (Δ Θ ρ : Env Γ) → AtMostᴱ Γ Δ ρ → AtMostᴱ Γ Θ ρ → AtMostᴱ Γ Δ (join Γ Δ Θ)
joinᴱ-left ∅       Δ       Θ       ρ       x        y        = tt
joinᴱ-left (Γ ▸ τ) (Δ , p) (Θ , q) (ρ , r) (x , x′) (y , y′) = joinᴱ-left Γ Δ Θ ρ x y , join-left τ p q r x′ y′

joinᴱ-right : (Γ : Ctx) (Δ Θ ρ : Env Γ) → AtMostᴱ Γ Δ ρ → AtMostᴱ Γ Θ ρ → AtMostᴱ Γ Θ (join Γ Δ Θ)
joinᴱ-right ∅       Δ       Θ       ρ       x        y        = tt
joinᴱ-right (Γ ▸ τ) (Δ , p) (Θ , q) (ρ , r) (x , x′) (y , y′) = joinᴱ-right Γ Δ Θ ρ x y , join-right τ p q r x′ y′

only-below : {Γ : Ctx} {τ : Ty} (x : Var Γ τ) (p : Part τ) (ρ : Env Γ) → AtMost τ p (value x ρ) → AtMostᴱ Γ (only x p) ρ
only-below (here {Γ})  p (ρ , q) b = unused-below Γ ρ , b
only-below (there {σ = σ} x) p (ρ , q) b = only-below x p ρ b , nothing-atMost σ q

fitsᴱ-refl : (Γ : Ctx) (ρ : Env Γ) → Fitsᴱ Γ ρ ρ
fitsᴱ-refl ∅       ρ       = tt
fitsᴱ-refl (Γ ▸ τ) (ρ , p) = fitsᴱ-refl Γ ρ , fits-refl τ p

fits-value : {Γ : Ctx} {τ : Ty} (x : Var Γ τ) (ρ θ : Env Γ) → Fitsᴱ Γ ρ θ → Fits τ (value x ρ) (value x θ)
fits-value here      (ρ , p) (θ , q) (f , g) = g
fits-value (there x) (ρ , p) (θ , q) (f , g) = fits-value x ρ θ f

------------------------------------------------------------------------
-- A derivation demands something of its expression, and of its environment no
-- more than there is

yields-some  : ∀ {Γ τ} (e : Exp Γ τ) {ρ : Env Γ} {y : Yield Γ τ} → ρ ⊢ e ⇓ y → Some τ (snd y)
recursion-some : ∀ {Γ τ Z S} → ({y : Yield Γ τ} → Z y → Some τ (snd y))
               → (∀ {n r} {y : Yield (Γ ▸ nat ▸ τ) τ} → S n r y → Some τ (snd y))
               → (m : Natᵖ) {y : RecYield Γ τ} → Recursion Γ τ Z S m y → Some τ (snd (snd y))
yields-some {τ = τ} (var x) {ρ} (p , m , refl) = fst (parts-to τ p (value x ρ) m)
yields-some zeroᵉ       refl = tt
yields-some (sucᵉ e)    (_ , _ , refl) = tt
yields-some (pairᵉ a b) (_ , _ , _ , _ , refl) = tt
yields-some (a ⁇ᵉ b)    (inl d) = yields-some a d
yields-some (a ⁇ᵉ b)    (inr d) = yields-some b d
yields-some (bindᵉ e b) (_ , _ , _ , d , _ , refl) = yields-some b d
yields-some (call f as) (_ , _ , _ , d , _ , refl) = yields-some f d
yields-some (rec e z s) ((_ , m) , _ , _ , d , _ , refl) = recursion-some (yields-some z) (yields-some s) m d
recursion-some Z S zeroᵖ    (_ , d , refl) = Z d
recursion-some Z S (sucᵖ m) (_ , _ , _ , d , _ , refl) = S d

demand-below  : ∀ {Γ τ} (e : Exp Γ τ) {ρ : Env Γ} {y : Yield Γ τ} → ρ ⊢ e ⇓ y → AtMostᴱ Γ (fst y) ρ
demand-below? : ∀ {Γ τ} (e : Exp Γ τ) {ρ : Env Γ} {y : Yield Γ τ} → ρ ⊢ e ⇓? y → AtMostᴱ Γ (fst y) ρ
demand-below* : ∀ {Γ Φ} (as : Args Γ Φ) {ρ : Env Γ} {y : Env Γ × Env Φ} → ρ ⊢* as ⇓ y → AtMostᴱ Γ (fst y) ρ
recursion-below : ∀ {Γ τ Z S} (ρ : Env Γ) → ({y : Yield Γ τ} → Z y → AtMostᴱ Γ (fst y) ρ)
                → (∀ {n r} {y : Yield (Γ ▸ nat ▸ τ) τ} → S n r y → AtMostᴱ (Γ ▸ nat ▸ τ) (fst y) ((ρ , n) , r))
                → (m : Natᵖ) {y : RecYield Γ τ} → Recursion Γ τ Z S m y → AtMostᴱ Γ (fst y) ρ
demand-below {τ = τ} (var x) {ρ} (p , m , refl) = only-below x p ρ (snd (parts-to τ p (value x ρ) m))
demand-below {Γ} zeroᵉ {ρ} refl = unused-below Γ ρ
demand-below (sucᵉ e) (_ , d , refl) = demand-below? e d
demand-below {Γ} (pairᵉ a b) {ρ} (_ , d , _ , d′ , refl) = joinᴱ-least Γ _ _ ρ (demand-below? a d) (demand-below? b d′)
demand-below (a ⁇ᵉ b) (inl d) = demand-below a d
demand-below (a ⁇ᵉ b) (inr d) = demand-below b d
demand-below {Γ} (bindᵉ e b) {ρ} (_ , d , _ , d′ , _ , refl) = joinᴱ-least Γ _ _ ρ (demand-below? e d) (fst (demand-below b d′))
demand-below (call f as) (_ , d , _ , _ , _ , refl) = demand-below* as d
demand-below {Γ} (rec e z s) {ρ} ((_ , m) , d , _ , r , _ , refl) =
  joinᴱ-least Γ _ _ ρ (demand-below e d) (recursion-below ρ (demand-below z) (demand-below s) m r)
demand-below? {Γ} e {ρ} (inl refl) = unused-below Γ ρ
demand-below? e (inr d) = demand-below e d
demand-below* {Γ} ε {ρ} refl = unused-below Γ ρ
demand-below* {Γ} (as ▹ a) {ρ} (_ , d , _ , d′ , refl) = joinᴱ-least Γ _ _ ρ (demand-below* as d) (demand-below? a d′)
recursion-below ρ Z S zeroᵖ (_ , d , refl) = Z d
recursion-below {Γ} ρ Z S (sucᵖ m) (_ , inl refl , _ , d , _ , refl) =
  joinᴱ-least Γ _ _ ρ (unused-below Γ ρ) (fst (fst (S d)))
recursion-below {Γ} ρ Z S (sucᵖ m) (_ , inr r , _ , d , _ , refl) =
  joinᴱ-least Γ _ _ ρ (recursion-below ρ Z S m r) (fst (fst (S d)))

------------------------------------------------------------------------
-- `Same e d d′`: no choice that both derivations demand is decided differently.
-- What only one of them demands isn't compared. The two may have different
-- environments. Nothing here says that the yields or the demands agree.

module _ {Γ : Ctx} {τ : Ty} {Z Z′ : Yield Γ τ → Set} {S S′ : Natᵖ → Part τ → Yield (Γ ▸ nat ▸ τ) τ → Set}
  (ZZ : ∀ {y z} → Z y → Z′ z → Set) (SS : ∀ {n r n′ r′ y z} → S n r y → S′ n′ r′ z → Set) where

  -- Two unfoldings of a recursion, compared from the outermost step inwards.
  SameR  : (m m′ : Natᵖ) {y z : RecYield Γ τ} → Recursion Γ τ Z S m y → Recursion Γ τ Z′ S′ m′ z → Set
  SameR? : (m m′ : Natᵖ) {y z : RecYield Γ τ} → Recursion? Γ τ Z S m y → Recursion? Γ τ Z′ S′ m′ z → Set
  SameR? m m′ (inl _) _       = ⊤
  SameR? m m′ (inr _) (inl _) = ⊤
  SameR? m m′ (inr d) (inr c) = SameR m m′ d c
  SameR ⊥ᵖ       m′        d c = ⊤
  SameR zeroᵖ    ⊥ᵖ        d c = ⊤
  SameR zeroᵖ    zeroᵖ     (_ , d , _) (_ , c , _) = ZZ d c
  SameR zeroᵖ    (sucᵖ m′) d c = ⊤
  SameR (sucᵖ m) ⊥ᵖ        d c = ⊤
  SameR (sucᵖ m) zeroᵖ     d c = ⊤
  SameR (sucᵖ m) (sucᵖ m′) (_ , d , _ , k , _) (_ , c , _ , l , _) = SameR? m m′ d c × SS k l

Same  : ∀ {Γ τ} (e : Exp Γ τ) {ρ θ : Env Γ} {y z : Yield Γ τ} → ρ ⊢ e ⇓ y → θ ⊢ e ⇓ z → Set
Same? : ∀ {Γ τ} (e : Exp Γ τ) {ρ θ : Env Γ} {y z : Yield Γ τ} → ρ ⊢ e ⇓? y → θ ⊢ e ⇓? z → Set
Same* : ∀ {Γ Φ} (as : Args Γ Φ) {ρ θ : Env Γ} {y z : Env Γ × Env Φ} → ρ ⊢* as ⇓ y → θ ⊢* as ⇓ z → Set
Same (var x)     d c = ⊤
Same zeroᵉ       d c = ⊤
Same (sucᵉ e)    (_ , d , _) (_ , c , _) = Same? e d c
Same (pairᵉ a b) (_ , d , _ , k , _) (_ , c , _ , l , _) = Same? a d c × Same? b k l
Same (a ⁇ᵉ b)    (inl d) (inl c) = Same a d c
Same (a ⁇ᵉ b)    (inl d) (inr c) = ⊥
Same (a ⁇ᵉ b)    (inr d) (inl c) = ⊥
Same (a ⁇ᵉ b)    (inr d) (inr c) = Same b d c
Same failᵉ       () c
Same (bindᵉ e b) (_ , d , _ , k , _) (_ , c , _ , l , _) = Same? e d c × Same b k l
Same (call f as) (_ , d , _ , k , _) (_ , c , _ , l , _) = Same* as d c × Same f k l
Same (rec e z s) ((_ , m) , d , _ , k , _) ((_ , m′) , c , _ , l , _) = Same e d c × SameR (Same z) (Same s) m m′ k l
Same? e (inl _) _       = ⊤
Same? e (inr _) (inl _) = ⊤
Same? e (inr d) (inr c) = Same e d c
Same* ε        d c = ⊤
Same* (as ▹ a) (_ , d , _ , k , _) (_ , c , _ , l , _) = Same* as d c × Same? a k l

------------------------------------------------------------------------
-- The same decisions give parts of one value

private
  -- A fact about two results, moved along the equations that end each rule.
  move : {A B C : Set} (R : C → C → Set) (f : A → C) (g : B → C) {a a′ : A} {b b′ : B}
       → a ≡ a′ → b ≡ b′ → R (f a) (g b) → R (f a′) (g b′)
  move R f g refl refl r = r

  answer : {Γ : Ctx} {τ : Ty} → RecYield Γ τ → Part τ
  answer y = snd (snd y)

module _ {Γ : Ctx} {τ : Ty} {ρ θ : Env Γ}
  {Z Z′ : Yield Γ τ → Set} {S S′ : Natᵖ → Part τ → Yield (Γ ▸ nat ▸ τ) τ → Set}
  {ZZ : ∀ {y z} → Z y → Z′ z → Set} {SS : ∀ {n r n′ r′ y z} → S n r y → S′ n′ r′ z → Set}
  (envs : Fitsᴱ Γ ρ θ)
  (inZ : ∀ {y z} (d : Z y) (c : Z′ z) → ZZ d c → Fits τ (snd y) (snd z))
  (inS : ∀ {n r n′ r′ y z} (d : S n r y) (c : S′ n′ r′ z) → Fitsᴺ n n′ → Fits τ r r′ → SS d c → Fits τ (snd y) (snd z)) where

  recursion-fits  : (m m′ : Natᵖ) {y z : RecYield Γ τ} (d : Recursion Γ τ Z S m y) (c : Recursion Γ τ Z′ S′ m′ z)
                  → Fitsᴺ m m′ → SameR ZZ SS m m′ d c → Fits τ (snd (snd y)) (snd (snd z))
  recursion-fits? : (m m′ : Natᵖ) {y z : RecYield Γ τ} (d : Recursion? Γ τ Z S m y) (c : Recursion? Γ τ Z′ S′ m′ z)
                  → Fitsᴺ m m′ → SameR? ZZ SS m m′ d c → Fits τ (snd (snd y)) (snd (snd z))
  recursion-fits? m m′ {z = z} (inl e) c f s = subst (λ y → Fits τ (answer y) (answer z)) e (nothing-fits τ (answer z))
  recursion-fits? m m′ {y = y} (inr d) (inl e) f s = subst (λ z → Fits τ (answer y) (answer z)) e (fits-nothing τ (answer y))
  recursion-fits? m m′ (inr d) (inr c) f s = recursion-fits m m′ d c f s
  recursion-fits ⊥ᵖ       m′        () c f s
  recursion-fits zeroᵖ    ⊥ᵖ        d () f s
  recursion-fits (sucᵖ m) ⊥ᵖ        d () f s
  recursion-fits zeroᵖ    zeroᵖ     (_ , d , e) (_ , c , e′) f s = move (Fits τ) answer answer e e′ (inZ d c s)
  recursion-fits zeroᵖ    (sucᵖ m′) d c () s
  recursion-fits (sucᵖ m) zeroᵖ     d c () s
  recursion-fits (sucᵖ m) (sucᵖ m′) (_ , d , _ , k , _ , e) (_ , c , _ , l , _ , e′) f (s , t) =
    move (Fits τ) answer answer e e′ (inS k l f (recursion-fits? m m′ d c f s) t)

yields-fit  : ∀ {Γ τ} (e : Exp Γ τ) {ρ θ : Env Γ} {y z : Yield Γ τ} (d : ρ ⊢ e ⇓ y) (c : θ ⊢ e ⇓ z)
            → Fitsᴱ Γ ρ θ → Same e d c → Fits τ (snd y) (snd z)
yields-fit? : ∀ {Γ τ} (e : Exp Γ τ) {ρ θ : Env Γ} {y z : Yield Γ τ} (d : ρ ⊢ e ⇓? y) (c : θ ⊢ e ⇓? z)
            → Fitsᴱ Γ ρ θ → Same? e d c → Fits τ (snd y) (snd z)
yields-fit* : ∀ {Γ Φ} (as : Args Γ Φ) {ρ θ : Env Γ} {y z : Env Γ × Env Φ} (d : ρ ⊢* as ⇓ y) (c : θ ⊢* as ⇓ z)
            → Fitsᴱ Γ ρ θ → Same* as d c → Fitsᴱ Φ (snd y) (snd z)
yields-fit {τ = τ} (var x) {ρ} {θ} (p , m , e) (q , n , e′) f s = move (Fits τ) snd snd e e′
  (fits-below τ p q (value x ρ) (value x θ) (snd (parts-to τ p _ m)) (snd (parts-to τ q _ n)) (fits-value x ρ θ f))
yields-fit zeroᵉ e e′ f s = move Fitsᴺ snd snd e e′ tt
yields-fit (sucᵉ a) (_ , d , e) (_ , c , e′) f s = move Fitsᴺ snd snd e e′ (yields-fit? a d c f s)
yields-fit {τ = τ} (pairᵉ a b) (_ , d , _ , k , e) (_ , c , _ , l , e′) f (s , t) =
  move (Fits τ) snd snd e e′ (yields-fit? a d c f s , yields-fit? b k l f t)
yields-fit failᵉ () c f s
yields-fit (a ⁇ᵉ b) (inl d) (inr c) f ()
yields-fit (a ⁇ᵉ b) (inr d) (inl c) f ()
yields-fit (a ⁇ᵉ b) (inl d) (inl c) f s = yields-fit a d c f s
yields-fit (a ⁇ᵉ b) (inr d) (inr c) f s = yields-fit b d c f s
yields-fit {τ = τ} (bindᵉ a b) (_ , d , _ , k , _ , e) (_ , c , _ , l , _ , e′) f (s , t) =
  move (Fits τ) snd snd e e′ (yields-fit b k l (f , yields-fit? a d c f s) t)
yields-fit {τ = τ} (call g as) (_ , d , _ , k , _ , e) (_ , c , _ , l , _ , e′) f (s , t) =
  move (Fits τ) snd snd e e′ (yields-fit g k l (yields-fit* as d c f s) t)
yields-fit {τ = τ} (rec a z b) ((_ , m) , d , _ , k , _ , e) ((_ , m′) , c , _ , l , _ , e′) f (s , t) =
  move (Fits τ) snd snd e e′
    (recursion-fits f (λ d c → yields-fit z d c f) (λ d c n r → yields-fit b d c ((f , n) , r))
      m m′ k l (yields-fit a d c f s) t)
yields-fit? {τ = τ} a {z = z} (inl e) c f s = subst (λ y → Fits τ (snd y) (snd z)) e (nothing-fits τ (snd z))
yields-fit? {τ = τ} a {y = y} (inr d) (inl e) f s = subst (λ z → Fits τ (snd y) (snd z)) e (fits-nothing τ (snd y))
yields-fit? a (inr d) (inr c) f s = yields-fit a d c f s
yields-fit* ε d c f s = tt
yields-fit* {Φ = Φ} (as ▹ a) (_ , d , _ , k , e) (_ , c , _ , l , e′) f (s , t) =
  move (Fitsᴱ Φ) snd snd e e′ (yields-fit* as d c f s , yields-fit? a k l f t)

------------------------------------------------------------------------
-- The same decisions and the same requested part give the same demands. The
-- environments need only fit: a body that asks for one part of its result asks
-- for one part of what it is given, however much of that has been evaluated.

private
  absurd-some : {A : Set} (τ : Ty) {p : Part τ} → nothingOf τ ≡ p → Some τ p → A
  absurd-some τ e s = ⊥-elim (nothing-not-some τ (subst (Some τ) (sym e) s))

module _ {Γ : Ctx} {τ : Ty}
  {Z Z′ : Yield Γ τ → Set} {S S′ : Natᵖ → Part τ → Yield (Γ ▸ nat ▸ τ) τ → Set}
  {ZZ : ∀ {y z} → Z y → Z′ z → Set} {SS : ∀ {n r n′ r′ y z} → S n r y → S′ n′ r′ z → Set}
  (someZ : ∀ {y} → Z y → Some τ (snd y)) (someZ′ : ∀ {y} → Z′ y → Some τ (snd y))
  (someS : ∀ {n r y} → S n r y → Some τ (snd y)) (someS′ : ∀ {n r y} → S′ n r y → Some τ (snd y))
  {ρ θ : Env Γ} (envs : Fitsᴱ Γ ρ θ)
  (fitZ : ∀ {y z} (d : Z y) (c : Z′ z) → ZZ d c → Fits τ (snd y) (snd z))
  (fitS : ∀ {n r n′ r′ y z} (d : S n r y) (c : S′ n′ r′ z) → Fitsᴺ n n′ → Fits τ r r′ → SS d c → Fits τ (snd y) (snd z))
  (inZ : ∀ {y z} (d : Z y) (c : Z′ z) → ZZ d c → snd y ≡ snd z → fst y ≡ fst z)
  (inS : ∀ {n r n′ r′ y z} (d : S n r y) (c : S′ n′ r′ z) → Fitsᴺ n n′ → Fits τ r r′ → SS d c → snd y ≡ snd z → fst y ≡ fst z)
  where

  recursion-demand  : (m m′ : Natᵖ) {y z : RecYield Γ τ} (d : Recursion Γ τ Z S m y) (c : Recursion Γ τ Z′ S′ m′ z)
                    → Fitsᴺ m m′ → SameR ZZ SS m m′ d c → snd (snd y) ≡ snd (snd z) → y ≡ z
  recursion-demand? : (m m′ : Natᵖ) {y z : RecYield Γ τ} (d : Recursion? Γ τ Z S m y) (c : Recursion? Γ τ Z′ S′ m′ z)
                    → Fitsᴺ m m′ → SameR? ZZ SS m m′ d c → snd (snd y) ≡ snd (snd z) → y ≡ z
  recursion-demand? m m′ (inl refl) (inl refl) f s e = refl
  recursion-demand? m m′ (inl refl) (inr c) f s e = absurd-some τ e (recursion-some someZ′ someS′ m′ c)
  recursion-demand? m m′ (inr d) (inl refl) f s e = absurd-some τ (sym e) (recursion-some someZ someS m d)
  recursion-demand? m m′ (inr d) (inr c) f s e = recursion-demand m m′ d c f s e
  recursion-demand ⊥ᵖ       m′        () c f s e
  recursion-demand zeroᵖ    ⊥ᵖ        d () f s e
  recursion-demand (sucᵖ m) ⊥ᵖ        d () f s e
  recursion-demand zeroᵖ    zeroᵖ     (_ , d , refl) (_ , c , refl) f s e =
    both-yes (λ Δ p → Δ , zeroᵖ , p) (inZ d c s e) e
  recursion-demand zeroᵖ    (sucᵖ m′) d c () s e
  recursion-demand (sucᵖ m) zeroᵖ     d c () s e
  recursion-demand (sucᵖ m) (sucᵖ m′) (_ , d , _ , k , u , refl) (_ , c , _ , l , v , refl) f (s , t) e =
    both-yes (λ { ((Δ , m₁ , _) , ((Θ , n) , _)) p → join Γ Δ Θ , sucᵖ (joinᴺ m₁ n) , p })
      (pair≡ (recursion-demand? m m′ d c f s (trans (sym u) (trans (cong snd body) v))) body) e
    where body = inS k l f (recursion-fits? {ρ = ρ} {θ} envs fitZ fitS m m′ d c f s) t e

demand-once  : ∀ {Γ τ} (e : Exp Γ τ) {ρ θ : Env Γ} {y z : Yield Γ τ} (d : ρ ⊢ e ⇓ y) (c : θ ⊢ e ⇓ z)
             → Fitsᴱ Γ ρ θ → Same e d c → snd y ≡ snd z → fst y ≡ fst z
demand-once? : ∀ {Γ τ} (e : Exp Γ τ) {ρ θ : Env Γ} {y z : Yield Γ τ} (d : ρ ⊢ e ⇓? y) (c : θ ⊢ e ⇓? z)
             → Fitsᴱ Γ ρ θ → Same? e d c → snd y ≡ snd z → fst y ≡ fst z
demand-once* : ∀ {Γ Φ} (as : Args Γ Φ) {ρ θ : Env Γ} {y z : Env Γ × Env Φ} (d : ρ ⊢* as ⇓ y) (c : θ ⊢* as ⇓ z)
             → Fitsᴱ Γ ρ θ → Same* as d c → snd y ≡ snd z → fst y ≡ fst z
demand-once (var x) (_ , _ , refl) (_ , _ , refl) f s e = cong (only x) e
demand-once zeroᵉ refl refl f s e = refl
demand-once (sucᵉ e) (_ , d , refl) (_ , c , refl) f s q = demand-once? e d c f s (cong pred q)
demand-once {Γ} (pairᵉ {σ = σ} {τ} a b) (_ , d , _ , k , refl) (_ , c , _ , l , refl) f (s , t) q =
  both-yes (join Γ) (demand-once? a d c f s (cong (firstOr (nothingOf σ)) q))
                    (demand-once? b k l f t (cong (secondOr (nothingOf τ)) q))
demand-once failᵉ () c f s q
demand-once (a ⁇ᵉ b) (inl d) (inr c) f () q
demand-once (a ⁇ᵉ b) (inr d) (inl c) f () q
demand-once (a ⁇ᵉ b) (inl d) (inl c) f s q = demand-once a d c f s q
demand-once (a ⁇ᵉ b) (inr d) (inr c) f s q = demand-once b d c f s q
demand-once {Γ} (bindᵉ e b) (_ , d , _ , k , u , refl) (_ , c , _ , l , v , refl) f (s , t) q =
  both-yes (join Γ) (demand-once? e d c f s (trans (sym u) (trans (cong snd body) v))) (cong fst body)
  where body = demand-once b k l (f , yields-fit? e d c f s) t q
demand-once (call g as) (_ , d , _ , k , u , refl) (_ , c , _ , l , v , refl) f (s , t) q =
  demand-once* as d c f s (trans (sym u) (trans (demand-once g k l (yields-fit* as d c f s) t q) v))
demand-once {Γ} (rec e z b) {ρ} {θ} ((_ , m) , d , _ , k , u , refl) ((_ , m′) , c , _ , l , v , refl) f (s , t) q =
  both-yes (join Γ) (demand-once e d c f s (trans (sym u) (trans (cong (λ y → fst (snd y)) whole-step) v))) (cong fst whole-step)
  where
  whole-step = recursion-demand (yields-some z) (yields-some z) (yields-some b) (yields-some b) {ρ} {θ} f
    (λ d c → yields-fit z d c f) (λ d c n r → yields-fit b d c ((f , n) , r))
    (λ d c → demand-once z d c f) (λ d c n r → demand-once b d c ((f , n) , r))
    m m′ k l (yields-fit e d c f s) t q
demand-once? e (inl refl) (inl refl) f s q = refl
demand-once? {τ = τ} e (inl refl) (inr c) f s q = absurd-some τ q (yields-some e c)
demand-once? {τ = τ} e (inr d) (inl refl) f s q = absurd-some τ (sym q) (yields-some e d)
demand-once? e (inr d) (inr c) f s q = demand-once e d c f s q
demand-once* ε refl refl f s q = refl
demand-once* {Γ} (as ▹ a) (_ , d , _ , k , refl) (_ , c , _ , l , refl) f (s , t) q =
  both-yes (join Γ) (demand-once* as d c f s (cong fst q)) (demand-once? a k l f t (cong snd q))

------------------------------------------------------------------------
-- In one environment, a derivation with a given requested part is its decisions

private
  -- All ways to derive something, each with what it derives.
  All : {A : Set} → (A → Set) → Set
  All {A} P = Σ A P

  -- One premise of a rule: the first derivation, then one that may use its yield.
  -- `P′` is a proposition, the equation between offered and demanded values.
  rule≡ : {A B C : Set} {P : A → Set} {Q : A → B → Set} {E : A → B → Set} (out : A → B → C)
        → (∀ a b → Prop (E a b))
        → (u v : All P) → u ≡ v
        → (k : All (Q (fst u))) (l : All (Q (fst v)))
        → ((e : fst u ≡ fst v) → subst (λ a → All (Q a)) e k ≡ l)
        → (i : E (fst u) (fst k)) (j : E (fst v) (fst l))
        → _≡_ {A = All λ y → Σ A λ a → P a × Σ B λ b → Q a b × (E a b × (out a b ≡ y))}
            (_ , fst u , snd u , fst k , snd k , i , refl) (_ , fst v , snd v , fst l , snd l , j , refl)
  rule≡ {A} {B} {C} {P} {Q} {E} out prop u .u refl k l same i j = go k l (same refl) i j
    where
    go : (k l : All (Q (fst u))) → k ≡ l → (i : E (fst u) (fst k)) (j : E (fst u) (fst l))
       → _≡_ {A = All λ y → Σ A λ a → P a × Σ B λ b → Q a b × (E a b × (out a b ≡ y))}
            (_ , fst u , snd u , fst k , snd k , i , refl) (_ , fst u , snd u , fst l , snd l , j , refl)
    go k .k refl i j = cong (λ i → _ , fst u , snd u , fst k , snd k , i , refl) (prop _ _ i j)

  -- The same for a rule whose premises are independent.
  rule₂≡ : {A B C : Set} {P : A → Set} {Q : B → Set} (out : A → B → C)
         → (u v : All P) → u ≡ v → (k l : All Q) → k ≡ l
         → _≡_ {A = All λ y → Σ A λ a → P a × Σ B λ b → Q b × (out a b ≡ y)}
             (_ , fst u , snd u , fst k , snd k , refl) (_ , fst v , snd v , fst l , snd l , refl)
  rule₂≡ out u .u refl k .k refl = refl

  -- And for one premise.
  rule₁≡ : {A C : Set} {P : A → Set} (out : A → C) (u v : All P) → u ≡ v
         → _≡_ {A = All λ y → Σ A λ a → P a × (out a ≡ y)} (_ , fst u , snd u , refl) (_ , fst v , snd v , refl)
  rule₁≡ out u .u refl = refl

  left≡ : {A : Set} {P Q : A → Set} (u v : All P) → u ≡ v → _≡_ {A = All λ y → P y ⊎ Q y} (fst u , inl (snd u)) (fst v , inl (snd v))
  left≡ u .u refl = refl

  right≡ : {A : Set} {P Q : A → Set} (u v : All Q) → u ≡ v → _≡_ {A = All λ y → P y ⊎ Q y} (fst u , inr (snd u)) (fst v , inr (snd v))
  right≡ u .u refl = refl

  at : {A : Set} {P : A → Set} → ((a : A) → Prop (P a)) → {a b : A} → a ≡ b → (p : P a) (q : P b) → _≡_ {A = All P} (a , p) (b , q)
  at u refl p q = cong (_ ,_) (u _ p q)

module _ {Γ : Ctx} {τ : Ty} (ρ : Env Γ)
  {Z : Yield Γ τ → Set} {S : Natᵖ → Part τ → Yield (Γ ▸ nat ▸ τ) τ → Set}
  {ZZ : ∀ {y z} → Z y → Z z → Set} {SS : ∀ {n r n′ r′ y z} → S n r y → S n′ r′ z → Set}
  (someZ : ∀ {y} → Z y → Some τ (snd y)) (someS : ∀ {n r y} → S n r y → Some τ (snd y))
  (fitZ : ∀ {y z} (d : Z y) (c : Z z) → ZZ d c → Fits τ (snd y) (snd z))
  (fitS : ∀ {n r n′ r′ y z} (d : S n r y) (c : S n′ r′ z) → Fitsᴺ n n′ → Fits τ r r′ → SS d c → Fits τ (snd y) (snd z))
  (inS : ∀ {n r n′ r′ y z} (d : S n r y) (c : S n′ r′ z) → Fitsᴺ n n′ → Fits τ r r′ → SS d c → snd y ≡ snd z → fst y ≡ fst z)
  (onceZ : ∀ {y z} (d : Z y) (c : Z z) → ZZ d c → snd y ≡ snd z → _≡_ {A = All Z} (y , d) (z , c))
  (onceS : ∀ {n r y z} (d : S n r y) (c : S n r z) → SS d c → snd y ≡ snd z → _≡_ {A = All (S n r)} (y , d) (z , c))
  where

  recursion-once  : (m : Natᵖ) {y z : RecYield Γ τ} (d : Recursion Γ τ Z S m y) (c : Recursion Γ τ Z S m z)
                  → SameR ZZ SS m m d c → answer y ≡ answer z → _≡_ {A = All (Recursion Γ τ Z S m)} (y , d) (z , c)
  recursion-once? : (m : Natᵖ) {y z : RecYield Γ τ} (d : Recursion? Γ τ Z S m y) (c : Recursion? Γ τ Z S m z)
                  → SameR? ZZ SS m m d c → answer y ≡ answer z → _≡_ {A = All (Recursion? Γ τ Z S m)} (y , d) (z , c)
  recursion-once? m (inl refl) (inl refl) s q = refl
  recursion-once? m (inl refl) (inr c) s q = absurd-some τ q (recursion-some someZ someS m c)
  recursion-once? m (inr d) (inl refl) s q = absurd-some τ (sym q) (recursion-some someZ someS m d)
  recursion-once? m (inr d) (inr c) s q = right≡ (_ , d) (_ , c) (recursion-once m d c s q)
  recursion-once ⊥ᵖ () c s q
  recursion-once zeroᵖ (_ , d , refl) (_ , c , refl) s q =
    rule₁≡ (λ { (Δ , p) → Δ , zeroᵖ , p }) (_ , d) (_ , c) (onceZ d c s q)
  recursion-once (sucᵖ m) ((_ , _ , r) , d , _ , k , u , refl) ((_ , _ , r′) , c , _ , l , v , refl) (s , t) q =
    rule≡ {Q = λ a → S m (answer a)} {E = λ a b → snd (fst b) ≡ answer a}
      (λ { (Δ , m₁ , _) (((Θ , n) , _) , p) → join Γ Δ Θ , sucᵖ (joinᴺ m₁ n) , p }) (λ _ _ → part-unique τ)
      (_ , d) (_ , c) (recursion-once? m d c s r≡r′) (_ , k) (_ , l) (λ e → body e k l t q) u v
    where
    r≡r′ : r ≡ r′
    r≡r′ = trans (sym u) (trans (cong snd (inS k l (fitsᴺ-refl m)
      (recursion-fits? {ρ = ρ} {ρ} (fitsᴱ-refl Γ ρ) fitZ fitS m m d c (fitsᴺ-refl m) s) t q)) v)
    body : {a b : RecYield Γ τ} (e : a ≡ b) {y z : Yield (Γ ▸ nat ▸ τ) τ} (k : S m (answer a) y) (l : S m (answer b) z)
         → SS k l → snd y ≡ snd z → subst (λ a → All (S m (answer a))) e (y , k) ≡ (z , l)
    body refl k l t q = onceS k l t q

once  : ∀ {Γ τ} (e : Exp Γ τ) {ρ : Env Γ} {y z : Yield Γ τ} (d : ρ ⊢ e ⇓ y) (c : ρ ⊢ e ⇓ z)
      → Same e d c → snd y ≡ snd z → _≡_ {A = All (ρ ⊢ e ⇓_)} (y , d) (z , c)
once? : ∀ {Γ τ} (e : Exp Γ τ) {ρ : Env Γ} {y z : Yield Γ τ} (d : ρ ⊢ e ⇓? y) (c : ρ ⊢ e ⇓? z)
      → Same? e d c → snd y ≡ snd z → _≡_ {A = All (ρ ⊢ e ⇓?_)} (y , d) (z , c)
once* : ∀ {Γ Φ} (as : Args Γ Φ) {ρ : Env Γ} {y z : Env Γ × Env Φ} (d : ρ ⊢* as ⇓ y) (c : ρ ⊢* as ⇓ z)
      → Same* as d c → snd y ≡ snd z → _≡_ {A = All (ρ ⊢* as ⇓_)} (y , d) (z , c)
once {τ = τ} (var x) {ρ} (p , m , refl) (q , n , refl) s e =
  rule₁≡ (λ p → only x p , p) (p , m) (q , n) (at (λ p → parts-once τ p (value x ρ)) e m n)
once zeroᵉ refl refl s e = refl
once (sucᵉ a) (_ , d , refl) (_ , c , refl) s e =
  rule₁≡ (λ { (Δ , p) → Δ , sucᵖ p }) (_ , d) (_ , c) (once? a d c s (cong pred e))
once {Γ} (pairᵉ {σ = σ} {τ} a b) (_ , d , _ , k , refl) (_ , c , _ , l , refl) (s , t) e =
  rule₂≡ (λ { (Δ , p) (Θ , q) → join Γ Δ Θ , pairᵖ p q }) (_ , d) (_ , c) (once? a d c s (cong (firstOr (nothingOf σ)) e))
    (_ , k) (_ , l) (once? b k l t (cong (secondOr (nothingOf τ)) e))
once failᵉ () c s e
once (a ⁇ᵉ b) (inl d) (inr c) () e
once (a ⁇ᵉ b) (inr d) (inl c) () e
once (a ⁇ᵉ b) (inl d) (inl c) s e = left≡ (_ , d) (_ , c) (once a d c s e)
once (a ⁇ᵉ b) (inr d) (inr c) s e = right≡ (_ , d) (_ , c) (once b d c s e)
once {Γ} (bindᵉ {σ = σ} a b) {ρ} ((_ , q) , d , _ , k , u , refl) ((_ , q′) , c , _ , l , v , refl) (s , t) e =
  rule≡ {Q = λ y → (ρ , snd y) ⊢ b ⇓_} {E = λ y w → snd (fst w) ≡ snd y} (λ { (Δ , _) ((Θ , _) , p) → join Γ Δ Θ , p })
    (λ _ _ → part-unique σ) (_ , d) (_ , c) (once? a d c s q≡q′) (_ , k) (_ , l) (λ e′ → body e′ k l t e) u v
  where
  q≡q′ : q ≡ q′
  q≡q′ = trans (sym u) (trans (cong snd (demand-once b k l (fitsᴱ-refl Γ ρ , yields-fit? a d c (fitsᴱ-refl Γ ρ) s) t e)) v)
  body : {y y′ : Yield Γ σ} (e : y ≡ y′) {w z : _} (k : (ρ , snd y) ⊢ b ⇓ w) (l : (ρ , snd y′) ⊢ b ⇓ z)
       → Same b k l → snd w ≡ snd z → subst (λ y → All ((ρ , snd y) ⊢ b ⇓_)) e (w , k) ≡ (z , l)
  body refl k l t e = once b k l t e
once {Γ} (call {Δ = Φ} g as) {ρ} ((_ , qs) , d , _ , k , u , refl) ((_ , qs′) , c , _ , l , v , refl) (s , t) e =
  rule≡ {Q = λ y → snd y ⊢ g ⇓_} {E = λ y w → fst w ≡ snd y} (λ { (Δ , _) (_ , p) → Δ , p })
    (λ _ _ → unique (_≟ᴱ_ {Φ})) (_ , d) (_ , c) (once* as d c s qs≡qs′) (_ , k) (_ , l) (λ e′ → body e′ k l t e) u v
  where
  qs≡qs′ : qs ≡ qs′
  qs≡qs′ = trans (sym u) (trans (demand-once g k l (yields-fit* as d c (fitsᴱ-refl Γ ρ) s) t e) v)
  body : {y y′ : Env Γ × Env Φ} (e : y ≡ y′) {w z : _} (k : snd y ⊢ g ⇓ w) (l : snd y′ ⊢ g ⇓ z)
       → Same g k l → snd w ≡ snd z → subst (λ y → All (snd y ⊢ g ⇓_)) e (w , k) ≡ (z , l)
  body refl k l t e = once g k l t e
once {Γ} {τ} (rec a z b) {ρ} ((_ , m) , d , _ , k , u , refl) ((_ , m′) , c , _ , l , v , refl) (s , t) e =
  rule≡ {Q = λ y → Run (snd y)} {E = λ y w → fst (snd w) ≡ snd y} (λ { (Δ , _) (Θ , _ , p) → join Γ Δ Θ , p })
    (λ _ _ → part-unique nat) (_ , d) (_ , c) (once a d c s m≡m′) (_ , k) (_ , l) (λ e′ → body e′ k l t e) u v
  where
  Run : Natᵖ → RecYield Γ τ → Set
  Run = Recursion Γ τ (ρ ⊢ z ⇓_) (λ n r → ((ρ , n) , r) ⊢ b ⇓_)
  same : Fitsᴱ Γ ρ ρ
  same = fitsᴱ-refl Γ ρ
  m≡m′ : m ≡ m′
  m≡m′ = trans (sym u) (trans (cong (λ y → fst (snd y))
    (recursion-demand (yields-some z) (yields-some z) (yields-some b) (yields-some b) {ρ} {ρ} same
      (λ d c → yields-fit z d c same) (λ d c n r → yields-fit b d c ((same , n) , r))
      (λ d c → demand-once z d c same) (λ d c n r → demand-once b d c ((same , n) , r))
      m m′ k l (yields-fit a d c same s) t e)) v)
  body : {y y′ : Yield Γ nat} (e : y ≡ y′) {w x : RecYield Γ τ} (k : Run (snd y) w) (l : Run (snd y′) x)
       → SameR (Same z) (Same b) (snd y) (snd y′) k l → answer w ≡ answer x
       → subst (λ y → All (Run (snd y))) e (w , k) ≡ (x , l)
  body {y} refl k l t e = recursion-once ρ (yields-some z) (yields-some b)
    (λ d c → yields-fit z d c same) (λ d c n r → yields-fit b d c ((same , n) , r))
    (λ d c n r → demand-once b d c ((same , n) , r)) (once z) (once b) (snd y) k l t e
once? a (inl refl) (inl refl) s e = refl
once? {τ = τ} a (inl refl) (inr c) s e = absurd-some τ e (yields-some a c)
once? {τ = τ} a (inr d) (inl refl) s e = absurd-some τ (sym e) (yields-some a d)
once? a (inr d) (inr c) s e = right≡ (_ , d) (_ , c) (once a d c s e)
once* ε refl refl s e = refl
once* {Γ} (as ▹ a) (_ , d , _ , k , refl) (_ , c , _ , l , refl) (s , t) e =
  rule₂≡ (λ { (Δ , qs) (Θ , q) → join Γ Δ Θ , (qs , q) }) (_ , d) (_ , c) (once* as d c s (cong fst e))
    (_ , k) (_ , l) (once? a k l t (cong snd e))

------------------------------------------------------------------------
-- So nothing administrative is counted: at one result, two derivations are equal
-- exactly when they decide every choice that both demand in the same way.

private
  at-one : {A : Set} {P : A → Set} → Discrete A → {a : A} (p q : P a) → _≡_ {A = All P} (a , p) (a , q) → p ≡ q
  at-one {A} {P} _≟_ {a} p q e = trans (sym (cong (λ r → subst P r p) (unique _≟_ (cong fst e) refl))) (over (a , p) (a , q) e)
    where
    over : (u v : All P) (e : u ≡ v) → subst P (cong fst e) (snd u) ≡ snd v
    over u .u refl = refl

yield-eq : {Γ : Ctx} {τ : Ty} → Discrete (Yield Γ τ)
yield-eq {Γ} {τ} = _≟ᴱ_ {Γ ▸ τ}

unique-derivation : ∀ {Γ τ} (e : Exp Γ τ) {ρ : Env Γ} {y : Yield Γ τ} (d c : ρ ⊢ e ⇓ y) → Same e d c → d ≡ c
unique-derivation {Γ} {τ} e d c s = at-one (yield-eq {Γ} {τ}) d c (once e d c s refl)

module _ {Γ : Ctx} {τ : Ty} {Z : Yield Γ τ → Set} {S : Natᵖ → Part τ → Yield (Γ ▸ nat ▸ τ) τ → Set}
  {ZZ : ∀ {y z} → Z y → Z z → Set} {SS : ∀ {n r n′ r′ y z} → S n r y → S n′ r′ z → Set}
  (inZ : ∀ {y} (d : Z y) → ZZ d d) (inS : ∀ {n r y} (d : S n r y) → SS d d) where

  sameR-refl  : (m : Natᵖ) {y : RecYield Γ τ} (d : Recursion Γ τ Z S m y) → SameR ZZ SS m m d d
  sameR?-refl : (m : Natᵖ) {y : RecYield Γ τ} (d : Recursion? Γ τ Z S m y) → SameR? ZZ SS m m d d
  sameR?-refl m (inl _) = tt
  sameR?-refl m (inr d) = sameR-refl m d
  sameR-refl ⊥ᵖ       ()
  sameR-refl zeroᵖ    (_ , d , _) = inZ d
  sameR-refl (sucᵖ m) (_ , d , _ , k , _) = sameR?-refl m d , inS k

same-refl  : ∀ {Γ τ} (e : Exp Γ τ) {ρ : Env Γ} {y : Yield Γ τ} (d : ρ ⊢ e ⇓ y) → Same e d d
same?-refl : ∀ {Γ τ} (e : Exp Γ τ) {ρ : Env Γ} {y : Yield Γ τ} (d : ρ ⊢ e ⇓? y) → Same? e d d
same*-refl : ∀ {Γ Φ} (as : Args Γ Φ) {ρ : Env Γ} {y : Env Γ × Env Φ} (d : ρ ⊢* as ⇓ y) → Same* as d d
same-refl (var x) d = tt
same-refl zeroᵉ d = tt
same-refl (sucᵉ e) (_ , d , _) = same?-refl e d
same-refl (pairᵉ a b) (_ , d , _ , k , _) = same?-refl a d , same?-refl b k
same-refl failᵉ ()
same-refl (a ⁇ᵉ b) (inl d) = same-refl a d
same-refl (a ⁇ᵉ b) (inr d) = same-refl b d
same-refl (bindᵉ e b) (_ , d , _ , k , _) = same?-refl e d , same-refl b k
same-refl (call f as) (_ , d , _ , k , _) = same*-refl as d , same-refl f k
same-refl (rec e z s) ((_ , m) , d , _ , k , _) = same-refl e d , sameR-refl (same-refl z) (same-refl s) m k
same?-refl e (inl _) = tt
same?-refl e (inr d) = same-refl e d
same*-refl ε d = tt
same*-refl (as ▹ a) (_ , d , _ , k , _) = same*-refl as d , same?-refl a k

------------------------------------------------------------------------
-- An expression without choices has at most one derivation for each requested part

Quiet  : ∀ {Γ τ} → Exp Γ τ → Set
Quiet* : ∀ {Γ Φ} → Args Γ Φ → Set
Quiet (var x)     = ⊤
Quiet zeroᵉ       = ⊤
Quiet (sucᵉ e)    = Quiet e
Quiet (pairᵉ a b) = Quiet a × Quiet b
Quiet (a ⁇ᵉ b)    = ⊥
Quiet failᵉ       = ⊤
Quiet (bindᵉ e b) = Quiet e × Quiet b
Quiet (call f as) = Quiet f × Quiet* as
Quiet (rec e z s) = Quiet e × (Quiet z × Quiet s)
Quiet* ε        = ⊤
Quiet* (as ▹ a) = Quiet* as × Quiet a

module _ {Γ : Ctx} {τ : Ty} {Z Z′ : Yield Γ τ → Set} {S S′ : Natᵖ → Part τ → Yield (Γ ▸ nat ▸ τ) τ → Set}
  {ZZ : ∀ {y z} → Z y → Z′ z → Set} {SS : ∀ {n r n′ r′ y z} → S n r y → S′ n′ r′ z → Set}
  (inZ : ∀ {y z} (d : Z y) (c : Z′ z) → ZZ d c) (inS : ∀ {n r n′ r′ y z} (d : S n r y) (c : S′ n′ r′ z) → SS d c) where

  quietR  : (m m′ : Natᵖ) {y z : RecYield Γ τ} (d : Recursion Γ τ Z S m y) (c : Recursion Γ τ Z′ S′ m′ z) → SameR ZZ SS m m′ d c
  quietR? : (m m′ : Natᵖ) {y z : RecYield Γ τ} (d : Recursion? Γ τ Z S m y) (c : Recursion? Γ τ Z′ S′ m′ z) → SameR? ZZ SS m m′ d c
  quietR? m m′ (inl _) c       = tt
  quietR? m m′ (inr _) (inl _) = tt
  quietR? m m′ (inr d) (inr c) = quietR m m′ d c
  quietR ⊥ᵖ       m′        () c
  quietR zeroᵖ    ⊥ᵖ        d ()
  quietR zeroᵖ    zeroᵖ     (_ , d , _) (_ , c , _) = inZ d c
  quietR zeroᵖ    (sucᵖ m′) d c = tt
  quietR (sucᵖ m) ⊥ᵖ        d ()
  quietR (sucᵖ m) zeroᵖ     d c = tt
  quietR (sucᵖ m) (sucᵖ m′) (_ , d , _ , k , _) (_ , c , _ , l , _) = quietR? m m′ d c , inS k l

quiet-same  : ∀ {Γ τ} (e : Exp Γ τ) → Quiet e → {ρ θ : Env Γ} {y z : Yield Γ τ} (d : ρ ⊢ e ⇓ y) (c : θ ⊢ e ⇓ z) → Same e d c
quiet-same? : ∀ {Γ τ} (e : Exp Γ τ) → Quiet e → {ρ θ : Env Γ} {y z : Yield Γ τ} (d : ρ ⊢ e ⇓? y) (c : θ ⊢ e ⇓? z) → Same? e d c
quiet-same* : ∀ {Γ Φ} (as : Args Γ Φ) → Quiet* as → {ρ θ : Env Γ} {y z : Env Γ × Env Φ} (d : ρ ⊢* as ⇓ y) (c : θ ⊢* as ⇓ z) → Same* as d c
quiet-same (var x) q d c = tt
quiet-same zeroᵉ q d c = tt
quiet-same (sucᵉ e) q (_ , d , _) (_ , c , _) = quiet-same? e q d c
quiet-same (pairᵉ a b) (q , r) (_ , d , _ , k , _) (_ , c , _ , l , _) = quiet-same? a q d c , quiet-same? b r k l
quiet-same (a ⁇ᵉ b) () d c
quiet-same failᵉ q () c
quiet-same (bindᵉ e b) (q , r) (_ , d , _ , k , _) (_ , c , _ , l , _) = quiet-same? e q d c , quiet-same b r k l
quiet-same (call f as) (q , r) (_ , d , _ , k , _) (_ , c , _ , l , _) = quiet-same* as r d c , quiet-same f q k l
quiet-same (rec e z s) (q , r , t) ((_ , m) , d , _ , k , _) ((_ , m′) , c , _ , l , _) =
  quiet-same e q d c , quietR (quiet-same z r) (quiet-same s t) m m′ k l
quiet-same? e q (inl _) c       = tt
quiet-same? e q (inr _) (inl _) = tt
quiet-same? e q (inr d) (inr c) = quiet-same e q d c
quiet-same* ε q d c = tt
quiet-same* (as ▹ a) (q , r) (_ , d , _ , k , _) (_ , c , _ , l , _) = quiet-same* as q d c , quiet-same? a r k l

quiet-once : ∀ {Γ τ} (e : Exp Γ τ) → Quiet e → {ρ : Env Γ} {y : Yield Γ τ} → Prop (ρ ⊢ e ⇓ y)
quiet-once e q d c = unique-derivation e d c (quiet-same e q d c)

------------------------------------------------------------------------
-- The two ways to one answer in `0 ⁇ 0` stay two: they decide differently.

still-two : _≡_ {A = (zeroᵉ ⁇ᵉ zeroᵉ) yields zero} (inl refl) (inr refl) → ⊥
still-two e = subst (λ { (inl _) → ⊤ ; (inr _) → ⊥ }) e tt
