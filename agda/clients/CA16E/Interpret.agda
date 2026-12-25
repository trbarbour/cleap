{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA16E: what renaming does to the meaning of a source term. Renamed by `r`, a term has
-- in `ρ` the derivations that it had where each variable x has the value of `r x`: the same
-- ones, in the same order, with the demands moved along. It is enough that `r` doesn't
-- send two variables to one. Like the reference, this knows the source language alone.
module CA16E.Interpret where

open import Kics.Base
open import Kics.Bag
open import Meaning.Demand
open import Meaning.Answers
open import CA16E.Rename

------------------------------------------------------------------------
-- Environments, read by their variables

env-ext : (Γ : Ctx) {ρ θ : Env Γ} → (∀ {τ} (x : Var Γ τ) → value x ρ ≡ value x θ) → ρ ≡ θ
env-ext ∅       e = refl
env-ext (Γ ▸ τ) e = both-yes _,_ (env-ext Γ λ x → e (there x)) (e here)

-- The environment in which x has the value that `r x` has in `ρ`
pull : ∀ {Γ Δ} → Ren Γ Δ → Env Δ → Env Γ
pull {∅}     r ρ = tt
pull {Γ ▸ τ} r ρ = pull (r ∘ʳ there) ρ , value (r here) ρ

value-pull : ∀ {Γ Δ τ} (r : Ren Γ Δ) (ρ : Env Δ) (x : Var Γ τ) → value x (pull r ρ) ≡ value (r x) ρ
value-pull r ρ here      = refl
value-pull r ρ (there x) = value-pull (r ∘ʳ there) ρ x

pull-lift : ∀ {Γ Δ σ} (r : Ren Γ Δ) (ρ : Env Δ) (p : Part σ) → pull (lift r) (ρ , p) ≡ (pull r ρ , p)
pull-lift {Γ} r ρ p = cong (_, p) (env-ext Γ λ x → trans (value-pull (there ∘ʳ r) (ρ , p) x) (sym (value-pull r ρ x)))

pull-pull : ∀ {Γ Δ} (r : Ren Γ Δ) (s : Ren Δ Γ) → r ∘ʳ s ≗ idʳ → (ρ : Env Δ) → pull s (pull r ρ) ≡ ρ
pull-pull {Δ = Δ} r s e ρ = env-ext Δ λ x → trans (value-pull s (pull r ρ) x) (trans (value-pull r ρ (s x)) (cong (λ y → value y ρ) (e x)))

------------------------------------------------------------------------
-- When two variables of a context are one

Same : ∀ {Γ σ τ} → Var Γ σ → Var Γ τ → Set
Same here y with front y
... | inl _ = ⊤
... | inr _ = ⊥
Same (there x) y with front y
... | inl _ = ⊥
... | inr z = Same x z

same-refl : ∀ {Γ τ} (x : Var Γ τ) → Same x x
same-refl here      = tt
same-refl (there x) = same-refl x

same-elim : ∀ {Γ σ} (P : ∀ {τ} → Var Γ τ → Set) (x : Var Γ σ) → P x → ∀ {τ} (y : Var Γ τ) → Same x y → P y
same-elim P here      p = cases (λ y → Same here y → P y) (λ _ → p) λ _ ()
same-elim P (there x) p = cases (λ y → Same (there x) y → P y) (λ ()) (same-elim (λ y → P (there y)) x p)

same? : ∀ {Γ σ τ} (x : Var Γ σ) (y : Var Γ τ) → Same x y ⊎ (Same x y → ⊥)
same? here      = cases (λ y → Same here y ⊎ (Same here y → ⊥)) (inl tt) λ _ → inr λ ()
same? (there x) = cases (λ y → Same (there x) y ⊎ (Same (there x) y → ⊥)) (inr λ ()) (same? x)

-- `r` keeps different variables apart.
Apart : ∀ {Γ Δ} → Ren Γ Δ → Set
Apart {Γ} r = ∀ {σ τ} (x : Var Γ σ) (y : Var Γ τ) → Same (r x) (r y) → Same x y

lift-apart : ∀ {Γ Δ σ} {r : Ren Γ Δ} → Apart r → Apart (lift {σ = σ} r)
lift-apart {Γ} {σ = σ} {r} a x y = cases (λ x → ∀ {τ} (y : Var (Γ ▸ σ) τ) → Same (lift r x) (lift r y) → Same x y)
  (cases (λ y → Same here (lift r y) → Same here y) (λ _ → tt) λ _ ())
  (λ x → cases (λ y → Same (there (r x)) (lift r y) → Same (there x) y) (λ ()) (a x)) x y

there-apart : ∀ {Γ σ} → Apart (there {Γ} {σ})
there-apart x y s = s

perm-apart : ∀ {Γ Δ} (p : Perm Γ Δ) → Apart (to p)
perm-apart p x y s =
  subst (λ x′ → Same x′ y) (from-to p x) (subst (λ y′ → Same (from p (to p x)) y′) (from-to p y)
    (same-elim (λ z → Same (from p (to p x)) (from p z)) (to p x) (same-refl (from p (to p x))) (to p y) s))

------------------------------------------------------------------------
-- What the rules demand of an environment, pulled back

value-unused : ∀ {Γ τ} (x : Var Γ τ) → value x (unused Γ) ≡ nothingOf τ
value-unused here      = refl
value-unused (there x) = value-unused x

value-join : ∀ {Γ τ} (x : Var Γ τ) (Δ Θ : Env Γ) → value x (join Γ Δ Θ) ≡ joinᵖ τ (value x Δ) (value x Θ)
value-join here      Δ       Θ       = refl
value-join (there x) (Δ , _) (Θ , _) = value-join x Δ Θ

value-only : ∀ {Γ τ} (x : Var Γ τ) (p : Part τ) → value x (only x p) ≡ p
value-only here      p = refl
value-only (there x) p = value-only x p

value-other : ∀ {Γ σ τ} (x : Var Γ σ) (p : Part σ) (y : Var Γ τ) → (Same x y → ⊥) → value y (only x p) ≡ nothingOf τ
value-other here      p = cases (λ y → (Same here y → ⊥) → value y (only here p) ≡ _) (λ n → ⊥-elim (n tt)) λ y _ → value-unused y
value-other (there x) p = cases (λ y → (Same (there x) y → ⊥) → value y (only (there x) p) ≡ _) (λ _ → refl) (value-other x p)

module _ {Γ Δ : Ctx} (r : Ren Γ Δ) where

  pull-unused : pull r (unused Δ) ≡ unused Γ
  pull-unused = env-ext Γ λ x → trans (value-pull r _ x) (trans (value-unused (r x)) (sym (value-unused x)))

  pull-join : (Θ Φ : Env Δ) → pull r (join Δ Θ Φ) ≡ join Γ (pull r Θ) (pull r Φ)
  pull-join Θ Φ = env-ext Γ λ {τ} x → trans (value-pull r _ x) (trans (value-join (r x) Θ Φ)
    (sym (trans (value-join x (pull r Θ) (pull r Φ)) (both-yes (joinᵖ τ) (value-pull r Θ x) (value-pull r Φ x)))))

  pull-only : Apart r → ∀ {σ} (x : Var Γ σ) (p : Part σ) → pull r (only (r x) p) ≡ only x p
  pull-only apart x p = env-ext Γ λ y → trans (value-pull r _ y) (at y)
    where
    at : ∀ {τ} (y : Var Γ τ) → value (r y) (only (r x) p) ≡ value y (only x p)
    at y with same? x y
    ... | inl s = same-elim (λ y → value (r y) (only (r x) p) ≡ value y (only x p)) x (trans (value-only (r x) p) (sym (value-only x p))) y s
    ... | inr n = trans (value-other (r x) p (r y) λ s → n (apart x y s)) (sym (value-other x p y n))

------------------------------------------------------------------------
-- Lists. `each` over two lists that correspond, with steps that correspond

mapᴸ : {A B : Set} → (A → B) → List A → List B
mapᴸ f []       = []
mapᴸ f (x ∷ xs) = f x ∷ mapᴸ f xs

mapᴸ-++ : {A B : Set} (f : A → B) (xs ys : List A) → mapᴸ f (xs ++ ys) ≡ mapᴸ f xs ++ mapᴸ f ys
mapᴸ-++ f []       ys = refl
mapᴸ-++ f (x ∷ xs) ys = cong (f x ∷_) (mapᴸ-++ f xs ys)

mapᴸ-undo : {A B : Set} (f : A → B) (g : B → A) → (∀ a → g (f a) ≡ a) → (xs : List A) → mapᴸ g (mapᴸ f xs) ≡ xs
mapᴸ-undo f g e []       = refl
mapᴸ-undo f g e (x ∷ xs) = both-yes _∷_ (e x) (mapᴸ-undo f g e xs)

private
  along : {A B C D : Set} (f : A → B) (g : C → D) (xs : List A) {ys : List B} {h : A → List C} {k : B → List D}
        → mapᴸ f xs ≡ ys → (∀ a → mapᴸ g (h a) ≡ k (f a)) → mapᴸ g (each xs h) ≡ each ys k
  along f g []       refl e = refl
  along f g (x ∷ xs) {h = h} refl e = trans (mapᴸ-++ g (h x) (each xs h)) (both-yes _++_ (e x) (along f g xs refl e))

  kept : {A B C : Set} (g : B → C) (d : Dec A) {b : B} {c : C} → g b ≡ c → mapᴸ g (keep d b) ≡ keep d c
  kept g (yes _) e = cong (_∷ []) e
  kept g (no _)  e = refl

------------------------------------------------------------------------
-- The theorem

-- A yield with its demand pulled back. The part of the result stays.
moved : ∀ {Γ Δ} {B : Set} → Ren Γ Δ → Env Δ × B → Env Γ × B
moved r (Θ , p) = pull r Θ , p

private
  moved₁ : ∀ {Γ Δ} {A B : Set} → Ren Γ Δ → (Env Δ × A) × B → (Env Γ × A) × B
  moved₁ r ((Θ , q) , p) = (pull r Θ , q) , p
  moved₂ : ∀ {Γ Δ} {A B C : Set} → Ren Γ Δ → ((Env Δ × A) × B) × C → ((Env Γ × A) × B) × C
  moved₂ r (((Θ , n) , q) , p) = ((pull r Θ , n) , q) , p

  mapᴸ-cong : {A B : Set} {f g : A → B} → (∀ a → f a ≡ g a) → (xs : List A) → mapᴸ f xs ≡ mapᴸ g xs
  mapᴸ-cong e []       = refl
  mapᴸ-cong e (x ∷ xs) = both-yes _∷_ (e x) (mapᴸ-cong e xs)

renamed  : ∀ {Γ Δ τ} (r : Ren Γ Δ) → Apart r → (e : Exp Γ τ) (ρ : Env Δ) → mapᴸ (moved r) (⟦ rename r e ⟧ ρ) ≡ ⟦ e ⟧ (pull r ρ)
renamed? : ∀ {Γ Δ τ} (r : Ren Γ Δ) → Apart r → (e : Exp Γ τ) (ρ : Env Δ) → mapᴸ (moved r) (⟦ rename r e ⟧? ρ) ≡ ⟦ e ⟧? (pull r ρ)
renamed* : ∀ {Γ Δ Φ} (r : Ren Γ Δ) → Apart r → (as : Args Γ Φ) (ρ : Env Δ) → mapᴸ (moved r) (⟦ rename* r as ⟧* ρ) ≡ ⟦ as ⟧* (pull r ρ)

private
  -- Under one binder and under two
  renamed₁ : ∀ {Γ Δ σ τ} (r : Ren Γ Δ) → Apart r → (b : Exp (Γ ▸ σ) τ) (ρ : Env Δ) (q : Part σ)
           → mapᴸ (moved₁ r) (⟦ rename (lift r) b ⟧ (ρ , q)) ≡ ⟦ b ⟧ (pull r ρ , q)
  renamed₁ r a b ρ q = trans (mapᴸ-cong (λ { ((Θ , q′) , p) → cong (_, p) (sym (pull-lift r Θ q′)) }) (⟦ rename (lift r) b ⟧ (ρ , q)))
    (trans (renamed (lift r) (lift-apart a) b (ρ , q)) (cong ⟦ b ⟧ (pull-lift r ρ q)))
  renamed₂ : ∀ {Γ Δ σ σ′ τ} (r : Ren Γ Δ) → Apart r → (b : Exp (Γ ▸ σ ▸ σ′) τ) (ρ : Env Δ) (n : Part σ) (q : Part σ′)
           → mapᴸ (moved₂ r) (⟦ rename (lift (lift r)) b ⟧ ((ρ , n) , q)) ≡ ⟦ b ⟧ ((pull r ρ , n) , q)
  renamed₂ r a b ρ n q = trans (mapᴸ-cong (λ { (((Θ , n′) , q′) , p) → cong (λ Θ → (Θ , q′) , p) (sym (pull-lift r Θ n′)) }) (⟦ rename (lift (lift r)) b ⟧ ((ρ , n) , q)))
    (trans (renamed₁ (lift r) (lift-apart a) b (ρ , n) q) (cong (λ ρ → ⟦ b ⟧ (ρ , q)) (pull-lift r ρ n)))

  module _ {Γ Δ : Ctx} {τ : Ty} (r : Ren Γ Δ)
    {z : List (Yield Δ τ)} {z′ : List (Yield Γ τ)} (zs : mapᴸ (moved r) z ≡ z′)
    {s : Natᵖ → Part τ → List (Yield (Δ ▸ nat ▸ τ) τ)} {s′ : Natᵖ → Part τ → List (Yield (Γ ▸ nat ▸ τ) τ)}
    (ss : ∀ n q → mapᴸ (moved₂ r) (s n q) ≡ s′ n q) where
    renamedᴿ  : (m : Natᵖ) → mapᴸ (moved r) (recursion Δ τ z s m) ≡ recursion Γ τ z′ s′ m
    renamedᴿ? : (m : Natᵖ) → mapᴸ (moved r) (recursion? Δ τ z s m) ≡ recursion? Γ τ z′ s′ m
    renamedᴿ? m = both-yes _∷_ (cong (λ Θ → Θ , ⊥ᵖ , nothingOf τ) (pull-unused r)) (renamedᴿ m)
    renamedᴿ ⊥ᵖ       = refl
    renamedᴿ zeroᵖ    = along (moved r) (moved r) z zs λ _ → refl
    renamedᴿ (sucᵖ m) = along (moved r) (moved r) (recursion? Δ τ z s m)
      {k = λ { (Θ , m′ , q) → each (s′ m q) λ { (((Φ , n) , q′) , p) → keep (_≟ᵖ_ {τ} q′ q) (join Γ Θ Φ , sucᵖ (joinᴺ m′ n) , p) } }} (renamedᴿ? m) λ { (Θ , m′ , q) →
      along (moved₂ r) (moved r) (s m q)
        {k = λ { (((Φ , n) , q′) , p) → keep (_≟ᵖ_ {τ} q′ q) (join Γ (pull r Θ) Φ , sucᵖ (joinᴺ m′ n) , p) }} (ss m q) λ { (((Φ , n) , q′) , p) →
      kept (moved r) (_≟ᵖ_ {τ} q′ q) (cong (λ Θ → Θ , sucᵖ (joinᴺ m′ n) , p) (pull-join r Θ Φ)) } }

renamed? {τ = τ} r a e ρ = both-yes _∷_ (cong (_, nothingOf τ) (pull-unused r)) (renamed r a e ρ)

renamed r a (var {τ = τ} x) ρ = trans (along (λ p → p) (moved r) (parts τ (value (r x) ρ)) (mapᴸ-same _)
    (λ p → cong (λ Θ → (Θ , p) ∷ []) (pull-only r a x p)))
    (cong (λ v → each (parts τ v) λ p → one (only x p , p)) (sym (value-pull r ρ x)))
  where
  mapᴸ-same : {A : Set} (xs : List A) → mapᴸ (λ p → p) xs ≡ xs
  mapᴸ-same []       = refl
  mapᴸ-same (x ∷ xs) = cong (x ∷_) (mapᴸ-same xs)
renamed r a zeroᵉ ρ = cong (λ Θ → (Θ , zeroᵖ) ∷ []) (pull-unused r)
renamed r a (sucᵉ e) ρ = along (moved r) (moved r) (⟦ rename r e ⟧? ρ) {h = λ { (Θ , p) → one (Θ , sucᵖ p) }} {k = λ { (Θ , p) → one (Θ , sucᵖ p) }} (renamed? r a e ρ) λ _ → refl
renamed r a (pairᵉ e f) ρ =
  along (moved r) (moved r) (⟦ rename r e ⟧? ρ)
    {k = λ { (Θ , p) → each (⟦ f ⟧? (pull r ρ)) λ { (Φ , q) → one (join _ Θ Φ , pairᵖ p q) } }} (renamed? r a e ρ) λ { (Θ , p) →
  along (moved r) (moved r) (⟦ rename r f ⟧? ρ) {k = λ { (Φ , q) → one (join _ (pull r Θ) Φ , pairᵖ p q) }} (renamed? r a f ρ) λ { (Φ , q) → cong (λ Θ → (Θ , pairᵖ p q) ∷ []) (pull-join r Θ Φ) } }
renamed r a (e ⁇ᵉ f) ρ = trans (mapᴸ-++ (moved r) (⟦ rename r e ⟧ ρ) (⟦ rename r f ⟧ ρ)) (both-yes _++_ (renamed r a e ρ) (renamed r a f ρ))
renamed r a failᵉ ρ = refl
renamed r a (bindᵉ {σ = σ} e b) ρ =
  along (moved r) (moved r) (⟦ rename r e ⟧? ρ)
    {k = λ { (Θ , q) → each (⟦ b ⟧ (pull r ρ , q)) λ { ((Φ , q′) , p) → keep (_≟ᵖ_ {σ} q′ q) (join _ Θ Φ , p) } }} (renamed? r a e ρ) λ { (Θ , q) →
  along (moved₁ r) (moved r) (⟦ rename (lift r) b ⟧ (ρ , q))
    {k = λ { ((Φ , q′) , p) → keep (_≟ᵖ_ {σ} q′ q) (join _ (pull r Θ) Φ , p) }} (renamed₁ r a b ρ q) λ { ((Φ , q′) , p) →
  kept (moved r) (_≟ᵖ_ {σ} q′ q) (cong (_, p) (pull-join r Θ Φ)) } }
renamed r a (call {Δ = Φ} f as) ρ =
  along (moved r) (moved r) (⟦ rename* r as ⟧* ρ) (renamed* r a as ρ) λ { (Θ , qs) →
  along (λ y → y) (moved r) (⟦ f ⟧ qs) (mapᴸ-same (⟦ f ⟧ qs)) λ { (qs′ , p) → kept (moved r) (_≟ᴱ_ {Φ} qs′ qs) refl } }
  where
  mapᴸ-same : {A : Set} (xs : List A) → mapᴸ (λ p → p) xs ≡ xs
  mapᴸ-same []       = refl
  mapᴸ-same (x ∷ xs) = cong (x ∷_) (mapᴸ-same xs)
renamed r a (rec {τ = τ} e z s) ρ =
  along (moved r) (moved r) (⟦ rename r e ⟧ ρ) (renamed r a e ρ) λ { (Θ , m) →
  along (moved r) (moved r) (recursion _ τ _ _ m) (renamedᴿ r (renamed r a z ρ) (λ n q → renamed₂ r a s ρ n q) m) λ { (Φ , m′ , p) →
  kept (moved r) (m′ ≟ᴺ m) (cong (_, p) (pull-join r Θ Φ)) } }
renamed* r a ε ρ = cong (λ Θ → (Θ , tt) ∷ []) (pull-unused r)
renamed* r a (as ▹ e) ρ =
  along (moved r) (moved r) (⟦ rename* r as ⟧* ρ) (renamed* r a as ρ) λ { (Θ , qs) →
  along (moved r) (moved r) (⟦ rename r e ⟧? ρ) {k = λ { (Φ , q) → one (join _ (pull r Θ) Φ , (qs , q)) }} (renamed? r a e ρ) λ { (Φ , q) → cong (λ Θ → (Θ , qs , q) ∷ []) (pull-join r Θ Φ) } }

------------------------------------------------------------------------
-- For a permutation nothing is lost on the way

module _ {Γ Δ : Ctx} {τ : Ty} (p : Perm Γ Δ) (e : Exp Γ τ) (ρ : Env Δ) where

  permuted : ⟦ rename (to p) e ⟧ ρ ≡ mapᴸ (moved (from p)) (⟦ e ⟧ (pull (to p) ρ))
  permuted = trans (sym (mapᴸ-undo (moved (to p)) (moved (from p)) (λ { (Θ , q) → cong (_, q) (pull-pull (to p) (from p) (to-from p) Θ) }) _))
    (cong (mapᴸ (moved (from p))) (renamed (to p) (perm-apart p) e ρ))

  -- One derivation for each one
  permuted≅ : (y : Yield Δ τ) → (ρ ⊢ rename (to p) e ⇓ y) ≅ (pull (to p) ρ ⊢ e ⇓ moved (to p) y)
  permuted≅ y = flip≅ (derivations (rename (to p) e) ρ y) ∘≅ among (⟦ rename (to p) e ⟧ ρ)
    ∘≅ same-list (renamed (to p) (perm-apart p) e ρ) ∘≅ derivations e (pull (to p) ρ) (moved (to p) y)
    where
    flip≅ : {A B : Set} → A ≅ B → B ≅ A
    flip≅ i = iso (_≅_.from i) (_≅_.to i) (_≅_.to-from i) (_≅_.from-to i)
    same-list : {A : Set} {a : A} {xs ys : List A} → xs ≡ ys → a ∈ xs ≅ a ∈ ys
    same-list refl = id≅
    back : (y : Yield Δ τ) → moved (from p) (moved (to p) y) ≡ y
    back (Θ , q) = cong (_, q) (pull-pull (to p) (from p) (to-from p) Θ)
    _≟ʸ_ : ∀ {Γ} → Discrete (Yield Γ τ)
    _≟ʸ_ {Γ} (Θ , a) (Φ , b) with _≟ᴱ_ {Γ} Θ Φ | _≟ᵖ_ {τ} a b
    ... | yes e | yes f = yes (both-yes _,_ e f)
    ... | no ¬e | _     = no λ g → ¬e (cong fst g)
    ... | yes _ | no ¬f = no λ g → ¬f (cong snd g)
    among : (ys : List (Yield Δ τ)) → y ∈ ys ≅ moved (to p) y ∈ mapᴸ (moved (to p)) ys
    among []       = id≅
    among (x ∷ ys) = iso (cong (moved (to p))) (λ e → trans (sym (back x)) (trans (cong (moved (from p)) e) (back y)))
      (λ e → unique _≟ʸ_ _ _) (λ e → unique _≟ʸ_ _ _) ⊎≅ among ys
