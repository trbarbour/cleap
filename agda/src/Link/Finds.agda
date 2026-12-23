{-# OPTIONS --safe --cubical-compatible #-}

-- Second half: what can be read is yielded by a derivation.
module Link.Finds where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies using (Below)
open import Kics.Types
open import Meaning.Demand hiding (join)
open import Meaning.Answers using (firstOr; secondOr; pred)
open import Meaning.Approximation
open import Meaning.Decisions
open import Meaning.Narrow using (atMostᴱ-trans; value-below)
open import Link.Read
open import Link.Follow
open import Link.Translate
open import Link.Decided
open import Link.Alike
open import Link.Covers using (along-≡; chosen)

------------------------------------------------------------------------
-- And whatever it reads is yielded by a source derivation with the decisions of
-- `ω`. The derivation is given for every environment that holds what it demands, so
-- it can be used where more has been evaluated for someone else.

Finds : ∀ {Γ τ e f A} → Tr Γ τ e f A → Decisions → Env Γ → Part τ → Set
Finds {Γ} {τ} {e} t ω ρ p = Σ (Env Γ) λ Δ → AtMostᴱ Γ Δ ρ
  × ((θ : Env Γ) → AtMostᴱ Γ Δ θ → Σ (θ ⊢ e ⇓ (Δ , p)) λ d → Kept (choices t d) ω)

Finds? : ∀ {Γ τ e f A} → Tr Γ τ e f A → Decisions → Env Γ → Part τ → Set
Finds? {Γ} {τ} {e} t ω ρ p = Σ (Env Γ) λ Δ → AtMostᴱ Γ Δ ρ
  × ((θ : Env Γ) → AtMostᴱ Γ Δ θ → Σ (θ ⊢ e ⇓? (Δ , p)) λ d → Kept (choices? t d) ω)

Finds* : ∀ {Γ Φ as gs A} → Tr* Γ Φ as gs A → Decisions → Env Γ → Env Φ → Set
Finds* {Γ} {Φ} {as} t ω ρ qs = Σ (Env Γ) λ Δ → AtMostᴱ Γ Δ ρ
  × ((θ : Env Γ) → AtMostᴱ Γ Δ θ → Σ (θ ⊢* as ⇓ (Δ , qs)) λ d → Kept (choices* t d) ω)

private
  along-≡ʳ : {τ : Ty} (ω : Decisions) (p : Part τ) {t u : Lifted τ} → t ≡ u → AtMost τ p (read τ ω t) → AtMost τ p (read τ ω u)
  along-≡ʳ {τ} ω p = subst (λ t → AtMost τ p (read τ ω t))

  not-nothing : {A : Set} (τ : Ty) (p : Part τ) → Some τ p → AtMost τ p (nothingOf τ) → A
  not-nothing nat     zeroᵖ    s ()
  not-nothing nat     (sucᵖ p) s ()
  not-nothing (σ ⊗ τ) (pairᵖ p q) s ()

  -- Which branch was read.
  Taken : {τ : Ty} → Decisions → ID → Lifted τ → Lifted τ → Part τ → Set
  Taken {τ} ω i l r p = ((decided i ω ≡ just false) × AtMost τ p (read τ ω l)) ⊎ ((decided i ω ≡ just true) × AtMost τ p (read τ ω r))

  taken : {τ : Ty} (ω : Decisions) (i : ID) (l r : Lifted τ) (p : Part τ) → Some τ p → AtMost τ p (read τ ω (choiceOf τ i l r)) → Taken ω i l r p
  taken {τ} ω i l r p s m = go (decided i ω) refl (subst (AtMost τ p) (read-choice τ ω i l r) m)
    where
    go : (d : Maybe Bool) → decided i ω ≡ d → AtMost τ p (pick d (nothingOf τ) (read τ ω l) (read τ ω r)) → Taken ω i l r p
    go nothing      e m = not-nothing τ p s m
    go (just false) e m = inl (e , m)
    go (just true)  e m = inr (e , m)

  kept-∷ : (i : ID) (b : Bool) (δ ω : Decisions) → decided i ω ≡ just b → Kept δ ω → Kept ((i , b) ∷ δ) ω
  kept-∷ i b δ ω e k j c (inl h) = trans (cong (λ x → decided x ω) (sym (cong fst h))) (trans e (cong (just ∘ snd) h))
  kept-∷ i b δ ω e k j c (inr m) = k j c m

  -- The parts of an environment that two premises demand.
  module Two (Γ : Ctx) (Δ Θ ρ : Env Γ) (a : AtMostᴱ Γ Δ ρ) (b : AtMostᴱ Γ Θ ρ) where
    both-in : AtMostᴱ Γ (Meaning.Demand.join Γ Δ Θ) ρ
    both-in = joinᴱ-least Γ Δ Θ ρ a b
    fst-in : (θ : Env Γ) → AtMostᴱ Γ (Meaning.Demand.join Γ Δ Θ) θ → AtMostᴱ Γ Δ θ
    fst-in θ = atMostᴱ-trans Γ Δ _ θ (joinᴱ-left Γ Δ Θ ρ a b)
    snd-in : (θ : Env Γ) → AtMostᴱ Γ (Meaning.Demand.join Γ Δ Θ) θ → AtMostᴱ Γ Θ θ
    snd-in θ = atMostᴱ-trans Γ Θ _ θ (joinᴱ-right Γ Δ Θ ρ a b)

atMostᴱ-refl : (Γ : Ctx) (ρ : Env Γ) → AtMostᴱ Γ ρ ρ
atMostᴱ-refl ∅       ρ       = tt
atMostᴱ-refl (Γ ▸ τ) (ρ , p) = atMostᴱ-refl Γ ρ , atMost-refl τ p

module _ {Γ : Ctx} {τ : Ty} {z : Exp Γ τ} {b : Exp (Γ ▸ nat ▸ τ) τ}
  {next : Supply → Supply} {F : Supply → Natᴸ → Envᴸ Γ → Lifted τ} {fz : Supply → Envᴸ Γ → Lifted τ} {fb : Supply → Envᴸ (Γ ▸ nat ▸ τ) → Lifted τ}
  (unfolds : Unfolds F next fz fb) {zeros steps : Supply → Region}
  (tz : (s : Supply) → Tr Γ τ z (fz s) (zeros s)) (tb : (s : Supply) → Tr (Γ ▸ nat ▸ τ) τ b (fb s) (steps s))
  (ω : Decisions) (γ : Envᴸ Γ)
  (findZ : (s : Supply) (p : Part τ) → Some τ p → AtMost τ p (read τ ω (fz s γ)) → Finds (tz s) ω (readᴱ Γ ω γ) p)
  (findS : (s : Supply) (n : Natᴸ) (u : Lifted τ) (p : Part τ) → Some τ p → AtMost τ p (read τ ω (fb s ((γ , n) , u)))
          → Finds (tb s) ω ((readᴱ Γ ω γ , readᴺ ω n) , read τ ω u) p) where

  private
    Rec Rec? : Env Γ → Natᵖ → RecYield Γ τ → Set
    Rec  θ = Recursion Γ τ (θ ⊢ z ⇓_) (λ n r → ((θ , n) , r) ⊢ b ⇓_)
    Rec? θ = Recursion? Γ τ (θ ⊢ z ⇓_) (λ n r → ((θ , n) , r) ⊢ b ⇓_)

    decide  : (m : Natᵖ) (s : Supply) (θ : Env Γ) {y : RecYield Γ τ} → Rec θ m y → Decisions
    decide  m s θ = choicesR next (λ s → choices (tz s)) (λ s → choices (tb s)) m s
    decide? : (m : Natᵖ) (s : Supply) (θ : Env Γ) {y : RecYield Γ τ} → Rec? θ m y → Decisions
    decide? m s θ = choicesR? next (λ s → choices (tz s)) (λ s → choices (tb s)) m s

    -- It demands `m` of the argument, which may have been evaluated further.
    RecFinds RecFinds? : Supply → Natᴸ → Part τ → Set
    RecFinds  s t p = Σ Natᵖ λ m → Σ (Env Γ) λ Δ → (m ⊑ᴺ readᴺ ω t) × (Some nat m × (AtMostᴱ Γ Δ (readᴱ Γ ω γ)
      × ((θ : Env Γ) (n : Natᵖ) → AtMostᴱ Γ Δ θ → m ⊑ᴺ n → Σ (Rec θ n (Δ , m , p)) λ k → Kept (decide n s θ k) ω)))
    RecFinds? s t p = Σ Natᵖ λ m → Σ (Env Γ) λ Δ → (m ⊑ᴺ readᴺ ω t) × (AtMostᴱ Γ Δ (readᴱ Γ ω γ)
      × ((θ : Env Γ) (n : Natᵖ) → AtMostᴱ Γ Δ θ → m ⊑ᴺ n → Σ (Rec? θ n (Δ , m , p)) λ k → Kept (decide? n s θ k) ω))

  findsR  : (t : Natᴸ) (s : Supply) (p : Part τ) → Some τ p → AtMost τ p (read τ ω (F s t γ)) → RecFinds s t p
  findsR? : (t : Natᴸ) (s : Supply) (p : Part τ) → AtMost τ p (read τ ω (F s t γ)) → RecFinds? s t p
  findsR? t s p a with some? τ p
  ... | inl e = ⊥ᵖ , unused Γ , tt , unused-below Γ _ , λ θ n _ _ → inl (cong (λ p → unused Γ , ⊥ᵖ , p) e) , kept-[] ω
  ... | inr x with findsR t s p x a
  ...   | m , Δ , c , _ , h , d = m , Δ , c , h , λ θ n i j → let k , l = d θ n i j in inr k , l
  findsR failᴺ s p x a = not-nothing τ p x (subst (AtMost τ p) (read-fails τ ω _ (Unfolds.at-fail unfolds s γ)) a)
  findsR zeroᴸ s p x a with findZ s p x (along-≡ʳ ω p (Unfolds.at-zero unfolds s γ) a)
  ... | Δ , h , d = zeroᵖ , Δ , tt , tt , h , at-zero
    where
    at-zero : (θ : Env Γ) (n : Natᵖ) → AtMostᴱ Γ Δ θ → zeroᵖ ⊑ᴺ n → Σ (Rec θ n (Δ , zeroᵖ , p)) λ k → Kept (decide n s θ k) ω
    at-zero θ ⊥ᵖ       i ()
    at-zero θ (sucᵖ n) i ()
    at-zero θ zeroᵖ    i j = let k , l = d θ i in (_ , k , refl) , l
  findsR (sucᴸ t) s p x a with findS s t (F (next s) t γ) p x (along-≡ʳ ω p (Unfolds.at-suc unfolds s t γ) a)
  ... | ((Θ , q) , u) , ((h , c) , v) , d with findsR? t (next s) u v
  ...   | m , Δ , c′ , h′ , k = sucᵖ (joinᴺ m q) , Meaning.Demand.join Γ Δ Θ , joinᴺ-least m q _ c′ c , tt , both-in , at-suc
    where
    open Two Γ Δ Θ (readᴱ Γ ω γ) h′ h
    at-suc : (θ : Env Γ) (n : Natᵖ) → AtMostᴱ Γ (Meaning.Demand.join Γ Δ Θ) θ → sucᵖ (joinᴺ m q) ⊑ᴺ n
           → Σ (Rec θ n (Meaning.Demand.join Γ Δ Θ , sucᵖ (joinᴺ m q) , p)) λ k → Kept (decide n s θ k) ω
    at-suc θ ⊥ᵖ       i ()
    at-suc θ zeroᵖ    i ()
    at-suc θ (sucᵖ n) i j =
      let k₁ , l₁ = k θ n (fst-in θ i) (transᴺ m _ n (joinᴺ-left m q _ c′ c) j)
          k₂ , l₂ = d ((θ , n) , u) ((snd-in θ i , transᴺ q _ n (joinᴺ-right m q _ c′ c) j) , atMost-refl τ u)
      in (_ , k₁ , _ , k₂ , refl , refl) , kept-both (decide? n (next s) θ k₁) (choices (tb s) k₂) ω l₁ l₂
  findsR (choiceᴺ i l r) s p x a with taken ω i (F s l γ) (F s r γ) p x (along-≡ʳ ω p (Unfolds.at-choice unfolds s i l r γ) a)
  ... | inl (e , a′) = let m , Δ , c , rest = findsR l s p x a′ in m , Δ , chosen {nat} ω i l r m false e c , rest
  ... | inr (e , a′) = let m , Δ , c , rest = findsR r s p x a′ in m , Δ , chosen {nat} ω i l r m true e c , rest

finds  : ∀ {Γ τ e f A} (t : Tr Γ τ e f A) (ω : Decisions) (γ : Envᴸ Γ) (p : Part τ) → Some τ p → AtMost τ p (read τ ω (f γ))
        → Finds t ω (readᴱ Γ ω γ) p
finds? : ∀ {Γ τ e f A} (t : Tr Γ τ e f A) (ω : Decisions) (γ : Envᴸ Γ) (p : Part τ) → AtMost τ p (read τ ω (f γ))
        → Finds? t ω (readᴱ Γ ω γ) p
finds* : ∀ {Γ Φ as gs A} (t : Tr* Γ Φ as gs A) (ω : Decisions) (γ : Envᴸ Γ) (qs : Env Φ) → AtMostᴱ Φ qs (readᴱ Φ ω (gs γ))
        → Finds* t ω (readᴱ Γ ω γ) qs

private
  value-only : ∀ {Γ τ} (x : Var Γ τ) (p : Part τ) (θ : Env Γ) → AtMostᴱ Γ (only x p) θ → AtMost τ p (value x θ)
  value-only here      p (θ , q) (_ , b) = b
  value-only (there x) p (θ , q) (b , _) = value-only x p θ b

finds {Γ} {τ} (varᵗ x e) ω γ p s a =
  only x p , only-below x p (readᴱ Γ ω γ) (subst (AtMost τ p) (read-value x ω γ) (along-≡ʳ ω p (e γ) a)) ,
  λ θ i → (p , parts-from τ p (value x θ) s (value-only x p θ i) , refl) , kept-[] ω
finds {Γ} (zeroᵗ e) ω γ p s a with p | s | along-≡ʳ ω p (e γ) a
... | zeroᵖ  | _  | _ = unused Γ , unused-below Γ _ , λ θ _ → refl , kept-[] ω
... | sucᵖ _ | _  | ()
finds {Γ} (sucᵗ e t) ω γ p s a with p | s | along-≡ʳ ω p (e γ) a
... | zeroᵖ  | _  | ()
... | sucᵖ q | _  | b = let Δ , h , d = finds? t ω γ q b in Δ , h , λ θ i → let k , l = d θ i in (_ , k , refl) , l
finds {τ = τ} {f = f} (failᵗ e) ω γ p s a = not-nothing τ p s (subst (AtMost τ p) (read-fails τ ω (f γ) (e γ)) a)
finds {Γ} (pairᵗ e t u _) ω γ p s a with p | s | along-≡ʳ ω p (e γ) a
... | pairᵖ p₁ p₂ | _ | b , c with finds? t ω γ p₁ b | finds? u ω γ p₂ c
...   | Δ , h , d | Θ , h′ , d′ = _ , both-in , λ θ i →
          let k , l = d θ (fst-in θ i) ; k′ , l′ = d′ θ (snd-in θ i) in (_ , k , _ , k′ , refl) , kept-both (choices? t k) (choices? u k′) ω l l′
  where open Two Γ Δ Θ (readᴱ Γ ω γ) h h′
finds {Γ} (choiceᵗ {g = g} {h} i e t u _ _) ω γ p s a with taken ω i (g γ) (h γ) p s (along-≡ʳ ω p (e γ) a)
... | inl (c , b) = let Δ , x , d = finds t ω γ p s b in Δ , x , λ θ j → let k , l = d θ j in inl k , kept-∷ i false (choices t k) ω c l
... | inr (c , b) = let Δ , x , d = finds u ω γ p s b in Δ , x , λ θ j → let k , l = d θ j in inr k , kept-∷ i true (choices u k) ω c l
finds {Γ} (bindᵗ {σ = σ} {g = g} e t u _) ω γ p s a with finds u ω (γ , g γ) p s (along-≡ʳ ω p (e γ) a)
... | (Θ , q) , (h′ , b) , d′ with finds? t ω γ q b
...   | Δ , h , d = _ , both-in , λ θ i →
          let k , l = d θ (fst-in θ i) ; k′ , l′ = d′ (θ , q) (snd-in θ i , atMost-refl σ q) in
          (_ , k , _ , k′ , refl , refl) , kept-both (choices? t k) (choices u k′) ω l l′
  where open Two Γ Δ Θ (readᴱ Γ ω γ) h h′
finds (callᵗ {Φ = Φ} {gs = gs} e ts u _) ω γ p s a with finds u ω (gs γ) p s (along-≡ʳ ω p (e γ) a)
... | qs , b , d′ with finds* ts ω γ qs b | d′ qs (atMostᴱ-refl Φ qs)
...   | Δ , h , d | k′ , l′ = Δ , h , λ θ i → let k , l = d θ i in
          (_ , k , _ , k′ , refl , refl) , kept-both (choices* ts k) (choices u k′) ω l l′
finds {Γ} (recᵗ {g = g} next s₀ e unfolds t tz tb _ _) ω γ p s a
  with findsR unfolds tz tb ω γ (λ s p x → finds (tz s) ω γ p x) (λ s n u p x → finds (tb s) ω ((γ , n) , u) p x) (g γ) s₀ p s (along-≡ʳ ω p (e γ) a)
... | m , Θ , b , x , h′ , d′ with finds t ω γ m x b
...   | Δ , h , d = _ , both-in , λ θ i →
          let k , l = d θ (fst-in θ i) ; k′ , l′ = d′ θ m (snd-in θ i) (reflᴺ m) in
          (_ , k , _ , k′ , refl , refl) , kept-both (choices t k) (choicesR next (λ s → choices (tz s)) (λ s → choices (tb s)) m s₀ k′) ω l l′
  where open Two Γ Δ Θ (readᴱ Γ ω γ) h h′
finds (inᵗ _ t)  ω γ p s a = finds t ω γ p s a
finds? {Γ} {τ} t ω γ p a with some? τ p
... | inl refl = unused Γ , unused-below Γ _ , λ θ _ → inl refl , kept-[] ω
... | inr s = let Δ , h , d = finds t ω γ p s a in Δ , h , λ θ i → let k , l = d θ i in inr k , l
finds* {Γ} εᵗ        ω γ qs a = unused Γ , unused-below Γ _ , λ θ _ → refl , kept-[] ω
finds* (in* _ ts) ω γ qs a = finds* ts ω γ qs a
finds* {Γ} (ts ▹ᵗ t) ω γ (qs , q) (a , b) with finds* ts ω γ qs a | finds? t ω γ q b
... | Δ , h , d | Θ , h′ , d′ = _ , both-in , λ θ i →
        let k , l = d θ (fst-in θ i) ; k′ , l′ = d′ θ (snd-in θ i) in (_ , k , _ , k′ , refl) , kept-both (choices* ts k) (choices? t k′) ω l l′
  where open Two Γ Δ Θ (readᴱ Γ ω γ) h h′
