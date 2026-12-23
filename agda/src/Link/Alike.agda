{-# OPTIONS --safe --cubical-compatible #-}

-- When all decisions of two derivations are kept by one set, the two are `Same`.
module Link.Alike where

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

------------------------------------------------------------------------
-- `ω` has made the decisions `δ`

Kept : Decisions → Decisions → Set
Kept δ ω = (i : ID) (b : Bool) → (i , b) ∈ δ → decided i ω ≡ just b

kept-first : (δ θ ω : Decisions) → Kept (δ ++ θ) ω → Kept δ ω
kept-first δ θ ω k i b m = k i b (∈-++ˡ δ m)

kept-second : (δ θ ω : Decisions) → Kept (δ ++ θ) ω → Kept θ ω
kept-second δ θ ω k i b m = k i b (∈-++ʳ δ m)

kept-both : (δ θ ω : Decisions) → Kept δ ω → Kept θ ω → Kept (δ ++ θ) ω
kept-both δ θ ω f g i b m with ∈-++⁻ δ m
... | inl x = f i b x
... | inr x = g i b x

kept-[] : (ω : Decisions) → Kept [] ω
kept-[] ω i b ()

------------------------------------------------------------------------
-- Two derivations whose decisions are kept by one `ω` decide nothing differently.
-- With `unique-derivation`, a derivation is known by the decisions it leaves.

module _ {Γ : Ctx} {τ : Ty} {Z Z′ : Yield Γ τ → Set} {S S′ : Natᵖ → Part τ → Yield (Γ ▸ nat ▸ τ) τ → Set} (ω : Decisions)
  (next : Supply → Supply) {inZ : (s : Supply) {y : Yield Γ τ} → Z y → Decisions} {inZ′ : (s : Supply) {y : Yield Γ τ} → Z′ y → Decisions}
  {inS : (s : Supply) {n : Natᵖ} {r : Part τ} {y : Yield (Γ ▸ nat ▸ τ) τ} → S n r y → Decisions}
  {inS′ : (s : Supply) {n : Natᵖ} {r : Part τ} {y : Yield (Γ ▸ nat ▸ τ) τ} → S′ n r y → Decisions}
  {ZZ : ∀ {y z} → Z y → Z′ z → Set} {SS : ∀ {n r n′ r′ y z} → S n r y → S′ n′ r′ z → Set}
  (sameZ : (s : Supply) {y z : Yield Γ τ} (d : Z y) (c : Z′ z) → Kept (inZ s d) ω → Kept (inZ′ s c) ω → ZZ d c)
  (sameS : (s : Supply) → ∀ {n r n′ r′ y z} (d : S n r y) (c : S′ n′ r′ z) → Kept (inS s d) ω → Kept (inS′ s c) ω → SS d c) where

  kept-sameR  : (m m′ : Natᵖ) (s : Supply) {y z : RecYield Γ τ} (d : Recursion Γ τ Z S m y) (c : Recursion Γ τ Z′ S′ m′ z)
              → Kept (choicesR next inZ inS m s d) ω → Kept (choicesR next inZ′ inS′ m′ s c) ω → SameR ZZ SS m m′ d c
  kept-sameR? : (m m′ : Natᵖ) (s : Supply) {y z : RecYield Γ τ} (d : Recursion? Γ τ Z S m y) (c : Recursion? Γ τ Z′ S′ m′ z)
              → Kept (choicesR? next inZ inS m s d) ω → Kept (choicesR? next inZ′ inS′ m′ s c) ω → SameR? ZZ SS m m′ d c
  kept-sameR? m m′ s (inl _) c       f g = tt
  kept-sameR? m m′ s (inr _) (inl _) f g = tt
  kept-sameR? m m′ s (inr d) (inr c) f g = kept-sameR m m′ s d c f g
  kept-sameR ⊥ᵖ       m′        s () c f g
  kept-sameR zeroᵖ    ⊥ᵖ        s d () f g
  kept-sameR zeroᵖ    zeroᵖ     s (_ , d , _) (_ , c , _) f g = sameZ s d c f g
  kept-sameR zeroᵖ    (sucᵖ m′) s d c f g = tt
  kept-sameR (sucᵖ m) ⊥ᵖ        s d () f g
  kept-sameR (sucᵖ m) zeroᵖ     s d c f g = tt
  kept-sameR (sucᵖ m) (sucᵖ m′) s (_ , d , _ , k , _) (_ , c , _ , l , _) f g =
      kept-sameR? m m′ (next s) d c (kept-first (choicesR? next inZ inS m (next s) d) (inS s k) ω f) (kept-first (choicesR? next inZ′ inS′ m′ (next s) c) (inS′ s l) ω g)
    , sameS s k l (kept-second (choicesR? next inZ inS m (next s) d) (inS s k) ω f) (kept-second (choicesR? next inZ′ inS′ m′ (next s) c) (inS′ s l) ω g)

kept-same  : ∀ {Γ τ e f A} (t : Tr Γ τ e f A) (ω : Decisions) {ρ θ : Env Γ} {y z : Yield Γ τ} (d : ρ ⊢ e ⇓ y) (c : θ ⊢ e ⇓ z)
           → Kept (choices t d) ω → Kept (choices t c) ω → Same e d c
kept-same? : ∀ {Γ τ e f A} (t : Tr Γ τ e f A) (ω : Decisions) {ρ θ : Env Γ} {y z : Yield Γ τ} (d : ρ ⊢ e ⇓? y) (c : θ ⊢ e ⇓? z)
           → Kept (choices? t d) ω → Kept (choices? t c) ω → Same? e d c
kept-same* : ∀ {Γ Φ as gs A} (t : Tr* Γ Φ as gs A) (ω : Decisions) {ρ θ : Env Γ} {y z : Env Γ × Env Φ} (d : ρ ⊢* as ⇓ y) (c : θ ⊢* as ⇓ z)
           → Kept (choices* t d) ω → Kept (choices* t c) ω → Same* as d c
kept-same (varᵗ x _)  ω d c f g = tt
kept-same (zeroᵗ _)   ω d c f g = tt
kept-same (sucᵗ _ t)  ω (_ , d , _) (_ , c , _) f g = kept-same? t ω d c f g
kept-same (failᵗ _)   ω () c f g
kept-same (pairᵗ _ t u _) ω (_ , d , _ , k , _) (_ , c , _ , l , _) f g =
    kept-same? t ω d c (kept-first (choices? t d) (choices? u k) ω f) (kept-first (choices? t c) (choices? u l) ω g)
  , kept-same? u ω k l (kept-second (choices? t d) (choices? u k) ω f) (kept-second (choices? t c) (choices? u l) ω g)
kept-same (choiceᵗ i _ t u _ _) ω (inl d) (inl c) f g = kept-same t ω d c (λ j b → f j b ∘ inr) (λ j b → g j b ∘ inr)
kept-same (choiceᵗ i _ t u _ _) ω (inr d) (inr c) f g = kept-same u ω d c (λ j b → f j b ∘ inr) (λ j b → g j b ∘ inr)
kept-same (choiceᵗ i _ t u _ _) ω (inl d) (inr c) f g = no-turn {ω = ω} i (f i false (inl refl)) (g i true (inl refl))
kept-same (choiceᵗ i _ t u _ _) ω (inr d) (inl c) f g = no-turn {ω = ω} i (g i false (inl refl)) (f i true (inl refl))
kept-same (bindᵗ _ t u _) ω (_ , d , _ , k , _) (_ , c , _ , l , _) f g =
    kept-same? t ω d c (kept-first (choices? t d) (choices u k) ω f) (kept-first (choices? t c) (choices u l) ω g)
  , kept-same u ω k l (kept-second (choices? t d) (choices u k) ω f) (kept-second (choices? t c) (choices u l) ω g)
kept-same (callᵗ _ ts u _) ω (_ , d , _ , k , _) (_ , c , _ , l , _) f g =
    kept-same* ts ω d c (kept-first (choices* ts d) (choices u k) ω f) (kept-first (choices* ts c) (choices u l) ω g)
  , kept-same u ω k l (kept-second (choices* ts d) (choices u k) ω f) (kept-second (choices* ts c) (choices u l) ω g)
kept-same (recᵗ next s _ _ t tz tb _ _) ω ((_ , m) , d , _ , k , _) ((_ , m′) , c , _ , l , _) f g =
    kept-same t ω d c (kept-first (choices t d) _ ω f) (kept-first (choices t c) _ ω g)
  , kept-sameR ω next (λ s → kept-same (tz s) ω) (λ s → kept-same (tb s) ω) m m′ s k l
      (kept-second (choices t d) _ ω f) (kept-second (choices t c) _ ω g)
kept-same (inᵗ _ t)   ω d c f g = kept-same t ω d c f g
kept-same? t ω (inl _) c       f g = tt
kept-same? t ω (inr _) (inl _) f g = tt
kept-same? t ω (inr d) (inr c) f g = kept-same t ω d c f g
kept-same* εᵗ        ω d c f g = tt
kept-same* (ts ▹ᵗ t) ω (_ , d , _ , k , _) (_ , c , _ , l , _) f g =
    kept-same* ts ω d c (kept-first (choices* ts d) (choices? t k) ω f) (kept-first (choices* ts c) (choices? t l) ω g)
  , kept-same? t ω k l (kept-second (choices* ts d) (choices? t k) ω f) (kept-second (choices* ts c) (choices? t l) ω g)
kept-same* (in* _ ts) ω d c f g = kept-same* ts ω d c f g
