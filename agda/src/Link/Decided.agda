{-# OPTIONS --safe --cubical-compatible #-}

-- What a source derivation decides, read off a translation of its term: `choices`.
-- They lie in the region.
module Link.Decided where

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

------------------------------------------------------------------------
-- What a source derivation decides, and where

module _ {Γ : Ctx} {τ : Ty} {Z : Yield Γ τ → Set} {S : Natᵖ → Part τ → Yield (Γ ▸ nat ▸ τ) τ → Set}
  (next : Supply → Supply) (inZ : (s : Supply) {y : Yield Γ τ} → Z y → Decisions)
  (inS : (s : Supply) {n : Natᵖ} {r : Part τ} {y : Yield (Γ ▸ nat ▸ τ) τ} → S n r y → Decisions) where

  choicesR  : (m : Natᵖ) (s : Supply) {y : RecYield Γ τ} → Recursion Γ τ Z S m y → Decisions
  choicesR? : (m : Natᵖ) (s : Supply) {y : RecYield Γ τ} → Recursion? Γ τ Z S m y → Decisions
  choicesR? m s (inl _) = []
  choicesR? m s (inr k) = choicesR m s k
  choicesR ⊥ᵖ       s ()
  choicesR zeroᵖ    s (_ , d , _) = inZ s d
  choicesR (sucᵖ m) s (_ , k , _ , d , _) = choicesR? m (next s) k ++ inS s d

choices  : ∀ {Γ τ e f A} → Tr Γ τ e f A → {ρ : Env Γ} {y : Yield Γ τ} → ρ ⊢ e ⇓ y → Decisions
choices? : ∀ {Γ τ e f A} → Tr Γ τ e f A → {ρ : Env Γ} {y : Yield Γ τ} → ρ ⊢ e ⇓? y → Decisions
choices* : ∀ {Γ Φ as gs A} → Tr* Γ Φ as gs A → {ρ : Env Γ} {y : Env Γ × Env Φ} → ρ ⊢* as ⇓ y → Decisions
choices (varᵗ x _)  d = []
choices (zeroᵗ _)   d = []
choices (sucᵗ _ t)  (_ , d , _) = choices? t d
choices (failᵗ _)   ()
choices (pairᵗ _ t u _) (_ , d , _ , k , _) = choices? t d ++ choices? u k
choices (choiceᵗ i _ t u _ _) (inl d) = (i , false) ∷ choices t d
choices (choiceᵗ i _ t u _ _) (inr d) = (i , true) ∷ choices u d
choices (bindᵗ _ t u _) (_ , d , _ , k , _) = choices? t d ++ choices u k
choices (callᵗ _ ts u _) (_ , d , _ , k , _) = choices* ts d ++ choices u k
choices (recᵗ next s _ _ t tz tb _ _) ((_ , m) , d , _ , k , _) =
  choices t d ++ choicesR next (λ s → choices (tz s)) (λ s → choices (tb s)) m s k
choices (inᵗ _ t)   d = choices t d
choices? t (inl _) = []
choices? t (inr d) = choices t d
choices* εᵗ        d = []
choices* (ts ▹ᵗ t) (_ , d , _ , k , _) = choices* ts d ++ choices? t k
choices* (in* _ ts) d = choices* ts d

-- They are in the region of the translation.
Within : Region → Decisions → Set
Within A δ = (i : ID) (b : Bool) → (i , b) ∈ δ → A ∋ i

private
  within-++ : (A : Region) (δ θ : Decisions) → Within A δ → Within A θ → Within A (δ ++ θ)
  within-++ A δ θ f g i b m with ∈-++⁻ δ m
  ... | inl x = f i b x
  ... | inr x = g i b x

  none-within : (A : Region) → Within A []
  none-within A i b ()

  first-in : (A B : Region) (δ : Decisions) → Within A δ → Within (A ∪ B) δ
  first-in A B δ f i b m = inl (f i b m)

  second-in : (A B : Region) (δ : Decisions) → Within B δ → Within (A ∪ B) δ
  second-in A B δ f i b m = inr (f i b m)

  two-in : (A B : Region) (δ θ : Decisions) → Within A δ → Within B θ → Within (A ∪ B) (δ ++ θ)
  two-in A B δ θ f g = within-++ (A ∪ B) δ θ (first-in A B δ f) (second-in A B θ g)

module _ {Γ : Ctx} {τ : Ty} {Z : Yield Γ τ → Set} {S : Natᵖ → Part τ → Yield (Γ ▸ nat ▸ τ) τ → Set}
  (next : Supply → Supply) {inZ : (s : Supply) {y : Yield Γ τ} → Z y → Decisions}
  {inS : (s : Supply) {n : Natᵖ} {r : Part τ} {y : Yield (Γ ▸ nat ▸ τ) τ} → S n r y → Decisions}
  {zeros steps all : Supply → Region} (regions : Steps next zeros steps all)
  (withinZ : (s : Supply) {y : Yield Γ τ} (d : Z y) → Within (zeros s) (inZ s d))
  (withinS : (s : Supply) {n : Natᵖ} {r : Part τ} {y : Yield (Γ ▸ nat ▸ τ) τ} (d : S n r y) → Within (steps s) (inS s d)) where

  withinR  : (m : Natᵖ) (s : Supply) {y : RecYield Γ τ} (k : Recursion Γ τ Z S m y) → Within (all s) (choicesR next inZ inS m s k)
  withinR? : (m : Natᵖ) (s : Supply) {y : RecYield Γ τ} (k : Recursion? Γ τ Z S m y) → Within (all s) (choicesR? next inZ inS m s k)
  withinR? m s (inl _) i b ()
  withinR? m s (inr k) = withinR m s k
  withinR ⊥ᵖ       s ()
  withinR zeroᵖ    s (_ , d , _) i b x = Steps.zero-in regions s i (withinZ s d i b x)
  withinR (sucᵖ m) s (_ , k , _ , d , _) = within-++ (all s) (choicesR? next inZ inS m (next s) k) (inS s d)
    (λ i b x → Steps.next-in regions s i (withinR? m (next s) k i b x)) (λ i b x → Steps.step-in regions s i (withinS s d i b x))

within-region  : ∀ {Γ τ e f A} (t : Tr Γ τ e f A) {ρ : Env Γ} {y : Yield Γ τ} (d : ρ ⊢ e ⇓ y) → Within A (choices t d)
within-region? : ∀ {Γ τ e f A} (t : Tr Γ τ e f A) {ρ : Env Γ} {y : Yield Γ τ} (d : ρ ⊢ e ⇓? y) → Within A (choices? t d)
within-region* : ∀ {Γ Φ as gs A} (t : Tr* Γ Φ as gs A) {ρ : Env Γ} {y : Env Γ × Env Φ} (d : ρ ⊢* as ⇓ y) → Within A (choices* t d)
within-region (varᵗ x _)  d = none-within nowhere
within-region (zeroᵗ _)   d = none-within nowhere
within-region (sucᵗ _ t)  (_ , d , _) = within-region? t d
within-region (failᵗ _)   ()
within-region (pairᵗ {A = A} {B} _ t u _) (_ , d , _ , k , _) = two-in A B (choices? t d) (choices? u k) (within-region? t d) (within-region? u k)
within-region (choiceᵗ {A = A} {B} i _ t u _ _) (inl d) j b (inl e) = inl (cong fst (sym e))
within-region (choiceᵗ {A = A} {B} i _ t u _ _) (inl d) j b (inr x) = inr (inl (within-region t d j b x))
within-region (choiceᵗ {A = A} {B} i _ t u _ _) (inr d) j b (inl e) = inl (cong fst (sym e))
within-region (choiceᵗ {A = A} {B} i _ t u _ _) (inr d) j b (inr x) = inr (inr (within-region u d j b x))
within-region (bindᵗ {A = A} {B} _ t u _) (_ , d , _ , k , _) = two-in A B (choices? t d) (choices u k) (within-region? t d) (within-region u k)
within-region (callᵗ {A = A} {B} _ ts u _) (_ , d , _ , k , _) = two-in A B (choices* ts d) (choices u k) (within-region* ts d) (within-region u k)
within-region (recᵗ {A = A} {all = all} next s _ _ t tz tb regions _) ((_ , m) , d , _ , k , _) =
  two-in A (all s) (choices t d) _ (within-region t d)
    (withinR next regions (λ s → within-region (tz s)) (λ s → within-region (tb s)) m s k)
within-region (inᵗ g t)   d i b x = g i (within-region t d i b x)
within-region? {A = A} t (inl _) = none-within A
within-region? t (inr d) = within-region t d
within-region* εᵗ        d = none-within nowhere
within-region* (_▹ᵗ_ {A = A} {B} ts t) (_ , d , _ , k , _) = two-in A B (choices* ts d) (choices? t k) (within-region* ts d) (within-region? t k)
within-region* (in* g ts) d i b x = g i (within-region* ts d i b x)
