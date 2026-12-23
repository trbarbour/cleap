{-# OPTIONS --safe --cubical-compatible #-}

-- The one use of the premises on regions: a source derivation decides no identity
-- both ways.
module Link.OneWay where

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
-- No identity is decided both ways. This is what the premises on regions are
-- for, and nothing else in the proofs uses them.
OneWay : Decisions → Set
OneWay δ = (i : ID) (b c : Bool) → (i , b) ∈ δ → (i , c) ∈ δ → b ≡ c

private
  one-way-++ : (A B : Region) (δ θ : Decisions) → Apart A B → Within A δ → Within B θ → OneWay δ → OneWay θ → OneWay (δ ++ θ)
  one-way-++ A B δ θ apart f g one two i b c x y with ∈-++⁻ δ x | ∈-++⁻ δ y
  ... | inl u | inl v = one i b c u v
  ... | inr u | inr v = two i b c u v
  ... | inl u | inr v = ⊥-elim (apart i (f i b u) (g i c v))
  ... | inr u | inl v = ⊥-elim (apart i (f i c v) (g i b u))

  one-way-∷ : (A : Region) (i : ID) (b : Bool) (δ : Decisions) → Apart (at i) A → Within A δ → OneWay δ → OneWay ((i , b) ∷ δ)
  one-way-∷ A i b δ apart f one j c d (inl e) (inl h) = cong snd (trans (sym e) h)
  one-way-∷ A i b δ apart f one j c d (inl e) (inr y) = ⊥-elim (apart j (cong fst (sym e)) (f j d y))
  one-way-∷ A i b δ apart f one j c d (inr x) (inl h) = ⊥-elim (apart j (cong fst (sym h)) (f j c x))
  one-way-∷ A i b δ apart f one j c d (inr x) (inr y) = one j c d x y

  one-way-[] : OneWay []
  one-way-[] i b c ()

module _ {Γ : Ctx} {τ : Ty} {Z : Yield Γ τ → Set} {S : Natᵖ → Part τ → Yield (Γ ▸ nat ▸ τ) τ → Set}
  (next : Supply → Supply) {inZ : (s : Supply) {y : Yield Γ τ} → Z y → Decisions}
  {inS : (s : Supply) {n : Natᵖ} {r : Part τ} {y : Yield (Γ ▸ nat ▸ τ) τ} → S n r y → Decisions}
  {zeros steps all : Supply → Region} (regions : Steps next zeros steps all)
  (withinZ : (s : Supply) {y : Yield Γ τ} (d : Z y) → Within (zeros s) (inZ s d))
  (withinS : (s : Supply) {n : Natᵖ} {r : Part τ} {y : Yield (Γ ▸ nat ▸ τ) τ} (d : S n r y) → Within (steps s) (inS s d))
  (oneZ : (s : Supply) {y : Yield Γ τ} (d : Z y) → OneWay (inZ s d))
  (oneS : (s : Supply) {n : Natᵖ} {r : Part τ} {y : Yield (Γ ▸ nat ▸ τ) τ} (d : S n r y) → OneWay (inS s d)) where

  one-wayR  : (m : Natᵖ) (s : Supply) {y : RecYield Γ τ} (k : Recursion Γ τ Z S m y) → OneWay (choicesR next inZ inS m s k)
  one-wayR? : (m : Natᵖ) (s : Supply) {y : RecYield Γ τ} (k : Recursion? Γ τ Z S m y) → OneWay (choicesR? next inZ inS m s k)
  one-wayR? m s (inl _) = one-way-[]
  one-wayR? m s (inr k) = one-wayR m s k
  one-wayR ⊥ᵖ       s ()
  one-wayR zeroᵖ    s (_ , d , _) = oneZ s d
  one-wayR (sucᵖ m) s (_ , k , _ , d , _) = one-way-++ (all (next s)) (steps s) (choicesR? next inZ inS m (next s) k) (inS s d)
    (Steps.fresh regions s) (withinR? next regions withinZ withinS m (next s) k) (withinS s d) (one-wayR? m (next s) k) (oneS s d)

one-way  : ∀ {Γ τ e f A} (t : Tr Γ τ e f A) {ρ : Env Γ} {y : Yield Γ τ} (d : ρ ⊢ e ⇓ y) → OneWay (choices t d)
one-way? : ∀ {Γ τ e f A} (t : Tr Γ τ e f A) {ρ : Env Γ} {y : Yield Γ τ} (d : ρ ⊢ e ⇓? y) → OneWay (choices? t d)
one-way* : ∀ {Γ Φ as gs A} (t : Tr* Γ Φ as gs A) {ρ : Env Γ} {y : Env Γ × Env Φ} (d : ρ ⊢* as ⇓ y) → OneWay (choices* t d)
one-way (varᵗ x _)  d = one-way-[]
one-way (zeroᵗ _)   d = one-way-[]
one-way (sucᵗ _ t)  (_ , d , _) = one-way? t d
one-way (failᵗ _)   ()
one-way (pairᵗ {A = A} {B} _ t u apart) (_ , d , _ , k , _) =
  one-way-++ A B (choices? t d) (choices? u k) apart (within-region? t d) (within-region? u k) (one-way? t d) (one-way? u k)
one-way (choiceᵗ {A = A} i _ t u apart _) (inl d) = one-way-∷ A i false (choices t d) apart (within-region t d) (one-way t d)
one-way (choiceᵗ {B = B} i _ t u _ apart) (inr d) = one-way-∷ B i true (choices u d) apart (within-region u d) (one-way u d)
one-way (bindᵗ {A = A} {B} _ t u apart) (_ , d , _ , k , _) =
  one-way-++ A B (choices? t d) (choices u k) apart (within-region? t d) (within-region u k) (one-way? t d) (one-way u k)
one-way (callᵗ {A = A} {B} _ ts u apart) (_ , d , _ , k , _) =
  one-way-++ A B (choices* ts d) (choices u k) apart (within-region* ts d) (within-region u k) (one-way* ts d) (one-way u k)
one-way (recᵗ {A = A} {all = all} next s _ _ t tz tb regions apart) ((_ , m) , d , _ , k , _) =
  one-way-++ A (all s) (choices t d) _ apart (within-region t d)
    (withinR next regions (λ s → within-region (tz s)) (λ s → within-region (tb s)) m s k) (one-way t d)
    (one-wayR next regions (λ s → within-region (tz s)) (λ s → within-region (tb s)) (λ s → one-way (tz s)) (λ s → one-way (tb s)) m s k)
one-way (inᵗ _ t)   d = one-way t d
one-way? t (inl _) = one-way-[]
one-way? t (inr d) = one-way t d
one-way* εᵗ        d = one-way-[]
one-way* (_▹ᵗ_ {A = A} {B} {apart} ts t) (_ , d , _ , k , _) =
  one-way-++ A B (choices* ts d) (choices? t k) apart (within-region* ts d) (within-region? t k) (one-way* ts d) (one-way? t k)
one-way* (in* _ ts) d = one-way* ts d
