{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15B, what comes after a path: a further condition on a bit that it didn't read,
-- more program, and a second source of the same rows, with a label and without.
module CA15B.Later where

open import Kics.Base
open import Kics.Bag
open import CA15B.Program
open import CA15B.Regions

private variable
  A B : Set

------------------------------------------------------------------------
-- A condition `bit i is b`, added to a region

Within : (n : Nat) → Maybe (Partial n) → Bits n → Set
Within n nothing  ρ = ⊥
Within n (just σ) ρ = Extends n σ ρ

narrow  : (n : Nat) → Var n → Bool → Partial n → Maybe (Partial n)
narrowC : Maybe Bool → (n : Nat) → Var n → Bool → Partial n → Maybe (Partial n)
narrow n i b σ = narrowC (known n i σ) n i b σ
narrowC nothing      n i b     σ = just (put n i b σ)
narrowC (just false) n i false σ = just σ
narrowC (just false) n i true  σ = nothing
narrowC (just true)  n i false σ = nothing
narrowC (just true)  n i true  σ = just σ

private
  -- Two propositions that imply each other
  logical : {P Q : Set} → ((p q : P) → p ≡ q) → ((p q : Q) → p ≡ q) → (P → Q) → (Q → P) → P ≅ Q
  logical u w f g = iso f g (λ p → u _ p) (λ q → w _ q)

  false≢true : false ≡ true → ⊥
  false≢true ()

put-extends : (n : Nat) (σ : Partial n) (ρ : Bits n) (i : Var n) (b : Bool) → known n i σ ≡ nothing → Extends n (put n i b σ) ρ → Extends n σ ρ
put-extends n σ ρ i false e p = from (split n σ ρ i e) (inl p)
put-extends n σ ρ i true  e p = from (split n σ ρ i e) (inr p)

extends-put : (n : Nat) (σ : Partial n) (ρ : Bits n) (i : Var n) (b : Bool) → Extends n σ ρ → at n i ρ ≡ b → Extends n (put n i b σ) ρ
extends-put (suc n) (m , σ) (c , ρ) (inl _) b (_ , p) h = sym h , p
extends-put (suc n) (m , σ) (c , ρ) (inr i) b (k , p) h = k , extends-put n σ ρ i b p h

-- The rows that satisfy the condition too, and no others
narrowed : (n : Nat) (i : Var n) (b : Bool) (σ : Partial n) (ρ : Bits n) → Extends n σ ρ × (at n i ρ ≡ b) ≅ Within n (narrow n i b σ) ρ
narrowed n i b σ ρ = go (known n i σ) b refl
  where
  start : (b : Bool) (p q : Extends n σ ρ × (at n i ρ ≡ b)) → p ≡ q
  start b (p , e) (q , f) = pair (extends-unique n σ ρ p q) (unique _≟ᵇ_ e f)
  same : (b : Bool) → known n i σ ≡ just b → Extends n σ ρ × (at n i ρ ≡ b) ≅ Extends n σ ρ
  same b e = logical (start b) (extends-unique n σ ρ) fst (λ p → p , agrees n σ ρ i e p)
  go : (m : Maybe Bool) (b : Bool) → known n i σ ≡ m → Extends n σ ρ × (at n i ρ ≡ b) ≅ Within n (narrowC m n i b σ) ρ
  go nothing      b     e = logical (start b) (extends-unique n _ ρ) (λ { (p , h) → extends-put n σ ρ i b p h })
    (λ p → put-extends n σ ρ i b e p , put-at n σ ρ i b p)
  go (just false) false e = same false e
  go (just false) true  e = logical (start true) (λ ()) (λ { (p , h) → false≢true (trans (sym (agrees n σ ρ i e p)) h) }) (λ ())
  go (just true)  false e = logical (start false) (λ ()) (λ { (p , h) → false≢true (trans (sym h) (agrees n σ ρ i e p)) }) (λ ())
  go (just true)  true  e = same true e

------------------------------------------------------------------------
-- Choosing `false` at once for every bit that wasn't read

settle : (n : Nat) → Partial n → Bits n
settle zero    _             = tt
settle (suc n) (nothing , σ) = false , settle n σ
settle (suc n) (just b , σ)  = b , settle n σ

-- The chosen row is in the region, so no region is empty.
settled : (n : Nat) (σ : Partial n) → Extends n σ (settle n σ)
settled zero    _             = tt
settled (suc n) (nothing , σ) = tt , settled n σ
settled (suc n) (just b , σ)  = refl , settled n σ

settle-false : (n : Nat) (σ : Partial n) (i : Var n) → known n i σ ≡ nothing → at n i (settle n σ) ≡ false
settle-false (suc n) (.nothing , σ) (inl _) refl = refl
settle-false (suc n) (nothing , σ)  (inr i) e    = settle-false n σ i e
settle-false (suc n) (just _ , σ)   (inr i) e    = settle-false n σ i e

-- For every bit that a path didn't read, the condition `true` has a row in the region and
-- refuses the chosen one.
too-early : (n : Nat) (σ : Partial n) (i : Var n) → known n i σ ≡ nothing
          → (at n i (settle n σ) ≡ true → ⊥) × Σ (Bits n) λ ρ → Extends n σ ρ × (at n i ρ ≡ true)
too-early n σ i e = (λ h → false≢true (trans (sym (settle-false n σ i e)) h)) ,
  settle n (put n i true σ) , put-extends n σ _ i true e (settled n (put n i true σ)) , put-at n σ _ i true (settled n (put n i true σ))

------------------------------------------------------------------------
-- More program after an answer

-- Under a row of the path's region, the whole does what the rest does. The rest starts
-- from the bits that the path read: `follows n g τ (k a)` divides the same region again.
carried : (n f : Nat) (σ : Partial n) (t : Lazy n A) (k : A → Lazy n B) (τ : Partial n) (a : A) → (τ , answer a) ∈ paths n f σ t
        → (ρ : Bits n) → Extends n τ ρ → run n (t then k) ρ ≡ run n (k a) ρ
carried n f σ t k τ a m ρ p = trans (run-then n t k ρ) (cong (λ r → after r λ a → run n (k a) ρ) (fst (right n ρ f σ t _ m p)))

------------------------------------------------------------------------
-- Two programs for the same bits, as alternatives. The choice between them is a bit of
-- its own, the label, which comes first and which no program reads.

up : {n : Nat} → Lazy n A → Lazy (suc n) A
up (leaf a)     = leaf a
up dead         = dead
up (read i l r) = read (inr i) (up l) (up r)

run-up : (n : Nat) (t : Lazy n A) (b : Bool) (ρ : Bits n) → run (suc n) (up t) (b , ρ) ≡ run n t ρ
run-up n (leaf a)     b ρ = refl
run-up n dead         b ρ = refl
run-up n (read i l r) b ρ with at n i ρ
... | false = run-up n l b ρ
... | true  = run-up n r b ρ

either : {n : Nat} → Lazy n A → Lazy n A → Lazy (suc n) A
either t u = read (inl tt) (up t) (up u)

-- A path keeps what it knew.
kept  : (n f : Nat) (σ : Partial n) (t : Lazy n A) (e : Path n A) → e ∈ paths n f σ t
      → (i : Var n) {c : Bool} → known n i σ ≡ just c → known n i (fst e) ≡ just c
keptC : (m : Maybe Bool) (n f : Nat) (σ : Partial n) (j : Var n) (l r : Lazy n A) (e : Path n A) → known n j σ ≡ m → e ∈ pathsC m n f σ j l r
      → (i : Var n) {c : Bool} → known n i σ ≡ just c → known n i (fst e) ≡ just c
known-still : (n : Nat) (σ : Partial n) (j : Var n) (b : Bool) → known n j σ ≡ nothing
            → (i : Var n) {c : Bool} → known n i σ ≡ just c → known n i (put n j b σ) ≡ just c
known-still (suc n) (m , σ) (inl _) b e (inl _) h = ⊥-elim (nothing≢just (trans (sym e) h))
  where
  nothing≢just : {c : Bool} → nothing ≡ just c → ⊥
  nothing≢just ()
known-still (suc n) (m , σ) (inl _) b e (inr i) h = h
known-still (suc n) (m , σ) (inr j) b e (inl _) h = h
known-still (suc n) (m , σ) (inr j) b e (inr i) h = known-still n σ j b e i h
kept n f σ (leaf a)     _ (inl refl) i h = h
kept n f σ dead         _ (inl refl) i h = h
kept n f σ (read j l r) e m          i h = keptC (known n j σ) n f σ j l r e refl m i h
keptC (just false) n f       σ j l r e k m          i h = kept n f σ l e m i h
keptC (just true)  n f       σ j l r e k m          i h = kept n f σ r e m i h
keptC nothing      n zero    σ j l r _ k (inl refl) i h = h
keptC nothing      n (suc f) σ j l r e k m          i h with ∈-++⁻ (paths n f (put n j false σ) l) m
... | inl p = kept n f _ l e p i (known-still n σ j false k i h)
... | inr p = kept n f _ r e p i (known-still n σ j true  k i h)

-- With the label in the row, `one-path` says that no two paths share a row. Without it,
-- every row is in the regions of two: of one path for each value of the label.
Forgotten : (n : Nat) → Bits n → List (Path (suc n) A) → Set
Forgotten {A} n ρ ps = Σ (Path (suc n) A) λ e → (e ∈ ps) × Extends n (snd (fst e)) ρ

twice : (n f : Nat) (t u : Lazy n A) (ρ : Bits n) → Forgotten n ρ (paths (suc n) (suc f) (none (suc n)) (either t u)) ≅ Bool
twice {A} n f t u ρ = Σ≅ (λ e → ∈-++ ls ×-with e) ∘≅ apart ∘≅ (side false t ⊎≅ side true u) ∘≅
  iso (λ { (inl _) → false ; (inr _) → true }) (λ { false → inl tt ; true → inr tt })
      (λ { (inl _) → refl ; (inr _) → refl }) (λ { false → refl ; true → refl })
  where
  ls rs : List (Path (suc n) A)
  ls = paths (suc n) f (just false , none n) (up t)
  rs = paths (suc n) f (just true  , none n) (up u)
  _×-with_ : {P Q : Set} → P ≅ Q → (e : Path (suc n) A) → P × Extends n (snd (fst e)) ρ ≅ Q × Extends n (snd (fst e)) ρ
  p ×-with e = ×≅ p id≅
  apart : (Σ (Path (suc n) A) λ e → ((e ∈ ls) ⊎ (e ∈ rs)) × Extends n (snd (fst e)) ρ) ≅ Forgotten n ρ ls ⊎ Forgotten n ρ rs
  apart = iso (λ { (e , inl m , p) → inl (e , m , p) ; (e , inr m , p) → inr (e , m , p) })
    (λ { (inl (e , m , p)) → e , inl m , p ; (inr (e , m , p)) → e , inr m , p })
    (λ { (e , inl m , p) → refl ; (e , inr m , p) → refl }) (λ { (inl _) → refl ; (inr _) → refl })
  -- On one side the label is known, so it adds nothing to the region.
  side : (b : Bool) (v : Lazy n A) → Forgotten n ρ (paths (suc n) f (just b , none n) (up v)) ≅ ⊤
  side b v = Σ≅ (λ e → iso
      (λ { (m , p) → m , with-label (fst e) (kept (suc n) f _ (up v) e m (inl tt) refl) , p })
      (λ { (m , _ , p) → m , p }) (λ _ → refl)
      (λ { (m , h , p) → cong (λ h → m , h , p) (Has-unique (fst (fst e)) b _ h) }))
    ∘≅ back (follows (suc n) f (just b , none n) (up v) (b , ρ))
    ∘≅ iso (λ _ → tt) (λ _ → refl , extends-none n ρ) (λ p → extends-unique (suc n) (just b , none n) (b , ρ) _ p) (λ _ → refl)
    where
    with-label : (σ : Partial (suc n)) → fst σ ≡ just b → Has (fst σ) b
    with-label σ e = subst (λ m → Has m b) (sym e) refl
