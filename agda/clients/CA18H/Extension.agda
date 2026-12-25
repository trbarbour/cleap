{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18H: what it is for a fresh unknown to be free. CA15C's `Space` says that
-- forgetting what `add` added gives the old valuation back. For counting, `add` must
-- also reach every child of a valuation, and reach it from one element.
open import CA15C.Signature using (Space)

module CA18H.Extension (S : Space) where

open import Kics.Base
open import Kics.Bag using (Discrete; _≅_; iso; unique; sym; trans; cong; subst)
open Space S

------------------------------------------------------------------------
-- 1. The children of a valuation

-- A row one longer, with a witness that it restricts to `ρ`. The row is what is counted.
Child : (Γ : Cxt) → Val Γ → Set
Child Γ ρ = Σ (Val (Γ ▹)) λ ω → restrict Γ ω ≡ ρ

child : (Γ : Cxt) (ρ : Val Γ) → Elem → Child Γ ρ
child Γ ρ a = add Γ ρ a , restrict-add Γ ρ a

-- Children are compared as rows. Two witnesses for one row do not make two children.
SameRow : {Γ : Cxt} {ρ : Val Γ} → Child Γ ρ → Child Γ ρ → Set
SameRow c d = fst c ≡ fst d

------------------------------------------------------------------------
-- 2. The condition: over each parent, `child` is an equivalence of the elements with the
-- children. Both inverse laws are explicit equations, on elements and on rows.

record Free : Set where
  field
    value       : (Γ : Cxt) (ρ : Val Γ) → Child Γ ρ → Elem
    value-row   : (Γ : Cxt) (ρ : Val Γ) (c d : Child Γ ρ) → SameRow c d → value Γ ρ c ≡ value Γ ρ d
    value-child : (Γ : Cxt) (ρ : Val Γ) (a : Elem) → value Γ ρ (child Γ ρ a) ≡ a
    child-value : (Γ : Cxt) (ρ : Val Γ) (c : Child Γ ρ) → SameRow (child Γ ρ (value Γ ρ c)) c

-- The same without witnesses: the newest entry can be read, and a row is its restriction
-- extended by its newest entry. This is the form that an instance supplies.
record Read : Set where
  field
    newest     : (Γ : Cxt) → Val (Γ ▹) → Elem
    newest-add : (Γ : Cxt) (ρ : Val Γ) (a : Elem) → newest Γ (add Γ ρ a) ≡ a
    rebuilt    : (Γ : Cxt) (ω : Val (Γ ▹)) → add Γ (restrict Γ ω) (newest Γ ω) ≡ ω

read-free : Read → Free
read-free R = record
  { value = λ Γ ρ c → newest Γ (fst c)
  ; value-row = λ Γ ρ c d e → cong (newest Γ) e
  ; value-child = newest-add
  ; child-value = λ { Γ _ (ω , refl) → rebuilt Γ ω } }
  where open Read R

free-read : Free → Read
free-read F = record
  { newest = λ Γ ω → value Γ (restrict Γ ω) (ω , refl)
  ; newest-add = λ Γ ρ a → trans (moved Γ ρ (add Γ ρ a) (restrict-add Γ ρ a)) (value-child Γ ρ a)
  ; rebuilt = λ Γ ω → child-value Γ (restrict Γ ω) (ω , refl) }
  where
  open Free F
  moved : (Γ : Cxt) (ρ : Val Γ) (ω : Val (Γ ▹)) (e : restrict Γ ω ≡ ρ) → value Γ (restrict Γ ω) (ω , refl) ≡ value Γ ρ (ω , e)
  moved Γ _ ω refl = refl

-- Where valuations can be compared, the witness is unique, so the equivalence is one of
-- the pairs themselves. This is the only step that needs a fact about witnesses.
free-pairs : Free → (Γ : Cxt) → Discrete (Val Γ) → (ρ : Val Γ) → Elem ≅ Child Γ ρ
free-pairs F Γ same ρ = iso (child Γ ρ) (value Γ ρ) (value-child Γ ρ) λ c → pair (child-value Γ ρ c)
  where
  open Free F
  pair : {c d : Child Γ ρ} → SameRow c d → c ≡ d
  pair {ω , e} {_ , f} refl = cong (ω ,_) (unique same e f)

------------------------------------------------------------------------
-- 3. A constraint keeps the children that satisfy it. Through `child` these are the
-- elements whose row satisfies it, and which elements those are can vary with the parent.

module _ (F : Free) (Γ : Cxt) (Q : Val (Γ ▹) → Set) (ρ : Val Γ) where
  open Free F

  Allowed : Set
  Allowed = Σ Elem λ a → Q (add Γ ρ a)

  Kept : Set
  Kept = Σ (Child Γ ρ) λ c → Q (fst c)

  kept : Allowed → Kept
  kept (a , q) = child Γ ρ a , q

  allowed : Kept → Allowed
  allowed (c , q) = value Γ ρ c , subst Q (sym (child-value Γ ρ c)) q

  -- On elements and on rows. The proofs of `Q` are not compared.
  allowed-kept : (p : Allowed) → fst (allowed (kept p)) ≡ fst p
  allowed-kept (a , _) = value-child Γ ρ a

  kept-allowed : (k : Kept) → SameRow (fst (kept (allowed k))) (fst k)
  kept-allowed (c , _) = child-value Γ ρ c
