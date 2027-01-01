{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38G, names for choices of blocks. A choice is written as a list of bits, one for each block of the family, in the order of the family. So a choice
-- says which blocks were taken, whatever block a solve has made of them, and two blocks that are equal are still two.
module CA38G.Labels where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import CA13D.Arithmetic using (choose)

Choice : Set
Choice = List Bool

-- Is the block with this number in the choice?
at : Nat → Choice → Bool
at i       []       = false
at zero    (b ∷ bs) = b
at (suc i) (b ∷ bs) = at i bs

-- The blocks of both choices
both : Choice → Choice → Choice
both []       q        = q
both (b ∷ p)  []       = b ∷ p
both (b ∷ p)  (c ∷ q)  = (b || c) ∷ both p q

-- One block alone
only : Nat → Choice
only zero    = true ∷ []
only (suc k) = false ∷ only k

with-nothing : (b : Bool) → b ≡ (b || false)
with-nothing true  = refl
with-nothing false = refl

at-both : (i : Nat) (p q : Choice) → at i (both p q) ≡ (at i p || at i q)
at-both i       []      q       = refl
at-both i       (b ∷ p) []      = with-nothing (at i (b ∷ p))
at-both zero    (b ∷ p) (c ∷ q) = refl
at-both (suc i) (b ∷ p) (c ∷ q) = at-both i p q

at-only : (k : Nat) → at k (only k) ≡ true
at-only zero    = refl
at-only (suc k) = at-only k

only-one : (i k : Nat) → (i ≡ k → ⊥) → at i (only k) ≡ false
only-one zero    zero    n = ⊥-elim (n refl)
only-one zero    (suc k) n = refl
only-one (suc i) zero    n = refl
only-one (suc i) (suc k) n = only-one i k λ e → n (cong suc e)

same-number? : (a b : Nat) → (a ≡ b) ⊎ (a ≡ b → ⊥)
same-number? zero    zero    = inl refl
same-number? zero    (suc b) = inr λ ()
same-number? (suc a) zero    = inr λ ()
same-number? (suc a) (suc b) with same-number? a b
... | inl e = inl (cong suc e)
... | inr n = inr λ e → n (cong (λ { zero → zero ; (suc k) → k }) e)

-- Two choices that differ in some block. This is more than two lists that differ: false at the end of a list says nothing.
Differ : Choice → Choice → Set
Differ p q = Σ Nat λ i → ((at i p ≡ true) × (at i q ≡ false)) ⊎ ((at i p ≡ false) × (at i q ≡ true))

private
  true≢false : true ≡ false → ⊥
  true≢false ()

differ-not-equal : (p q : Choice) → Differ p q → p ≡ q → ⊥
differ-not-equal p q (i , inl (a , b)) refl = true≢false (trans (sym a) b)
differ-not-equal p q (i , inr (a , b)) refl = true≢false (trans (sym b) a)

-- A tag for one member of a union: the choice, and its own block, which no other member of that union has. Only the proof uses the own block.
record Tag : Set where
  constructor tag
  field
    own  : Nat
    made : Choice
open Tag public

single : Nat → Tag
single k = tag k (only k)

-- The first member with another one: the other one's own block is the one to know it by.
join-tags : Tag → Tag → Tag
join-tags p q = tag (own q) (both (made p) (made q))
