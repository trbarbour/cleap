{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15B, the fragment, and what a program does under a whole row of bits. Nothing
-- here knows a search, an identity of a choice or fuel.
module CA15B.Program where

open import Kics.Base

private variable
  A B : Set

------------------------------------------------------------------------
-- The context: `n` bits. A row gives every one of them a value.

Bits : Nat → Set
Bits zero    = ⊤
Bits (suc n) = Bool × Bits n

Var : Nat → Set
Var zero    = ⊥
Var (suc n) = ⊤ ⊎ Var n

at : (n : Nat) → Var n → Bits n → Bool
at (suc n) (inl _) (b , ρ) = b
at (suc n) (inr i) (b , ρ) = at n i ρ

------------------------------------------------------------------------
-- Programs. `read i l r` goes on with `l` if bit `i` is `false`, and with `r` if it is
-- `true`. A bit may be read again further down, and some may never be read.

data Lazy (n : Nat) (A : Set) : Set where
  leaf : A → Lazy n A
  dead : Lazy n A
  read : Var n → Lazy n A → Lazy n A → Lazy n A

if : Bool → A → A → A
if false l r = l
if true  l r = r

-- The meaning: the result under a whole row, or none
run : (n : Nat) → Lazy n A → Bits n → Maybe A
run n (leaf a)     ρ = just a
run n dead         ρ = nothing
run n (read i l r) ρ = if (at n i ρ) (run n l ρ) (run n r ρ)

-- To go on with the result. The rest may read the same bits, or others.
infixl 1 _then_
_then_ : {n : Nat} → Lazy n A → (A → Lazy n B) → Lazy n B
leaf a     then k = k a
dead       then k = dead
read i l r then k = read i (l then k) (r then k)

after : Maybe A → (A → Maybe B) → Maybe B
after nothing  k = nothing
after (just a) k = k a

run-then : (n : Nat) (t : Lazy n A) (k : A → Lazy n B) (ρ : Bits n)
         → run n (t then k) ρ ≡ after (run n t ρ) (λ a → run n (k a) ρ)
run-then n (leaf a)     k ρ = refl
run-then n dead         k ρ = refl
run-then n (read i l r) k ρ with at n i ρ
... | false = run-then n l k ρ
... | true  = run-then n r k ρ

------------------------------------------------------------------------
-- Partial assignments. Each bit has one value or none, so two opposite values for one
-- bit can't be written down.

Partial : Nat → Set
Partial zero    = ⊤
Partial (suc n) = Maybe Bool × Partial n

known : (n : Nat) → Var n → Partial n → Maybe Bool
known (suc n) (inl _) (m , σ) = m
known (suc n) (inr i) (m , σ) = known n i σ

put : (n : Nat) → Var n → Bool → Partial n → Partial n
put (suc n) (inl _) b (m , σ) = just b , σ
put (suc n) (inr i) b (m , σ) = m , put n i b σ

none : (n : Nat) → Partial n
none zero    = tt
none (suc n) = nothing , none n

-- `ρ` extends `σ`: it has every value that `σ` has. The rows that extend `σ` are its region.
Has : Maybe Bool → Bool → Set
Has nothing  b = ⊤
Has (just c) b = c ≡ b

Extends : (n : Nat) → Partial n → Bits n → Set
Extends zero    _       _       = ⊤
Extends (suc n) (m , σ) (b , ρ) = Has m b × Extends n σ ρ

extends-none : (n : Nat) (ρ : Bits n) → Extends n (none n) ρ
extends-none zero    ρ       = tt
extends-none (suc n) (b , ρ) = tt , extends-none n ρ

-- What a run under `ρ` reads, on top of what `σ` has already
reads : (n : Nat) → Lazy n A → Bits n → Partial n → Partial n
reads n (leaf a)     ρ σ = σ
reads n dead         ρ σ = σ
reads n (read i l r) ρ σ = if (at n i ρ) (reads n l ρ (put n i false σ)) (reads n r ρ (put n i true σ))
