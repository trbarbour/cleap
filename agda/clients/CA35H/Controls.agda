{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35H, closed cases, each computed by Agda. The smallest cases in which the two say something else in full: three members
-- and four members before the first solve, and five members with all pairs known. Then CA34H's wheel, a pair that turns out to be empty at
-- the very end, a refused family, and solves in parts.
module CA35H.Controls where

open import Kics.Base
open import CA13H.Language using (Var ; Atom ; _is_)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Spend using (pair ; triple)
open import CA31R.Tight using (upper-first)
open import CA32D.Controls using (four-bits)
open import CA32D.Many using (if-gaining)
open import CA32R.Controls using (between-rounds ; no-zeros)
open import CA33R.Controls using (at-once)
open import CA34H.Cliques using (four ; verdict)
open import CA34H.Controls using (wheel)
open import CA34S.Certificate
open import CA35H.Observed

private variable
  j n : Nat

-- What the certificate says that was carried along, and what the verdict says for the same ledger. No pair is known to be empty before the first solve.
both-say : Family (Block j) n → List Nat → Said n × Said n
both-say as parts = by (C.add-all parts (C.start no-zeros , 0))
  where
  N = each tuples as
  module C = Stopping if-gaining 0 joint tuples as N upper-first between-rounds
  by : C.Client × Nat → Said _ × Said _
  by (c , _) = certificate-says (C.certificate-now c) , verdict-says (verdict N (C.ledger-now c))

private
  -- The newest member is 0.
  m₀ : Var (suc n)
  m₀ = inl tt
  m₁ : Var (suc (suc n))
  m₁ = inr m₀
  m₂ : Var (suc (suc (suc n)))
  m₂ = inr m₁
  m₃ : Var (suc (suc (suc (suc n))))
  m₃ = inr m₂
  m₄ : Var (suc (suc (suc (suc (suc n)))))
  m₄ = inr m₃

-- One bit, and both its values
bit : Block 1
bit = block 1 (tt , inl tt) []

two three four-same : Σ Nat λ n → Family (Block 1) n
two       = 2 , ((tt , bit) , bit)
three     = 3 , (snd two , bit)
four-same = 4 , (snd three , bit)

-- All rows of five bits with a 1 in this place
with-one : Var 5 → Block 5
with-one k = block 5 (((((tt , m₄) , m₃) , m₂) , m₁) , m₀) ((k is true) ∷ [])

five : Family (Block 5) 5
five = ((((tt , with-one m₄) , with-one m₃) , with-one m₂) , with-one m₁) , with-one m₀

------------------------------------------------------------------------
-- 1. Where the two differ

-- With two members they don't: `Right.Two-members`.
with-two : (both-say (snd two) (at-once 0) ≡ (asks (pair m₁ m₀) , asks (pair m₁ m₀))) × (both-say (snd two) (at-once 1) ≡ (number 2 , number 2))
with-two = refl , refl

-- Three members, and no solve. The certificate begins with the two oldest, and the verdict with the newest one.
other-question : both-say (snd three) (at-once 0) ≡ (asks (pair m₂ m₁) , asks (pair m₁ m₀))
other-question = refl

-- Four members, and no solve. The certificate waits for a pair, while the verdict names all four, since nobody knows that two of them are apart.
too-early : both-say (snd four-same) (at-once 0) ≡ (asks (pair m₃ m₂) , together (four m₃ m₂ m₁ m₀))
too-early = refl

-- Five members of which any two share something. After all 10 pairs the certificate has the four oldest, and the verdict the four newest.
other-four : both-say five (at-once 10) ≡ (together (four m₄ m₃ m₂ m₁) , together (four m₃ m₂ m₁ m₀))
other-four = refl

------------------------------------------------------------------------
-- 2. Where they agree

-- CA34H's wheel. The last pair is known after 15 solves. From there on both name the same triple, and in the end the same number.
on-the-wheel : (both-say wheel (at-once 15) ≡ (asks (triple m₂ m₁ m₀) , asks (triple m₂ m₁ m₀))) × (both-say wheel (at-once 20) ≡ (number 62 , number 62))
on-the-wheel = refl , refl

-- The same solves in parts, one of them empty
in-parts : both-say wheel (3 ∷ 0 ∷ 11 ∷ 5 ∷ 1 ∷ []) ≡ (number 62 , number 62)
in-parts = refl

-- Four blocks of which any two share something, before and after the last pair
all-four : (both-say four-bits (at-once 5) ≡ (asks (pair m₃ m₂) , together (four m₃ m₂ m₁ m₀))) × (both-say four-bits (at-once 6) ≡ (together (four m₃ m₂ m₁ m₀) , together (four m₃ m₂ m₁ m₀)))
all-four = refl , refl

-- Rows of three bits: the first bit is 1, the second one is, the third one is, and the third one isn't
late : Family (Block 3) 4
late = (((tt , rows (m₀ is true)) , rows (m₀ is false)) , rows (m₁ is true)) , rows (m₂ is true)
  where
  rows : Atom 3 → Block 3
  rows c = block 3 (((tt , m₂) , m₁) , m₀) (c ∷ [])

-- The two oldest are apart, and that is what the last of the six pairs shows. Until then the verdict names four members. Afterwards the two agree, and no four are named.
late-zero : (both-say late (at-once 5) ≡ (asks (pair m₃ m₂) , together (four m₃ m₂ m₁ m₀)))
          × ((both-say late (at-once 6) ≡ (asks (triple m₂ m₁ m₀) , asks (triple m₂ m₁ m₀))) × (both-say late (at-once 8) ≡ (number 8 , number 8)))
late-zero = refl , refl , refl
