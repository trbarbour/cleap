{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34S, closed cases with numbers written by hand: a wheel, for which there are no three classes, planes, four blocks
-- that share something, and what is still to be done after some solves.

module CA34S.Controls where

open import Kics.Base
open import CA13H.Language using (Var)
open import CA15C.Finite using (size)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Controls using (by-table)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31D.Controls using (even-sum ; odd-sum)
open import CA31R.Tight using (upper-first)
open import CA32D.Controls using (four-bits)
open import CA32D.Many using (if-gaining)
open import CA32R.Controls using (between-rounds ; no-zeros)
open import CA33D.Controls using (known-with ; planes)
open import CA33F.Tail using (Asked ; question)
open import CA33R.Controls using (everything ; one-lacks ; at-once ; module Run)
open import CA34H.Cliques using (Four ; four)
open import CA34H.Controls using (wheel)
open import CA34S.Certificate
open import CA34S.Right using (pays)

private variable
  j n : Nat

-- What is said in a control: the number, or the four members, or how many pairs or triples there are to go
data Said (n : Nat) : Set where
  number        : Nat → Said n
  four-of-them  : Four n → Said n
  pairs-to-go   : Nat → Said n
  triples-to-go : Nat → Said n

says : Certificate n → Said n
says (counted u)          = number u
says (refused f)          = four-of-them f
says c@(pairing _ _ _ _)  = pairs-to-go (size (asks-for c))
says c@(adding _ _ _ _)   = triples-to-go (size (asks-for c))

-- What the certificate claims
claimed : Said n → Maybe Nat
claimed (number u) = just u
claimed _          = nothing

-- No pair is known to be empty before the first solve. The limits and the solves that are left
module Now (as : Family (Block j) n) (parts : List Nat) where
  private
    N = each tuples as
    module C = Stopping if-gaining 0 joint tuples as N upper-first between-rounds

  now : (Limits × Nat) × Said n
  now = by (C.add-all parts (C.start no-zeros , 0))
    where
    by : C.Client × Nat → (Limits × Nat) × Said n
    by (c , left) = (C.best c , left) , says (C.certificate-now c)

  -- How many of the questions that were paid are pairs, and how many are triples
  paid-for : Nat × Nat
  paid-for = count (pays joint tuples as N if-gaining 0 upper-first between-rounds no-zeros parts)
    where
    count : List (Asked n) → Nat × Nat
    more : Question n → Nat × Nat → Nat × Nat
    count []       = 0 , 0
    count (q ∷ qs) = more (question q) (count qs)
    more (pair _ _)     (p , t) = suc p , t
    more (triple _ _ _) (p , t) = p , suc t

open Now public

private
  p₁ p₂ p₃ p₄ : Var 4
  p₄ = inl tt
  p₃ = inr (inl tt)
  p₂ = inr (inr (inl tt))
  p₁ = inr (inr (inr (inl tt)))

------------------------------------------------------------------------
-- 1. CA34H's wheel of five blocks and a hub. It has no three classes, so CA33R's certificate can't be used. It takes all 15
-- pairs, and then 5 of the 20 triples: 5 pairs turn out to be empty.

six-in-a-wheel : (by-table wheel ≡ 62) × ((now wheel (at-once 35) ≡ ((from-to 62 62 , 15) , number 62)) × (paid-for wheel (at-once 35) ≡ (15 , 5)))
six-in-a-wheel = refl , refl , refl

-- A solve less than all pairs, then the last pair, and a solve less than all. While a pair is open no triple is named.
on-the-way : (now wheel (at-once 14) ≡ ((from-to 40 72 , 0) , pairs-to-go 15)) × ((now wheel (at-once 15) ≡ ((from-to 52 72 , 0) , triples-to-go 5)) × (now wheel (at-once 19) ≡ ((from-to 60 64 , 0) , triples-to-go 4)))
on-the-way = refl , refl , refl

-- The same solves in parts, with an empty part
in-parts : (now wheel (3 ∷ 0 ∷ 11 ∷ 5 ∷ 10 ∷ []) ≡ ((from-to 62 62 , 9) , number 62)) × (now wheel (at-once 29) ≡ ((from-to 62 62 , 9) , number 62))
in-parts = refl , refl

------------------------------------------------------------------------
-- 2. What CA33R does with classes is done without them, after the same solves.

without-classes : (now planes (at-once 35) ≡ ((from-to 58 58 , 14) , number 58)) × ((now everything (at-once 11) ≡ ((from-to 8 8 , 3) , number 8)) × (now everything (at-once 7) ≡ ((from-to 6 10 , 0) , triples-to-go 1)))
without-classes = refl , refl , refl

-- CA33F's client is over with 8 to 9. The certificate asks for one triple more, and has the number.
asks-for-more : (Run.before one-lacks (at-once 20) ≡ (from-to 8 9 , 7)) × ((now one-lacks (at-once 13) ≡ ((from-to 8 9 , 0) , triples-to-go 1)) × (now one-lacks (at-once 20) ≡ ((from-to 9 9 , 6) , number 9)))
asks-for-more = refl , refl , refl

------------------------------------------------------------------------
-- 3. Four blocks of which any two share something. They are named as soon as the 6 pairs are known. The formula would say 16, and 15 is right.

all-four : (by-table four-bits ≡ 15) × ((now four-bits (at-once 5) ≡ ((from-to 12 20 , 0) , pairs-to-go 6)) ×
           ((now four-bits (at-once 6) ≡ ((from-to 12 20 , 0) , four-of-them (four p₁ p₂ p₃ p₄))) × (now four-bits (at-once 11) ≡ ((from-to 14 16 , 1) , four-of-them (four p₁ p₂ p₃ p₄)))))
all-four = refl , refl , refl , refl

-- CA31D's two families have the same answers and 7 and 8 tuples. So no number is claimed for either.
two-alike : (now even-sum (at-once 11) ≡ ((from-to 7 8 , 1) , four-of-them (four p₁ p₂ p₃ p₄))) × (now odd-sum (at-once 11) ≡ ((from-to 7 8 , 1) , four-of-them (four p₁ p₂ p₃ p₄)))
two-alike = refl , refl

-- With a fifth block that nobody has asked about, they are named too.
private
  older : List (Question 5)
  older = pair (inr p₁) (inr p₂) ∷ pair (inr p₁) (inr p₃) ∷ pair (inr p₂) (inr p₃) ∷ pair (inr p₁) (inr p₄) ∷ pair (inr p₂) (inr p₄) ∷ pair (inr p₃) (inr p₄) ∷ []

  five-bits : Family (Block 4) 5
  five-bits = four-bits , block 4 ((((tt , p₁) , p₂) , p₃) , p₄) []

before-the-fifth : says (certificate (each tuples five-bits) (known-with five-bits older)) ≡ four-of-them (four (inr p₁) (inr p₂) (inr p₃) (inr p₄))
before-the-fifth = refl
