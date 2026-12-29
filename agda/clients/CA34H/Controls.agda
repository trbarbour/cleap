{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34H, closed cases with numbers written by hand: six blocks like a wheel, for which there are no three classes,
-- four blocks that all share something, two families that no ledger tells apart, and what is lacking.
module CA34H.Controls where

open import Kics.Base
open import CA13H.Language using (Var ; _is_)
open import CA15C.Finite using (size)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Controls using (by-table)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31D.Controls using (even-sum ; odd-sum)
open import CA32D.Controls using (four-bits)
open import CA32P.Escape using (six-pairs ; four-triples)
open import CA33D.Classes using (Class ; first ; second ; third) renaming (Verdict to Verdict³ ; together to together³ ; verdict to verdict³)
open import CA33D.Controls using (known-with ; unchecked ; planes)
open import CA34H.Cliques

private variable
  j n : Nat

-- The verdict with these answers, and with a zero for each pair that is apart by position
said : Family (Block j) n → List (Question n) → Verdict n
said as qs = verdict (each tuples as) (known-with as qs)

number-of : Verdict n → Maybe Nat
number-of (number-is u) = just u
number-of (crowded _ _) = nothing
number-of (lacking _ _) = nothing

needed : Family (Block j) n → List (Question n)
needed as = pairs-in (all-groups (known-with as [])) ++ triples-in (all-groups (known-with as []))

------------------------------------------------------------------------
-- 1. A wheel: five blocks in a ring, where only neighbours share something, and a hub that shares something with each. For
-- the two pairs that each block of the ring is no neighbour in, there is a bit: one block says 0 and the other 1.

private
  b₀ b₁ b₂ b₃ b₄ hub : Var 6
  hub = inl tt
  b₄  = inr (inl tt)
  b₃  = inr (inr (inl tt))
  b₂  = inr (inr (inr (inl tt)))
  b₁  = inr (inr (inr (inr (inl tt))))
  b₀  = inr (inr (inr (inr (inr (inl tt)))))

  shows-all : List _ → Block 6
  shows-all = block 6 ((((((tt , b₀) , b₁) , b₂) , b₃) , b₄) , hub)

  -- It is 0 in the first of the two bits, and 1 in the second.
  rim : Var 6 → Var 6 → Block 6
  rim x y = shows-all (x is false ∷ y is true ∷ [])

ring : Family (Block 6) 5
ring = ((((tt , rim b₀ b₃) , rim b₁ b₄) , rim b₂ b₀) , rim b₃ b₁) , rim b₄ b₂

wheel : Family (Block 6) 6
wheel = ring , shows-all (hub is true ∷ [])

-- 5 · 16 + 32 single tuples, 5 · 4 + 5 · 8 in pairs and 5 · 2 in triples: 112 + 10 - 60
the-number : (by-table wheel ≡ 62) × (number-of (said wheel (needed wheel)) ≡ just 62)
the-number = refl , refl

how-many-needed : (size (pairs-in (all-groups (known-with wheel []))) ≡ 10) × (size (triples-in (all-groups (known-with wheel []))) ≡ 5)
how-many-needed = refl , refl

-- A ring of five needs three classes, and the hub a fourth one. All pairs and triples that are needed are answered here, and
-- each of the 729 choices of classes is refused.
private
  for-all : (Class → Bool) → Bool
  for-all p = p first && (p second && p third)

  refuses : Verdict³ n → Bool
  refuses (together³ _ _) = true
  refuses _               = false

  every-choice : (n : Nat) → (Family Class n → Bool) → Bool
  every-choice zero    p = p tt
  every-choice (suc n) p = every-choice n λ cs → for-all λ c → p (cs , c)

  no-choice : Family (Block j) n → List (Question n) → Bool
  no-choice {n = n} as qs = from (each tuples as) (known-with as qs)
    where
    from : Family Nat n → Ledger n → Bool
    from ns t = every-choice n λ cs → refuses (verdict³ cs ns t)

no-classes : no-choice wheel (needed wheel) ≡ true
no-classes = refl

-- The ring alone has classes. CA33D's own planes need none either.
others-too : (no-choice ring (needed ring) ≡ false) × ((number-of (said ring (needed ring)) ≡ just 60) × (number-of (said planes (needed planes)) ≡ just 58))
others-too = refl , refl , refl

------------------------------------------------------------------------
-- 2. Four blocks that share something: each says that one of four bits is 1. Everything is answered, and they are named.

private
  p₁ p₂ p₃ p₄ : Var 4
  p₄ = inl tt
  p₃ = inr (inl tt)
  p₂ = inr (inr (inl tt))
  p₁ = inr (inr (inr (inl tt)))

named : said four-bits (six-pairs ++ four-triples) ≡ crowded (four p₁ p₂ p₃ p₄) []
named = refl

-- The formula would say 16, and 15 is right.
one-too-many : (by-table four-bits ≡ 15) × (unchecked four-bits ≡ 16)
one-too-many = refl , refl

------------------------------------------------------------------------
-- 3. CA31D's families have the same ten answers and 7 and 8 tuples. No two blocks are apart, so the four are named for both.
-- For the second one nothing is in all four, but no pair is the evidence.

no-evidence : (said even-sum (six-pairs ++ four-triples) ≡ crowded (four p₁ p₂ p₃ p₄) []) × (said odd-sum (six-pairs ++ four-triples) ≡ crowded (four p₁ p₂ p₃ p₄) [])
no-evidence = refl , refl

------------------------------------------------------------------------
-- 4. One zero among the four is enough. Here the last block says that the first bit is 0. The sum is 32 + 2 - 18.

one-apart : Family (Block 4) 4
one-apart = fst four-bits , block 4 ((((tt , p₁) , p₂) , p₃) , p₄) (p₁ is false ∷ [])

with-one-zero : (by-table one-apart ≡ 16) × (number-of (said one-apart (needed one-apart)) ≡ just 16)
with-one-zero = refl , refl

------------------------------------------------------------------------
-- 5. A ledger that isn't complete: what is lacking is named, and the limits stay.

but-one : List (Question n) → List (Question n)
but-one []       = []
but-one (q ∷ qs) = qs

nothing-solved : (said wheel [] ≡ lacking (pair b₄ hub) (but-one (needed wheel))) × (closed-by (said wheel []) (from-to 32 112) ≡ from-to 32 112)
nothing-solved = refl , refl

then-closed : closed-by (said wheel (needed wheel)) (from-to 32 112) ≡ from-to 62 62
then-closed = refl
