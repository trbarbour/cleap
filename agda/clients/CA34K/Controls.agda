{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34K, closed cases with numbers written by hand: what CA33R's client pays for its own controls, with
-- a wrong class, with pairs that are known to be empty, in parts, and where the certificate asks after the
-- rounds are over. Each question is written as the places of its members, the oldest member as 0.
module CA34K.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13H.Language using (Var)
open import CA15C.Finite using (size)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (upper-first)
open import CA32D.Many using (if-gaining)
open import CA32R.Controls using (between-rounds ; no-zeros)
open import CA33D.Classes using (Class ; first ; second ; third)
open import CA33D.Controls using (planes ; directions ; wrong-directions)
open import CA33F.Tail using (Asked ; question)
open import CA33R.Controls using (one-lacks)
open import CA34K.Key
open import CA34K.Once
open import CA34K.Right

private variable
  j n : Nat

-- The members of a question, the oldest first
members : Asked n → List Nat
members {n} q = turned (key (question q)) []
  where
  turned : List (Var n) → List Nat → List Nat
  turned []       ks = ks
  turned (a ∷ as) ks = turned as ((n - suc (place a)) ∷ ks)

each-members : List (Asked n) → List (List Nat)
each-members []       = []
each-members (q ∷ qs) = members q ∷ each-members qs

pays-for : Family (Block j) n → Hints n → Family Class n → List Nat → List (List Nat)
pays-for as zs cs parts = each-members (pays joint tuples as (each tuples as) if-gaining 0 upper-first between-rounds cs zs parts)

private
  length : {A : Set} → List A → Nat
  length = size

------------------------------------------------------------------------
-- 1. CA33D's six planes, with more solves than are needed: 15 pairs and 6 triples, each once. The certificate
-- needs all of these too, and finds them answered.

pairs-first planes-pay : List (List Nat)
pairs-first = (4 ∷ 5 ∷ []) ∷ (3 ∷ 5 ∷ []) ∷ (2 ∷ 5 ∷ []) ∷ (1 ∷ 5 ∷ []) ∷ (0 ∷ 5 ∷ []) ∷ (3 ∷ 4 ∷ []) ∷ (2 ∷ 4 ∷ []) ∷ (1 ∷ 4 ∷ []) ∷ (0 ∷ 4 ∷ [])
            ∷ (2 ∷ 3 ∷ []) ∷ (1 ∷ 3 ∷ []) ∷ (0 ∷ 3 ∷ []) ∷ (1 ∷ 2 ∷ []) ∷ (0 ∷ 2 ∷ []) ∷ (0 ∷ 1 ∷ []) ∷ []
planes-pay  = pairs-first ++ ((0 ∷ 4 ∷ 5 ∷ []) ∷ (0 ∷ 3 ∷ 5 ∷ []) ∷ (1 ∷ 4 ∷ 5 ∷ []) ∷ (1 ∷ 3 ∷ 5 ∷ []) ∷ (2 ∷ 4 ∷ 5 ∷ []) ∷ (2 ∷ 3 ∷ 5 ∷ []) ∷ [])

at-once : pays-for planes no-zeros directions (35 ∷ []) ≡ planes-pay
at-once = refl

-- In parts, with nothing in one of them, and with credit left over at the end
in-parts : pays-for planes no-zeros directions (3 ∷ 0 ∷ 12 ∷ 1 ∷ 30 ∷ 7 ∷ []) ≡ planes-pay
in-parts = refl

-- With a plane in a wrong class the certificate is refused. The client goes on as before, and pays nothing twice.
wrong-class : pays-for planes no-zeros wrong-directions (20 ∷ 20 ∷ []) ≡ planes-pay
wrong-class = refl

------------------------------------------------------------------------
-- 2. The four pairs of parallel planes are known to be empty. They aren't paid, and the 17 others are.

private
  p₀ p₁ p₂ p₃ p₄ : Var 6
  p₄ = inr (inl tt)
  p₃ = inr (inr (inl tt))
  p₂ = inr (inr (inr (inl tt)))
  p₁ = inr (inr (inr (inr (inl tt))))
  p₀ = inr (inr (inr (inr (inr (inl tt)))))

parallel : Hints 6
parallel = (p₀ , p₁) ∷ (p₂ , p₀) ∷ (p₁ , p₂) ∷ (p₄ , p₃) ∷ []

without-parallel : pays-for planes parallel directions (35 ∷ []) ≡
    (4 ∷ 5 ∷ []) ∷ (3 ∷ 5 ∷ []) ∷ (2 ∷ 5 ∷ []) ∷ (1 ∷ 5 ∷ []) ∷ (0 ∷ 5 ∷ []) ∷ (2 ∷ 4 ∷ []) ∷ (1 ∷ 4 ∷ []) ∷ (0 ∷ 4 ∷ []) ∷ (2 ∷ 3 ∷ []) ∷ (1 ∷ 3 ∷ []) ∷ (0 ∷ 3 ∷ [])
  ∷ (0 ∷ 4 ∷ 5 ∷ []) ∷ (0 ∷ 3 ∷ 5 ∷ []) ∷ (1 ∷ 4 ∷ 5 ∷ []) ∷ (1 ∷ 3 ∷ 5 ∷ []) ∷ (2 ∷ 4 ∷ 5 ∷ []) ∷ (2 ∷ 3 ∷ 5 ∷ []) ∷ []
without-parallel = refl

------------------------------------------------------------------------
-- 3. CA33R's five blocks. The rounds and the tail are over after 13 solves. Then the certificate goes through what it
-- needs, passes what the rounds have paid, and asks for one triple.

from-rounds : List (List Nat)
from-rounds = (3 ∷ 4 ∷ []) ∷ (2 ∷ 4 ∷ []) ∷ (1 ∷ 4 ∷ []) ∷ (0 ∷ 4 ∷ []) ∷ (0 ∷ 1 ∷ []) ∷ (2 ∷ 3 ∷ []) ∷ (1 ∷ 3 ∷ []) ∷ (0 ∷ 3 ∷ []) ∷ (1 ∷ 2 ∷ []) ∷ (0 ∷ 2 ∷ [])
            ∷ (1 ∷ 2 ∷ 4 ∷ []) ∷ (2 ∷ 3 ∷ 4 ∷ []) ∷ (0 ∷ 2 ∷ 3 ∷ []) ∷ []

handed-over : (length from-rounds ≡ 13) × (pays-for one-lacks no-zeros (((((tt , first) , second) , third) , second) , first) (13 ∷ 7 ∷ []) ≡ from-rounds ++ ((0 ∷ 1 ∷ 2 ∷ []) ∷ []))
handed-over = refl , refl
