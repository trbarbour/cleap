{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32A, closed cases. The results are written by hand from the problem. In part 4 Agda
-- computes both sides of `every-fuel` without the theorem.
module CA32A.Controls where

open import Agda.Builtin.Nat using (_*_)
open import Kics.Base
open import Kics.Bag using (each; one)
open import Kics.Runtime
open import CA11H.Direct using (downwards)
open import CA31A.Stock
open import CA32A.Loops

------------------------------------------------------------------------
-- 1. Bounds of zero. Without pieces only the empty run is filled, and no fuel is needed.

no-pieces : (ask-joined 9 0 0 0 0 ≡ outcome ((0 , 0) ∷ []) exhausted) × (ask-joined 9 1 0 0 0 ≡ outcome [] exhausted)
no-pieces = refl , refl

-- One kind only
long-only : (ask-joined 9 8 0 2 2 ≡ outcome ((0 , 2) ∷ []) exhausted) × (ask-joined 9 8 0 2 1 ≡ outcome ((0 , 2) ∷ []) cut)
long-only = refl , refl

short-only : (ask-joined 9 2 3 0 3 ≡ outcome ((2 , 0) ∷ []) exhausted) × (ask-joined 9 2 3 0 2 ≡ outcome ((2 , 0) ∷ []) cut)
short-only = refl , refl

------------------------------------------------------------------------
-- 2. The last pair of the guide's problem. (0 , 1) asks four questions for no short piece and
-- two for one long piece, and that is all of the fuel. With one less it's lost, and the call
-- says so. (4 , 0) asks one and two.

last-one : ask-joined 9 4 4 2 6 ≡ outcome ((4 , 0) ∷ (0 , 1) ∷ []) exhausted
last-one = refl

one-short : ask-joined 9 4 4 2 5 ≡ outcome ((4 , 0) ∷ []) cut
one-short = refl

both-lost : (ask-joined 9 4 4 2 3 ≡ outcome ((4 , 0) ∷ []) cut) × (ask-joined 9 4 4 2 2 ≡ outcome [] cut)
both-lost = refl , refl

-- As many long pieces as there are, and one unit more than all pieces have together
all-pieces : (ask-joined 9 12 4 2 6 ≡ outcome ((4 , 2) ∷ []) exhausted) × (ask-joined 9 13 4 2 6 ≡ outcome [] exhausted)
all-pieces = refl , refl

-- The pair (4 , 2) asks two questions, so little fuel finds it. The search is cut nevertheless.
early : ask-joined 9 12 4 2 2 ≡ outcome ((4 , 2) ∷ []) cut
early = refl

------------------------------------------------------------------------
-- 3. The guide's changed prediction: without connector the long piece leaves one unit.

changed : (ask-fit 9 4 4 2 6 ≡ outcome ((4 , 0) ∷ (1 , 1) ∷ []) exhausted) × (filled (3 *_) 4 4 2 ≡ (4 , 0) ∷ (1 , 1) ∷ [])
changed = refl , refl

counts : (questions 4 4 ≡ 1) × (questions 4 1 ≡ 4) × (questions 4 0 ≡ 4) × (questions 2 1 ≡ 2) × (questions 0 0 ≡ 0)
counts = refl , refl , refl , refl , refl

------------------------------------------------------------------------
-- 4. All problems with b and c up to 2, t up to 11 and fuel up to 5

grid : (Nat → Nat → Nat → Nat → Outcome (Nat × Nat)) → List (Outcome (Nat × Nat))
grid f = each (downwards 2) λ b → each (downwards 2) λ c → each (downwards 11) λ t → each (downwards 5) λ fuel → one (f t b c fuel)

computed : grid (ask-joined 9) ≡ grid λ t b c fuel → outcome (filled-in (4 *_) t b c fuel) (verdict ((b + c) fits fuel))
computed = refl
