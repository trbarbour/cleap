{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31A, closed cases. The results are written by hand, except in part 3, where Agda
-- computes both sides: the certified calls, and the pairs that pass the equation.
module CA31A.Controls where

open import Kics.Base
open import Kics.Bag using (each; one)
open import Kics.Runtime
open import CA11H.Direct using (downwards; when)
open import CA15E.Prune using (Told; it-is; not-known)
import CA19F.Client as Installed
open import CA19F.Package using (checked; ordinary)
open import CA19F.Certified
open import CA31A.Stock
open import Agda.Builtin.Nat using (_==_)
open import Meaning.Demand using (Ctx; Exp; nat; _⊗_)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)

------------------------------------------------------------------------
-- 1. The generator offers a package for each of the three, and no fallback.

packaged : {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} → Offer e f → Bool
packaged (checked _)  = true
packaged (ordinary _) = false

all-packaged : (packaged fit-offer ≡ true) × (packaged joined-offer ≡ true) × (packaged heavy-offer ≡ true)
all-packaged = refl , refl , refl

------------------------------------------------------------------------
-- 2. The guide's four predictions, and the same with two units of connector

plain : ask-fit 9 4 4 2 6 ≡ outcome ((4 , 0) ∷ (1 , 1) ∷ []) exhausted
plain = refl

costed : ask-joined 9 4 4 2 6 ≡ outcome ((4 , 0) ∷ (0 , 1) ∷ []) exhausted
costed = refl

impossible : ask-joined 9 3 2 1 3 ≡ outcome [] exhausted
impossible = refl

undecided : ask-joined 9 3 2 1 2 ≡ outcome [] cut
undecided = refl

-- The long piece takes five units now.
changed-charge : (ask-heavy 9 4 4 2 6 ≡ outcome ((4 , 0) ∷ []) exhausted) × (ask-heavy 9 5 4 2 6 ≡ outcome ((0 , 1) ∷ []) exhausted)
changed-charge = refl , refl

-- Without the evidence the installed client leaves `undecided` open after one search.
not-told : (snd (Installed.ask-quick 9 2 joined-offer start (numbers 3 2 1)) ≡ not-known) × (Installed.ask 9 2 joined-offer start (numbers 3 2 1) ≡ outcome [] cut)
not-told = refl , refl

------------------------------------------------------------------------
-- 3. All problems with b and c up to 2 and t up to 13, each with just enough fuel. `long` is
-- what one long piece takes.

loops : (long t b c : Nat) → Outcome (Nat × Nat)
loops long t b c = outcome (each (downwards b) λ x → each (downwards c) λ y → when (t == (x + takes y)) (one (x , y))) exhausted
  where
  takes : Nat → Nat
  takes zero    = 0
  takes (suc y) = long + takes y

grid : (Nat → Nat → Nat → Outcome (Nat × Nat)) → List (Outcome (Nat × Nat))
grid f = each (downwards 2) λ b → each (downwards 2) λ c → each (downwards 13) λ t → one (f t b c)

same-as-loops : (grid (λ t b c → ask-fit 9 t b c (b + c)) ≡ grid (loops 3)) × (grid (λ t b c → ask-joined 9 t b c (b + c)) ≡ grid (loops 4)) × (grid (λ t b c → ask-heavy 9 t b c (b + c)) ≡ grid (loops 5))
same-as-loops = refl , refl , refl

------------------------------------------------------------------------
-- 4. After decisions. No to four and yes to three short pieces: the rest of one unit can't be
-- filled. No four times leaves no short piece, and then one long piece fits.

three-short : joined-given 9 4 4 2 6 (no ∷ yes ∷ []) ≡ outcome [] exhausted
three-short = refl

no-short : joined-given 9 4 4 2 2 (no ∷ no ∷ no ∷ no ∷ []) ≡ outcome ((0 , 1) ∷ []) exhausted
no-short = refl

-- The answers to the four questions are paid already, so fuel is for the others only.
no-short-cut : joined-given 9 4 4 2 1 (no ∷ no ∷ no ∷ no ∷ []) ≡ outcome [] cut
no-short-cut = refl

-- Without answers it's the fresh call.
nothing-given : joined-given 9 4 4 2 6 [] ≡ ask-joined 9 4 4 2 6
nothing-given = refl
