{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34C, the part that runs: CA33C's repeated sum y + … + y, made by halving the number of
-- uses. `twice g` uses ONE sum on both sides, so for q uses only about 2 log q sums are made.
-- Whoever reads the sum still comes to q uses. `Equal` proves that callers see no difference.
module CA34C.Balanced where

open import Agda.Builtin.Nat using (_<_; div-helper; mod-helper)
open import Kics.Base
open import Kics.Runtime hiding (run)
open import Kics.Examples using (upToᴸ; upToᴱ)
open import Kics.Types using (Natᴸ; Pairᴸ)
open import Meaning.Demand using (Ctx; _▸_; Var; here; there; nat; _⊗_; Exp)
open import CA18B.Syntax using (Sum; at; _⊕_)
open import CA19F.Certified
open import CA19F.Package using (Package; package; checked)
open import CA19F.Program using (Program; draw; test; exp; run; εˢ; _▹ˢ_)
open import CA31A.Charge using (ask-charged)
open import CA31A.Stock using (Three; start; numbers; drawn)
open import CA32B.Dispatch using (ordinary-after)
open import CA33C.Written using (Five; owed; by)

------------------------------------------------------------------------
-- 1. The sum. `many f n` has n + 1 uses of y. So it's never empty, and 0 is the first case.
-- With m = n - 1 and h = half of m, n + 1 is 2 (h + 1), and one more if m is odd.

half : Nat → Nat
half m = div-helper 0 1 m 1

odd : Nat → Bool
odd m = 0 < mod-helper 0 1 m 1

private
  y : Sum Five
  y = at here

twice : Sum Five → Sum Five
twice g = g ⊕ g

one-extra : Bool → Sum Five → Sum Five
one-extra true  g = y ⊕ g
one-extra false g = g

-- The first number only bounds the depth. n is enough, and about log n steps are taken.
many : (depth n : Nat) → Sum Five
many _       zero    = y
many zero    (suc m) = y
many (suc d) (suc m) = one-extra (odd m) (twice (many d (half m)))

-- A long piece takes 3 + q. Without a charge there is no term for it.
long-balanced : Nat → Sum Five
long-balanced zero    = y ⊕ (y ⊕ y)
long-balanced (suc q) = (y ⊕ (y ⊕ y)) ⊕ many q q

------------------------------------------------------------------------
-- 2. CA33C's program, offer and calls, for any sum in the place of the price

module _ (g : Sum Five) where

  with-sum : Program Three
  with-sum = draw upToᴱ upToᴸ (εˢ ▹ˢ at (there here)) (draw upToᴱ upToᴸ (εˢ ▹ˢ at (there here)) (test (at (there here) ⊕ g) (at (there here)) (at here)))

  term-with : Exp Three (nat ⊗ nat)
  term-with = exp with-sum owed

  program-with : Supply → Natᴸ → Natᴸ → Natᴸ → Pairᴸ
  program-with s t b c = run with-sum owed s (((tt , t) , b) , c)

  offer-with : Offer term-with program-with
  offer-with = checked (package with-sum owed refl λ s γ → refl)

  chain-with : (t b c : Nat) → Chain-offer offer-with start (numbers t b c)
  chain-with t b c = an-upTo _ b refl , an-upTo _ c refl , tt

  module _ (k t b c fuel : Nat) where

    ask-with : Outcome (Nat × Nat)
    ask-with = ask-chain offer-with start (numbers t b c) (drawn t b c) (chain-with t b c) k fuel

    ask-with-after : Decisions → Outcome (Nat × Nat)
    ask-with-after = ask-chain-after offer-with start (numbers t b c) (drawn t b c) (chain-with t b c) k fuel

module _ (k t b c q fuel : Nat) where

  ask-balanced : Outcome (Nat × Nat)
  ask-balanced = ask-with (long-balanced q) k t b c fuel

  ask-balanced-after : Decisions → Outcome (Nat × Nat)
  ask-balanced-after = ask-with-after (long-balanced q) k t b c fuel

------------------------------------------------------------------------
-- 3. With a cap. The charge is compared before any sum is made, and a larger one gets the
-- ordinary search of the program with the product.

module _ (cap k t b c q fuel : Nat) where

  ask-capped : Outcome (Nat × Nat)
  ask-capped = by (cap < q) (ask-charged t b c q fuel) (ask-balanced k t b c q fuel)

  ask-capped-after : Decisions → Outcome (Nat × Nat)
  ask-capped-after δ = by (cap < q) (ordinary-after t b c q fuel δ) (ask-balanced-after k t b c q fuel δ)

------------------------------------------------------------------------
-- 4. For the compiled study: the sums on the way down to the last one. In a balanced sum these
-- are all that were made, and in CA33C's they are all its uses.

way-down : {Γ : Ctx} → Sum Γ → Nat
way-down (g ⊕ h) = suc (way-down h)
way-down _       = 0
