{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33C, the part that runs: the connector problem of CA31A.Charge, whose charge q arrives
-- at run time but BEFORE the draws. For a known q the product `y ×ⁿ q` is written out as q uses
-- of y. That is a sum, and the package language has sums. So each q has an offer of its own, made
-- here by hand and not by the generator. `Right` proves that callers see no difference.
module CA33C.Written where

open import Agda.Builtin.Nat using (_<_)
open import Kics.Base
open import Kics.Runtime hiding (run)
open import Kics.Examples using (upToᴸ; upToᴱ)
open import Kics.Types using (Natᴸ; Pairᴸ)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; _▸_; Var; here; there; nat; _⊗_; Exp)
open import CA18B.Syntax using (Sum; at; _⊕_)
open import CA19F.Certified
open import CA19F.Package using (Package; package; checked)
open import CA19F.Program using (Program; draw; test; exp; run; εˢ; _▹ˢ_)
open import CA31A.Charge using (ask-charged)
open import CA31A.Stock using (Three; start; numbers; drawn)
open import CA32B.Dispatch using (ordinary-after)

------------------------------------------------------------------------
-- 1. The program for a known charge

-- What a test sees: t, b, c, x and y
Five : Ctx
Five = Three ▸ nat ▸ nat

private
  x y : Sum Five
  x = at (there here)
  y = at here

-- q + 1 uses of y. The sum grows to the right, because the solver's list of its terms is made with
-- `++`, and with a sum that grows to the left that takes quadratic time.
uses : Nat → Sum Five
uses zero    = y
uses (suc q) = y ⊕ uses q

-- A long piece takes 3 + q. Without a charge there is no term for it, as in `fit`.
long : Nat → Sum Five
long zero    = y ⊕ (y ⊕ y)
long (suc q) = (y ⊕ (y ⊕ y)) ⊕ uses q

written : Nat → Program Three
written q = draw upToᴱ upToᴸ (εˢ ▹ˢ at (there here)) (draw upToᴱ upToᴸ (εˢ ▹ˢ at (there here)) (test (x ⊕ long q) x y))

-- The target t is the first parameter.
owed : Var Three nat
owed = there (there here)

------------------------------------------------------------------------
-- 2. Its offer. Its source term and lifted program are read off the program itself. The
-- generator would read them off a declaration, and there is none for a q that isn't written.

term-of : Nat → Exp Three (nat ⊗ nat)
term-of q = exp (written q) owed

program-of : Nat → Supply → Natᴸ → Natᴸ → Natᴸ → Pairᴸ
program-of q s t b c = run (written q) owed s (((tt , t) , b) , c)

own : (q : Nat) → Package (term-of q) (program-of q)
own q = package (written q) owed refl λ s γ → refl

own-offer : (q : Nat) → Offer (term-of q) (program-of q)
own-offer q = checked (own q)

------------------------------------------------------------------------
-- 3. The calls. The evidence is CA31A's: it is about the draws and not about the charge.

own-chain : (q t b c : Nat) → Chain-offer (own-offer q) start (numbers t b c)
own-chain q t b c = an-upTo _ b refl , an-upTo _ c refl , tt

module _ (k t b c q fuel : Nat) where

  ask-own : Outcome (Nat × Nat)
  ask-own = ask-chain (own-offer q) start (numbers t b c) (drawn t b c) (own-chain q t b c) k fuel

  ask-own-after : Decisions → Outcome (Nat × Nat)
  ask-own-after = ask-chain-after (own-offer q) start (numbers t b c) (drawn t b c) (own-chain q t b c) k fuel

------------------------------------------------------------------------
-- 4. With a limit. The charge is compared before any sum is made, and a larger one gets the
-- ordinary search of the program with the product.

by : {A : Set} → Bool → A → A → A
by true  a b = a
by false a b = b

module _ (limit k t b c q fuel : Nat) where

  ask-up-to : Outcome (Nat × Nat)
  ask-up-to = by (limit < q) (ask-charged t b c q fuel) (ask-own k t b c q fuel)

  ask-up-to-after : Decisions → Outcome (Nat × Nat)
  ask-up-to-after δ = by (limit < q) (ordinary-after t b c q fuel δ) (ask-own-after k t b c q fuel δ)

------------------------------------------------------------------------
-- 5. How long the sum is. The compiled study asks for it, to see what making the sum costs.

terms : {Γ : Ctx} → Sum Γ → Nat
terms Sum.nil     = 0
terms (Sum.up g)  = terms g
terms (at _)  = 1
terms (g ⊕ h) = terms g + terms h

terms-for : Nat → Nat
terms-for q = terms (long q)
