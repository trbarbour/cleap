{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11H, the part that runs: paying `t` with at most `b` coins of one unit and at
-- most `c` coins of two units. Everything introduced by `unquoteDecl` is GENERATED here
-- by the study's own command, from the declarations above it, on a registry of this
-- step's own on top of the shared one. No proof is imported.
module CA11H.Workload where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime
open import Kics.Examples
open import Link.Certify
open import Link.Read using (Lifted; observe)
open import Meaning.Demand using (Ty; nat; _⊗_; Val)
open import Search.Programs using (numᴸ)

------------------------------------------------------------------------
-- Source

-- Subtraction that fails where the result would be negative.
less : Nat → Nat
less zero    = failure
less (suc n) = n

minus : Nat → Nat → Nat
minus m zero    = m
minus m (suc n) = less (minus m n)

-- The guard: `p`, if nothing is left to pay. `failure` is a number, so a pair is
-- rejected in both of its fields.
settled : Nat → Pair → Pair
settled zero    p = p
settled (suc _) p = pair failure failure

-- Each count is drawn once. The guard tests the counts that are returned.
change : Nat → Nat → Nat → Pair
change t b c = bind x ⇐ upTo b inn (bind y ⇐ upTo c inn settled (minus t (x + (y + y))) (pair x y))

-- A mistake that types don't see: the guard tests a draw of its own.
redrawn : Nat → Nat → Nat → Pair
redrawn t b c = bind x ⇐ upTo b inn (bind y ⇐ upTo c inn settled (minus t (fresh (upTo b) + (y + y))) (pair x y))

------------------------------------------------------------------------
-- Generated programs, source terms and registry entries

unquoteDecl lessᴸ lessᴱ R-less = certify links (quote less) lessᴸ lessᴱ R-less
unquoteDecl minusᴸ minusᴱ R-minus = certify R-less (quote minus) minusᴸ minusᴱ R-minus
unquoteDecl settledᴸ settledᴱ R-settled = certify R-minus (quote settled) settledᴸ settledᴱ R-settled
unquoteDecl changeᴸ changeᴱ R-change = certify R-settled (quote change) changeᴸ changeᴱ R-change
unquoteDecl redrawnᴸ redrawnᴱ R-redrawn = certify R-change (quote redrawn) redrawnᴸ redrawnᴱ R-redrawn

coin-links : Registry
coin-links = R-redrawn

------------------------------------------------------------------------
-- The queries, at a target and two bounds that arrive at run time

data Query : Set where
  tied loose : Query      -- `change`, and `redrawn`

-- A call has its callee at the left, as the generator does it (Link.Places). This
-- composition and `numᴸ` are the only parts of a program written by hand.
program : Query → (t b c : Nat) → Supply → Pairᴸ
program tied  t b c s = changeᴸ (left s) (numᴸ t) (numᴸ b) (numᴸ c)
program loose t b c s = redrawnᴸ (left s) (numᴸ t) (numᴸ b) (numᴸ c)

tree : Query → (t b c : Nat) → Tree (Nat × Nat)
tree q t b c = observePair (program q t b c [])

result : Query → (t b c fuel : Nat) → Outcome (Nat × Nat)
result q t b c fuel = search fuel [] (tree q t b c)
