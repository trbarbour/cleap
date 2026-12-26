{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20M, two generated queries to which the price `b + c` does not apply, and one tree
-- made by hand. Each breaks one part of the theorem's condition, and the other part holds.
module CA20M.Outside where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime hiding (run)
open import Kics.Examples
open import Kics.Types
open import Link.Certify
open import Meaning.Demand using (here; there)
open import Search.Programs using (numᴸ)
open import CA11H.Workload using (minus; settled; coin-links)
open import CA18B.Syntax using (Guard; Sum; at; up; _⊕_; guard-of; guarded)
open import CA18B.Payment using (the; ones)
open import CA18B.Fee using (fee; numbers)
open import CA19G.Tools using (result; as-outcome)
open import CA19H.Rule using (rule)
open import CA20M.Asked
open import CA20M.Client using (roles; paid)
open import CA20M.Right using (guard-at; ones-at; reference)

------------------------------------------------------------------------
-- 1. Early rejection. The guard looks at the ones alone. So a wrong number of ones is
-- rejected before any twos are drawn.

partial : Nat → Nat → Nat → Pair
partial t b c = bind x ⇐ upTo b inn (bind y ⇐ upTo c inn settled (minus t (suc x)) (pair x y))

-- 2. A shared key. There is one draw, and the sum uses it three times.
threefold : Nat → Nat → Pair
threefold t b = bind x ⇐ upTo b inn settled (minus t ((x + suc x) + x)) (pair x x)

unquoteDecl partialᴸ partialᴱ R-partial = certify coin-links (quote partial) partialᴸ partialᴱ R-partial
unquoteDecl threefoldᴸ threefoldᴱ R-threefold = certify R-partial (quote threefold) threefoldᴸ threefoldᴱ R-threefold

partial-guard threefold-guard : Guard
partial-guard = the (guard-of partialᴱ) tt
threefold-guard  = the (guard-of threefoldᴱ) tt

partial-of : (t b c m : Nat) → Outcome (Nat × Nat)
partial-of t b c m = search m [] (observePair (partialᴸ (left []) (numᴸ t) (numᴸ b) (numᴸ c)))

threefold-of : (t b m : Nat) → Outcome (Nat × Nat)
threefold-of t b m = search m [] (observePair (threefoldᴸ (left []) (numᴸ t) (numᴸ b)))

private
  not-cut : exhausted ≡ cut → ⊥
  not-cut ()

partial-seen : (Guard.sum partial-guard ≡ up (at (there here))) × (asks-both roles (Guard.sum partial-guard) ≡ false)
partial-seen = refl , refl

-- A number that is too high for the ones: two units do, and the rule asks for four.
partial-early : (partial-of 9 2 2 2 ≡ outcome [] exhausted) × ((rule 2 2 2 ≡ cut) × (rule 2 2 4 ≡ exhausted))
partial-early = refl , refl , refl

no-rule-for-partial : ((t b c m : Nat) → status (partial-of t b c m) ≡ rule b c m) → ⊥
no-rule-for-partial h = not-cut (h 9 2 2 2)

-- With a payment it can cost all of both bounds. So no price in `b` and `c` alone is right.
partial-late : (status (partial-of 1 2 2 3) ≡ cut) × (partial-of 1 2 2 4 ≡ outcome ((0 , 2) ∷ (0 , 1) ∷ (0 , 0) ∷ []) exhausted)
partial-late = refl , refl

-- The reader does find this guard, and the client then settles as before.
partial-same : (t b c m : Nat) → reference (Guard.sum partial-guard) t b c m ≡ partial-of t b c m
partial-same t b c m = refl

partial-settled : (paid (Guard.sum partial-guard) 9 2 2 99 2 ≡ result [] exhausted) × (paid (Guard.sum partial-guard) 9 2 2 99 1 ≡ result [] cut)
partial-settled = refl , refl

-- One draw, one price, however often the sum asks for it
threefold-seen : Guard.sum threefold-guard ≡ (at here ⊕ up (at here)) ⊕ at here
threefold-seen = refl

threefold-once : (threefold-of 7 2 2 ≡ outcome ((2 , 2) ∷ []) exhausted) × ((threefold-of 7 2 1 ≡ outcome ((2 , 2) ∷ []) cut) × (rule 2 2 2 ≡ cut))
threefold-once = refl , refl , refl

no-rule-for-threefold : ((t b m : Nat) → status (threefold-of t b m) ≡ rule b b m) → ⊥
no-rule-for-threefold h = not-cut (h 7 2 2)

------------------------------------------------------------------------
-- 3. The guard with the fee, unchanged, on two numbers that were given one place. The sum
-- asks for both, so only the premise that the places are apart is broken.

same-place : (t b m : Nat) → Outcome (Nat × Nat)
same-place t b m = search m [] (guarded (Guard.sum fee) guard-at t (((((tt , numᴸ t) , numᴸ b) , numᴸ b) , ones b) , upToᴸ ones-at (numᴸ b)) (pairᴸ (ones b) (upToᴸ ones-at (numᴸ b))))

same-place-once : (asks-both roles (Guard.sum fee) ≡ true) × (same-place 7 2 2 ≡ outcome ((2 , 2) ∷ []) exhausted)
same-place-once = refl , refl

no-rule-for-same-place : ((t b m : Nat) → status (same-place t b m) ≡ rule b b m) → ⊥
no-rule-for-same-place h = not-cut (h 7 2 2)
