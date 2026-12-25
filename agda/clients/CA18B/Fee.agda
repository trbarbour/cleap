{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18B, a second guard, generated here by the study's own command: the payment
-- with a fee of one unit, where the coins of two come first and one of them stands behind
-- `suc`. The reader, the hints and the theorem are those of the landed query. Only the
-- three equations are checked again.
module CA18B.Fee where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime hiding (run)
open import Kics.Examples
open import Kics.Types
open import Link.Certify
open import Link.Read using (Envᴸ)
open import Meaning.Demand hiding (join)
open import Search.Programs using (numᴸ)
open import CA11H.Workload using (minus; settled; settledᴱ; minusᴱ; coin-links)
open import CA15E.Prune using (found)
open import CA18B.Syntax
open import CA18B.Hints
open import CA18B.Payment using (Reads; the; ones; twos)
open import CA18B.Pruned

withFee : Nat → Nat → Nat → Pair
withFee t b c = bind x ⇐ upTo b inn (bind y ⇐ upTo c inn settled (minus t ((y + suc y) + x)) (pair x y))

unquoteDecl withFeeᴸ withFeeᴱ R-withFee = certify coin-links (quote withFee) withFeeᴸ withFeeᴱ R-withFee

fee : Guard
fee = the (guard-of withFeeᴱ) tt

seen : Guard.sum fee ≡ (at here ⊕ up (at here)) ⊕ at (there here)
seen = refl

term-seen : withFeeᴱ ≡ bindᵉ (call upToᴱ (ε ▹ var (there here))) (bindᵉ (call upToᴱ (ε ▹ var (there here))) (guard-term fee (pairᵉ (var (there here)) (var here))))
term-seen = refl

numbers : (t b c : Nat) → Envᴸ (Guard.scope fee)
numbers t b c = ((((tt , numᴸ t) , numᴸ b) , numᴸ c) , ones b) , twos c

tree-of : (t b c : Nat) → Tree (Nat × Nat)
tree-of t b c = observePair (withFeeᴸ (left []) (numᴸ t) (numᴸ b) (numᴸ c))

tree-seen : (t b c : Nat) → tree-of t b c ≡ guarded (Guard.sum fee) (right (right (left []))) t (numbers t b c) (pairᴸ (ones b) (twos c))
tree-seen t b c = refl

module _ (t b c k m : Nat) where

  open Pruning (Guard.sum fee) (right (right (left []))) t (numbers t b c) (pairᴸ (ones b) (twos c)) (keysᴺ (ones b) ++ keysᴺ (twos c)) k m public
    using (pruned)
    renaming (answers-kept to same-answers; nothing-lost to nothing-skipped)

  -- The reference is the generated program's own tree.
  kept : found pruned ≡ answers (search m [] (tree-of t b c))
  kept = same-answers
