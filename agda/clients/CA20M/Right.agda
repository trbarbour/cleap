{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20M, the client's outcome is the reference's, for every guard that is a sum, asked
-- for or not, and for all numbers, budgets and fuels. For the query with the fee, and for
-- CA11H's, the reference is the search of the generated tree.
module CA20M.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime hiding (run)
open import Kics.Types using (pairᴸ; observePair)
open import Kics.Supplies using (Below; sides)
open import CA11H.Workload using (tied) renaming (result to outcome-of)
open import CA18B.Syntax using (Guard; Sum; guarded)
open import CA18B.Hints using (keysᴺ)
open import CA18B.Justified
open import CA18B.Payment using (payment; ones; twos; keys-of)
open import CA18B.Pruned using (module Pruning)
open import CA18B.Fee using (fee; numbers; tree-of)
open import CA19G.Tools using (Result; result; as-outcome)
open import CA19G.Right using (asked-same; tools-agree)
open import CA19H.Rule using (rule)
open import CA20M.Asked
open import CA20M.Status using (All-stand; both-asked)
open import CA20M.Client

-- Where the generator puts the two draws and the guard
ones-at twos-at guard-at : Supply
ones-at  = left (left (left []))
twos-at  = left (left (right (left [])))
guard-at = right (right (left []))

places-apart : (i : ID) → Below ones-at i → Below twos-at i → ⊥
places-apart = sides (false ∷ []) (false ∷ false ∷ []) (left [])

stand : (t b c : Nat) → All-stand ones-at twos-at b c Scope (numbers t b c) roles
stand t b c = ((((tt , t , refl) , b , refl) , c , refl) , refl) , refl

reference : (g : Sum Scope) (t b c m : Nat) → Outcome (Nat × Nat)
reference g t b c m = search m [] (guarded g guard-at t (numbers t b c) (pairᴸ (ones b) (twos c)))

-- The condition is one Boolean, which Agda computes from the sum.
status-right : (g : Sum Scope) → asks-both roles g ≡ true → (t b c m : Nat) → status (reference g t b c m) ≡ rule b c m
status-right g h t b c m = both-asked (numbers t b c) ones-at twos-at places-apart b c roles (stand t b c) g guard-at t m h

module _ (g : Sum Scope) (t b c k m : Nat) where

  private
    ks = keys-of b c
    x-covered : Coveredᴺ ks (ones b)
    x-covered = covered-more (keysᴺ (ones b)) ks (known-first (keysᴺ (ones b)) (keysᴺ (twos c))) (ones b) (own-keys (ones b))
    y-covered : Coveredᴺ ks (twos c)
    y-covered = covered-more (keysᴺ (twos c)) ks (known-second (keysᴺ (ones b)) (keysᴺ (twos c))) (twos c) (own-keys (twos c))
    inside : Coveredᴱ ks Scope (numbers t b c)
    inside = ((((tt , numeral-covered ks t) , numeral-covered ks b) , numeral-covered ks c) , x-covered) , y-covered

  settled-right : as-outcome (settled g t b c k m) ≡ reference g t b c m
  settled-right = trans (asked-same (tools-agree (numbers t b c) ks true false) g t (pairᴸ (ones b) (twos c)) k m)
    (Pruning.outcome-kept g guard-at t (numbers t b c) (pairᴸ (ones b) (twos c)) ks k m
      (covered-value ks (numbers t b c) inside) (pair-covered ks (ones b) (twos c) x-covered y-covered))

  paid-right : as-outcome (paid g t b c k m) ≡ reference g t b c m
  paid-right = by (asks-both roles g) refl
    where
    whole : (r : Pay) {o : Outcome (Nat × Nat)} {s : Status} → as-outcome r ≡ o → s ≡ status o → as-outcome (result (payments r) s) ≡ o
    whole (result _ _) refl refl = refl
    by : (q : Bool) → asks-both roles g ≡ q → as-outcome (ending q (rule b c m) (settled g t b c k m)) ≡ reference g t b c m
    by true  h = whole (settled g t b c k m) settled-right (sym (status-right g h t b c m))
    by false h = settled-right

------------------------------------------------------------------------
-- The generated queries

fee-status : (t b c m : Nat) → status (search m [] (tree-of t b c)) ≡ rule b c m
fee-status = status-right (Guard.sum fee) refl

fee-right : (t b c k m : Nat) → as-outcome (with-fee t b c k m) ≡ search m [] (tree-of t b c)
fee-right = paid-right (Guard.sum fee)

-- CA11H's query is another case of the same theorem.
change-status : (t b c m : Nat) → status (outcome-of tied t b c m) ≡ rule b c m
change-status = status-right (Guard.sum payment) refl
