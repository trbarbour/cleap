{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25R, the part that runs, second half: whether a page holds the same assignments with
-- `g` more units of fuel, and whether it holds them in the same order. Both answers are read
-- from the new positions of the page's rows. No proof is here.
module CA25R.Decide where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_)
open import Kics.Runtime using (Tree ; Decisions)
open import CA14C.Program using (Keys ; flip)
open import CA24Q.Refine using (inside ; keeps-interval)
open import CA25R.Rank using (new-positions)

private variable
  A : Set

-- The first row that leaves the page: its number before and after. The rows of the list were
-- at `k`, `suc k` and so on.
leaver    : (off len k : Nat) → List Nat → Maybe (Nat × Nat)
leaver-in : Bool → (off len k j : Nat) → List Nat → Maybe (Nat × Nat)
leaver off len k []       = nothing
leaver off len k (j ∷ js) = leaver-in (inside off len j) off len k j js
leaver-in true  off len k j js = leaver off len (suc k) js
leaver-in false off len k j js = just (k , j)

-- Each number is at least `lo`, and larger than the one before.
rising : (lo : Nat) → List Nat → Bool
rising lo []       = true
rising lo (j ∷ js) = flip (j < lo) && rising (suc j) js

------------------------------------------------------------------------
-- What a caller has

-- `nothing`: the page holds the same assignments. Otherwise a row that leaves it. A page that
-- CA24Q's bounds already settle needs no positions.
leaves   : (m : Nat) → Keys m → (f g : Nat) → Decisions → Tree A → (off len : Nat) → Maybe (Nat × Nat)
leaves-by : Bool → (m : Nat) → Keys m → (f g : Nat) → Decisions → Tree A → (off len : Nat) → Maybe (Nat × Nat)
leaves m ws f g δ t off len = leaves-by (keeps-interval m ws f δ t off len) m ws f g δ t off len
leaves-by true  m ws f g δ t off len = nothing
leaves-by false m ws f g δ t off len = leaver off len off (new-positions m ws f g δ t off len)

-- Whether the rows of the page still stand in the same order, wherever they are now
in-order : (m : Nat) → Keys m → (f g : Nat) → Decisions → Tree A → (off len : Nat) → Bool
in-order m ws f g δ t off len = rising 0 (new-positions m ws f g δ t off len)

-- Both answers from one pass over the page
judge  : (m : Nat) → Keys m → (f g : Nat) → Decisions → Tree A → (off len : Nat) → Maybe (Nat × Nat) × Bool
judged : (off len : Nat) → List Nat → Maybe (Nat × Nat) × Bool
judge m ws f g δ t off len = judged off len (new-positions m ws f g δ t off len)
judged off len js = leaver off len off js , rising 0 js
