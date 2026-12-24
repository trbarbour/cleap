{-# OPTIONS --safe --cubical-compatible #-}

-- An empty list proves absence from a report of the case `every` only. One transition is still missing here.
-- expect: UnequalTerms
-- because: ⊤ !=< (v : Nat)
module CA11F.AbsentAtPause where

open import Kics.Base
open import Kics.Runtime
open import CA11F.Session
open import CA11F.Controls using (barren)

accepted : (v : Nat) → Derivation [] barren v → ⊥
accepted = absence-by (report {n = 2} {[]} {barren} (continue 5 opened))

refused : (v : Nat) → Derivation [] barren v → ⊥
refused = absence-by (report {n = 2} {[]} {barren} (continue 4 opened))
