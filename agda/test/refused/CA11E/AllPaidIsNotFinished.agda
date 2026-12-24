{-# OPTIONS --safe --cubical-compatible #-}

-- Every success is paid for, and the search is still cut in a part that fails.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA11E.AllPaidIsNotFinished where

open import Kics.Base
open import Kics.Runtime
open import CA11E.Price
open import CA11E.Controls using (residue; all-there)

accepted : {v : Nat} (d : Derivation [] residue v) → price [] residue d ≤ 1
accepted = all-there

refused : Exhausted (status (search 1 [] residue))
refused = tt
