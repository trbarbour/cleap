{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA37R: five blocks are only named, and still one tuple is added to the lower limit, as for five that are found to share one. The
-- limit would be 16, and the union has 15 tuples.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA37R.NamedAdds where

open import Kics.Base
open import Kics.Runtime using (_≤_)
open import CA27F.Union using (tuples)
open import CA29D.Controls using (by-table)
open import CA30E.Grow using (each)
open import CA36R.Client using (ledger ; answers)
open import CA36R.Controls using (from-nothing)
open import CA37E.Chain using (chain)
open import CA37R.Client using (at-least-with)

private
  limit : Bool → Nat
  limit b = at-least-with 1 (each tuples (chain b)) (ledger s) (answers s)
    where s = from-nothing (chain b) ((100 , 100) ∷ [])

-- All five share one tuple here.
neighbour : limit false ≤ by-table (chain false)
neighbour = tt

refused : limit true ≤ by-table (chain true)
refused = tt
