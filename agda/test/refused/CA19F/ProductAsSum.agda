{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19F: `area` tests a product. A package that says it is a sum is refused, and the
-- offer without a package is accepted.
-- expect: UnequalTerms
-- because: when checking that the expression refl has type
module CA19F.ProductAsSum where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import Kics.Examples using (upToᴱ; upToᴸ)
open import Meaning.Demand hiding (join)
open import CA18B.Syntax using (at; up; _⊕_)
open import CA19F.Program
open import CA19F.Package
open import CA19F.Queries

accepted : Offer areaᴱ areaᴸ
accepted = ordinary "no package"

wrong : Offer areaᴱ areaᴸ
wrong = checked (package (draw upToᴱ upToᴸ (εˢ ▹ˢ at (there here)) (draw upToᴱ upToᴸ (εˢ ▹ˢ at (there here))
  (test (at (there here) ⊕ at here) (at (there here)) (at here)))) (there (there here)) refl (λ s γ → refl))
