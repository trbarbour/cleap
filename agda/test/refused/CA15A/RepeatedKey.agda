{-# OPTIONS --safe --cubical-compatible #-}

-- The correspondence of paths needs distinct keys.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA15A.RepeatedKey where

open import Kics.Base
open import Kics.Bag using (_≅_)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Controls using (two; twice; unequal; ⟨_,_⟩)
open import CA15A.Solve

accepted : Derivation [] (program 2 two unequal λ β → β) ⟨ false , true ⟩ ≅ ⟨ false , true ⟩ ∈ by-store 2 unequal
accepted = path≅position 2 [] two ((refl , tt) , tt , tt) (refl , refl , tt) unequal _

refused : Derivation [] (program 2 twice unequal λ β → β) ⟨ false , true ⟩ ≅ ⟨ false , true ⟩ ∈ by-store 2 unequal
refused = path≅position 2 [] twice ((refl , tt) , tt , tt) (refl , refl , tt) unequal _
