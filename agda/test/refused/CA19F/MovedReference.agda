{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19F: in the wider context `x` stands behind the unused draw `w`. A package whose
-- test reads `w` in its place isn't one for this query.
-- expect: UnequalTerms
-- because: (there here) != here
module CA19F.MovedReference where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import Kics.Examples using (upToᴱ; upToᴸ)
open import Meaning.Demand hiding (join)
open import CA18B.Syntax using (at; up; _⊕_)
open import CA19F.Program
open import CA19F.Package
open import CA19F.Queries

draws : Program (∅ ▸ nat ▸ nat ▸ nat ▸ nat ▸ nat ▸ nat ▸ nat) → Program (∅ ▸ nat ▸ nat ▸ nat ▸ nat)
draws P = draw upToᴱ upToᴸ (εˢ ▹ˢ at (there here)) (draw upToᴱ upToᴸ (εˢ ▹ˢ at (there (there (there here)))) (draw upToᴱ upToᴸ (εˢ ▹ˢ at (there (there here))) P))

target : Var (∅ ▸ nat ▸ nat ▸ nat ▸ nat) nat
target = there (there (there here))

accepted : Package widerᴱ widerᴸ
accepted = package (draws (test (at (there (there here)) ⊕ (at here ⊕ at here)) (at (there (there here))) (at here))) target refl (λ s γ → refl)

wrong : Package widerᴱ widerᴸ
wrong = package (draws (test (at (there here) ⊕ (at here ⊕ at here)) (at (there (there here))) (at here))) target refl (λ s γ → refl)
