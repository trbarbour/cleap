{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19F: the package of `bundle` with another parameter as its target.
-- expect: UnequalTerms
-- because: (there here) != here
module CA19F.SwappedTarget where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import Kics.Examples using (upToᴱ; upToᴸ)
open import Meaning.Demand hiding (join)
open import CA18B.Syntax using (at; up; _⊕_)
open import CA19F.Program
open import CA19F.Package
open import CA19F.Queries
open import CA19F.Controls using (the)

accepted : Package bundleᴱ bundleᴸ
accepted = package (Package.program (the bundle-offer tt)) (there here) refl (λ s γ → refl)

wrong : Package bundleᴱ bundleᴸ
wrong = package (Package.program (the bundle-offer tt)) here refl (λ s γ → refl)
