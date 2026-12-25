{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19F: the tree of `unpaid` fits the wrong target too, so the tree equation is
-- accepted in both. The term equation refuses the wrong one.
-- expect: UnequalTerms
-- because: when checking that the expression refl has type
module CA19F.HiddenTarget where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import Kics.Examples using (upToᴱ; upToᴸ)
open import Meaning.Demand hiding (join)
open import CA18B.Syntax using (at; up; _⊕_)
open import CA19F.Program
open import CA19F.Package
open import CA19F.Queries
open import CA19F.Controls using (unpaid-program; right-target; wrong-target; both-fit)

accepted : Package unpaidᴱ unpaidᴸ
accepted = package unpaid-program right-target refl (λ s γ → fst (both-fit s γ))

wrong : Package unpaidᴱ unpaidᴸ
wrong = package unpaid-program wrong-target refl (λ s γ → snd (both-fit s γ))
