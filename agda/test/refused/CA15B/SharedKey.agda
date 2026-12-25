{-# OPTIONS --safe --cubical-compatible #-}

-- Two bits with one key, so the search takes one for the other.
-- expect: UnequalTerms
-- because: of type ⊤ ⊎ Var 1
module CA15B.SharedKey where

open import Kics.Base
open import Kics.Bag using (from)
open import Kics.Runtime hiding (run ; _≤_)
open import CA15B.Program
open import CA15B.Regions
open import CA15B.Count
open import CA15B.Link
open import CA15B.Later
open import CA15B.Controls

accepted : (f : Nat) → search f [] (tree 2 key eager-and) ≡ reported (paths 2 f (none 2) eager-and)
accepted f = from-start 2 key key-distinct f eager-and

refused : (f : Nat) → search f [] (tree 2 shared eager-and) ≡ reported (paths 2 f (none 2) eager-and)
refused f = from-start 2 shared (λ { (inl _) (inl _) _ → refl ; (inr (inl _)) (inr (inl _)) _ → refl ; (inl _) (inr (inl _)) _ → refl ; (inr (inl _)) (inl _) _ → refl }) f eager-and
