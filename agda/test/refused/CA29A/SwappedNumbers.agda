{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29A: `bundle` takes its bound first and then its target. The source term has them in
-- that order, and this program exchanges them. `CA29A.Controls` shows that the answers differ.
-- expect: UnequalTerms
-- because: t != b of type Nat
module CA29A.SwappedNumbers where

open import Kics.Base
open import Kics.Runtime
open import Link.Places using (Translates)
open import Meaning.Demand hiding (join)
open import CA29A.Clients

accepted : (b t c : Nat) → Translates (Bundle.source-of b t c) (Bundle.program b t c)
accepted = Bundle.translated bundleᵗ

wrong : (b t c : Nat) → Translates (Bundle.source-of b t c) (Bundle.program t b c)
wrong b t c = Bundle.translated bundleᵗ b t c
