{-# OPTIONS --safe --cubical-compatible #-}

-- A failure of the list itself is no cell, unlike a cell whose fields both fail.
-- expect: UnequalTerms
-- because: !=< ⊥
module CA13G.SpineAsCell where

open import Kics.Base
open import Kics.Runtime
open import CA13G.Source
open import CA13G.Cases

control : failedBoth ⇓ˡ constructorᵖ cell
control = tt , tt

wrong : failˡ ⇓ˡ constructorᵖ cell
wrong = tt , tt
