{-# OPTIONS --safe --cubical-compatible #-}

-- The threshold isn't a cap: a kept round holds up to twice as many subtrees.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA17C.OnlyThreshold where

open import Kics.Base
open import Kics.Runtime
open import CA14G.Machine using (module Keep)
open import CA17C.Controls
open import CA17C.Held
open import CA17C.Switch

second third : State (Tree Nat) Nat
second = snd (collect itself [] (resume itself [] 100 (next itself [] 2 (snd (collect itself [] (resume itself [] 100 (start itself [] 0 full)))))))
third  = next itself [] 2 second

accepted : held third ≤ 2 + 2
accepted = tt

refused : held third ≤ 2
refused = tt
