{-# OPTIONS --safe --cubical-compatible #-}

-- The last transition of a raise doesn't look at the items that it hands over: Agda sees
-- that the round goes on without knowing them. An opening that was put off until then
-- has to walk along the choices first, and nothing is known of those here.
-- expect: UnequalTerms
-- because: != running of type Phase
module CA17B.LooksAhead where

open import Kics.Base
open import Kics.Runtime
open import CA11F.Machine using (Item)
open import CA14G.Machine using (Waiting)
open import CA17B.Machine
import CA17B.Late as Late

accepted : {A : Set} (g : Nat) (vs : List A) (i : Item A) (k : List (Item A)) → phase (step (opening g vs [] i k)) ≡ running
accepted g vs i k = refl

refused : {A : Set} (g : Nat) (vs : List A) (w : Waiting A) (ws : List (Waiting A)) → Late.phase′ (Late.next (Late.late g vs 0 (w ∷ ws))) ≡ running
refused g vs w ws = refl
