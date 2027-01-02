{-# OPTIONS --safe --cubical-compatible #-}

module CA39L.Controls where

open import Kics.Base
open import CA15C.Finite using (size)
open import CA30R.Ledger using (Limits; from-to)
open import CA36H.Carried using (glance)
open import CA38L.Controls using (Shown; module Four; module Told; module Alike)
open Shown

-- Show the actual count of queues, both readings and the number of
-- outstanding questions. A closed client can bypass the whole verdict.
view : Shown → Nat × Limits × Limits × Nat
view s = size (each-one s) , now s , by-sum s , owed s

before = Four.after ((4 , glance) ∷ [])
split = Four.after ((4 , glance) ∷ (1 , glance) ∷ [])
finished = Four.after ((4 , glance) ∷ (1 , glance) ∷ (1 , glance) ∷ [])
missing = Told.after ((7 , glance) ∷ [])
solved = Told.after ((7 , glance) ∷ (1 , glance) ∷ [])
copies = Alike.after ((1 , glance) ∷ [])

empty-bridge : (view before ≡ (1 , from-to 20 28 , from-to 20 28 , 2)) ×
  (view split ≡ (2 , from-to 20 28 , from-to 20 28 , 1))
empty-bridge = refl , refl

both-closed : (size (each-one finished) ≡ 2) ×
  (now finished ≡ from-to 24 24) × (now finished ≡ by-sum finished)
both-closed = refl , refl , refl

triple : (view missing ≡ (1 , from-to 7 9 , from-to 7 9 , 1)) ×
  (number missing ≡ nothing) × (number solved ≡ just 8) ×
  (now solved ≡ from-to 8 8) × (now solved ≡ by-sum solved)
triple = refl , refl , refl , refl , refl

-- Three occurrences of the identical zero-column image.
only-one : view copies ≡ (1 , from-to 1 3 , from-to 1 2 , 2)
only-one = refl
