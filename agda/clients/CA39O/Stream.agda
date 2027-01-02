{-# OPTIONS --safe --cubical-compatible #-}

module CA39O.Stream where

open import Kics.Base
open import CA38O.Check
open import CA37O.Bounded using (after)

-- The external framer emits a boundary separately from the character codes.
data Cursor : Set where
  draining : Cursor
  live : Nat → State → Cursor

start : Nat → Cursor
start l = live l in-task

finish : Nat → Cursor → Verdict
finish _ draining = too-long
finish d (live _ s) = ending d s

close : Nat → Nat → Cursor → Verdict × Cursor
close l d q = finish d q , start l

feed : Nat → Cursor → List Nat → Cursor
feed d draining _ = draining
feed d (live l s) [] = live l s
feed d (live zero s) (_ ∷ _) = draining
feed d (live (suc l) s) (c ∷ cs) =
  let next = step d s c in after (known d next) (feed d (live l next) cs)
