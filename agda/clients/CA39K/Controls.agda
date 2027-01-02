{-# OPTIONS --safe --cubical-compatible #-}

module CA39K.Controls where

open import Kics.Base
open import CA27F.Union using (tuples)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (from-to)
open import CA31R.Tight using (upper-first)
open import CA32D.Many using (if-gaining)
open import CA36H.Carried using (glance)
open import CA37D.Client using (tail-of)
open import CA37D.Turns using (in-rotation)
open import CA37S.Controls using (plainly ; five)
open import CA38D.Cap using (capped)
open import CA38L.Controls using (three-alike ; module Alike ; module Late ; Shown)
open import CA39K.Right using (module End)

module A = End plainly if-gaining in-rotation (tail-of if-gaining (each tuples three-alike))
  three-alike upper-first nothing

one : List (Nat × CA36H.Carried.How)
one = (1 , glance) ∷ []

old : Shown.so-far (Alike.after one) ≡ from-to 1 3
old = refl

improved : A.final (Alike.client-after one) ≡ from-to 1 2
improved = refl

capped-alike : capped 0 (A.final (Alike.client-after one)) ≡ capped 0 (Shown.so-far (Alike.after one))
capped-alike = refl

module L = End plainly if-gaining in-rotation (tail-of if-gaining (each tuples five))
  five upper-first nothing

two : List (Nat × CA36H.Carried.How)
two = (2 , glance) ∷ one

last-alone : Shown.now (Late.after two) ≡ from-to 7 8
last-alone = refl

retained : L.final (Late.client-after two) ≡ from-to 8 8
retained = refl
