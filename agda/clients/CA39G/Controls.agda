{-# OPTIONS --safe --cubical-compatible #-}

module CA39G.Controls where

open import Kics.Base
open import CA13H.Language using (_is_; _≢_; _≐_)
open import CA27F.Union using (Block; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (from-to; Limits)
open import CA32D.Many using (if-gaining)
open import CA32E.Apart using (by-position)
open import CA32E.Ready using (module Zeros; all-pairs)
open import CA35E.Controls using (three; x; y; z)
open import CA37G.Packed using (started)
open import CA37R.Parts using (going; shut; pay; together; seen; direct; whole; paid-in-all; parts)
open import CA38R.First
open import CA15C.Finite using (size)

-- CA38R's four blocks have six rows. The two missing rows have x = 1 and z = 0.
four : Family (Block 3) 4
four = (((tt , three (y is false ∷ x is false ∷ [])) , three (x ≢ y ∷ x ≐ z ∷ [])) ,
  three (z ≐ x ∷ [])) , three (x is false ∷ [])

other : Block 3
other = three (x is true ∷ z is false ∷ [])

six : Family (Block 3) 6
six = (four , other) , other

-- Force a one-unit difference in isolation. The artificial first part
-- has two identical two-row blocks. No ledger or cap is assumed here.
last = going (started 0 12 four)
pair = going (started 2 4 ((tt , other) , other))
closed = shut {3} (from-to 2 2)

eight : together (pay 9 (pair ∷ last ∷ [])) ≡ from-to 7 9
eight = refl

nine : together (pay 9 (closed ∷ last ∷ [])) ≡ from-to 6 8
nine = refl

module RunSix = Run if-gaining six (each tuples six) (Zeros.proved by-position six (all-pairs 6)) nothing

probe : Cap → Nat → Limits × Nat × Nat
probe c g = inspect (RunSix.run client-first c g)
  where
  inspect : Outcome 3 6 → Limits × Nat × Nat
  inspect o@(handed qs _ k) = limits-at o , size qs , paid-in-all (parts k)
  inspect o = limits-at o , 0 , spent o

open import CA36D.Regions using (regions)
regions-at : Nat → Nat
regions-at g = size (regions (RunSix.Client.its-ledger (RunSix.ordinarily g)))
