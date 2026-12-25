{-# OPTIONS --safe --cubical-compatible #-}

-- A hidden bit that stays open counts twice. Hidden in the store, it counts once.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA15A.HiddenBeforeReading where

open import Kics.Base
open import CA14C.Program
open import CA14C.Project
open import CA14C.Controls using (first-bit)
open import CA13H.Store using (start)
open import CA13H.Query using (hide)
open import CA13H.Enumerate using (listed)
open import CA15A.Translate
open import CA15A.Solve

accepted : copies 1 (true , tt) (map (see 2 first-bit) (by-store 2 [])) ≡ completions 2 first-bit [] (true , tt)
accepted = refl

refused : copies 1 (true , tt) (map (row 1) (listed 1 (hide 1 1 (start 2)))) ≡ completions 2 first-bit [] (true , tt)
refused = refl
