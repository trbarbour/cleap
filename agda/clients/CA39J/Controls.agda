{-# OPTIONS --safe --cubical-compatible #-}

module CA39J.Controls where

open import Kics.Base
open import Kics.Runtime using (cut)
open import Agda.Builtin.String using (primStringToList)
open import CA22M.Client using (answered)
open import CA36I.Layouts using (sum-first; bare; _in-notation_)
open import CA38J.Lines
open import CA39J.Replace

old = sum-first in-notation bare
tail = primStringToList "0,1 "
next = primStringToList "0,1 | 20 cut\n"
page = line (answered ((0 , 1) ∷ []) 20 cut)
double = line (answered ((0 , 1) ∷ (0 , 1) ∷ []) 20 cut)

discarded : recover old tail ≡ just ([] , tail)
discarded = refl

glued : read-all old (tail ++ next) ≡ found (double ∷ []) (unfinished [])
glued = refl

once : read-all old next ≡ found (page ∷ []) (unfinished [])
once = refl

bad-record : recover old (primStringToList "x\n") ≡ nothing
bad-record = refl

safe-append : resume old tail (page ∷ []) ≡ just next
safe-append = refl
