{-# OPTIONS --safe --cubical-compatible #-}

-- A last line without its end isn't a line. With the end it is (`CA38J.Controls.earlier`).
-- expect: UnequalTerms
-- because: [] != first-page
module CA38J.WithoutItsEnd where

open import Kics.Base
open import CA37I.Adapter using (old)
open import CA38J.Controls using (chars; first-page)
open import CA38J.Lines

is-read : read-all old (chars "0,1 | 20 cut") ≡ found (first-page ∷ []) (unfinished [])
is-read = refl
