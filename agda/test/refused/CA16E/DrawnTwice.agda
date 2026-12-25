{-# OPTIONS --safe --cubical-compatible #-}

-- One draw that is read twice stays one draw. The term with two draws is another one.
-- expect: UnequalTerms
-- because: rename (to turn) Straight.oneDraw ≡ Turned.twoDraws
module CA16E.DrawnTwice where

open import Kics.Base
open import CA16E.Rename
open import CA16E.Expected
open import CA16E.Agree

control : rename (to turn) Straight.oneDraw ≡ Turned.oneDraw
control = refl

refused : rename (to turn) Straight.oneDraw ≡ Turned.twoDraws
refused = refl
