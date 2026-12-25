{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA16E, the finite checks of the generator. The four further declarations and the ten
-- with rotated parameters have the handwritten terms. The program of a rotated declaration is
-- that of the original one, for every supply and all arguments.
module CA16E.Programs where

open import Kics.Base
open import Kics.Runtime using (Supply)
open import Kics.Types using (Natᴸ; Pairᴸ)
open import Link.Certify
open import CA13F.Look
import CA13F.Binders as Original
open import CA16E.Expected using (module Straight; module Turned)
open import CA16E.Regression
open import CA16E.Further
import CA16E.Rotated as Rotated
open Rotated using (rotated-links; rotated)

------------------------------------------------------------------------
-- The terms, against those written by hand

deep-term : termFor rotated-links deep ≡ Straight.deep
deep-term = refl
oneDraw-term : termFor rotated-links oneDraw ≡ Straight.oneDraw
oneDraw-term = refl
twoDraws-term : termFor rotated-links twoDraws ≡ Straight.twoDraws
twoDraws-term = refl
passed-term : termFor rotated-links passed ≡ Straight.passed
passed-term = refl

rotated-ignoring-term : termFor rotated-links Rotated.ignoring ≡ Turned.ignoring
rotated-ignoring-term = refl
rotated-asking-term : termFor rotated-links Rotated.asking ≡ Turned.asking
rotated-asking-term = refl
rotated-unread-term : termFor rotated-links Rotated.unread ≡ Turned.unread
rotated-unread-term = refl
rotated-drawn-term : termFor rotated-links Rotated.drawn ≡ Turned.drawn
rotated-drawn-term = refl
rotated-renamed-term : termFor rotated-links Rotated.renamed ≡ Turned.renamed
rotated-renamed-term = refl
rotated-inside-term : termFor rotated-links Rotated.inside ≡ Turned.inside
rotated-inside-term = refl
rotated-deep-term : termFor rotated-links Rotated.deep ≡ Turned.deep
rotated-deep-term = refl
rotated-oneDraw-term : termFor rotated-links Rotated.oneDraw ≡ Turned.oneDraw
rotated-oneDraw-term = refl
rotated-twoDraws-term : termFor rotated-links Rotated.twoDraws ≡ Turned.twoDraws
rotated-twoDraws-term = refl
rotated-passed-term : termFor rotated-links Rotated.passed ≡ Turned.passed
rotated-passed-term = refl

------------------------------------------------------------------------
-- The programs. The places of the draws don't depend on the order of the parameters.

private
  straightened : (Supply → Natᴸ → Natᴸ → Natᴸ → Pairᴸ) → Supply → Natᴸ → Natᴸ → Natᴸ → Pairᴸ
  straightened f s t b c = f s c t b

rotated-ignoring-program : straightened (programFor rotated-links Rotated.ignoring) ≡ Original.ignoringᴸ
rotated-ignoring-program = refl
rotated-asking-program : straightened (programFor rotated-links Rotated.asking) ≡ Original.askingᴸ
rotated-asking-program = refl
rotated-unread-program : straightened (programFor rotated-links Rotated.unread) ≡ Original.unreadᴸ
rotated-unread-program = refl
rotated-drawn-program : straightened (programFor rotated-links Rotated.drawn) ≡ Original.drawnᴸ
rotated-drawn-program = refl
rotated-renamed-program : straightened (programFor rotated-links Rotated.renamed) ≡ Original.renamedᴸ
rotated-renamed-program = refl
rotated-inside-program : straightened (programFor rotated-links Rotated.inside) ≡ Original.insideᴸ
rotated-inside-program = refl
rotated-deep-program : straightened (programFor rotated-links Rotated.deep) ≡ deepᴸ
rotated-deep-program = refl
rotated-oneDraw-program : straightened (programFor rotated-links Rotated.oneDraw) ≡ oneDrawᴸ
rotated-oneDraw-program = refl
rotated-twoDraws-program : straightened (programFor rotated-links Rotated.twoDraws) ≡ twoDrawsᴸ
rotated-twoDraws-program = refl
rotated-passed-program : straightened (programFor rotated-links Rotated.passed) ≡ passedᴸ
rotated-passed-program = refl

------------------------------------------------------------------------
-- The regression test, passed by the generator as it is, in both orders

private
  every : {A : Set} → A → List A
  every a = a ∷ a ∷ a ∷ a ∷ a ∷ a ∷ a ∷ a ∷ a ∷ a ∷ []

in-order-right : verdicts (0 , 2 , 1) in-order ≡ every right
in-order-right = refl
in-order-runs : runs (0 , 2 , 1) in-order ≡ every true
in-order-runs = refl
rotated-right : verdicts (1 , 0 , 2) rotated ≡ every right
rotated-right = refl
rotated-runs : runs (1 , 0 , 2) rotated ≡ every true
rotated-runs = refl
