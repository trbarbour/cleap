{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA16E: four further forms beside the six of CA13F.Binders, with the parameters in the
-- same order, t, b, c. No lemma stands here, so that agda/ca16e/faults.sh can ask a faulty
-- generator for all of them.
module CA16E.Further where

open import Kics.Base
open import Kics.Source
open import Kics.Examples
open import Link.Certify
open import CA13F.Look
import CA13F.Spec as Spec
open import CA13F.Binders
open import CA16E.Expected using (module Straight; module Turned)
open import CA16E.Regression

latter : Nat → Nat → Nat
latter a b = b

deep oneDraw twoDraws passed : Nat → Nat → Nat → Pair
deep     t b c = bind x ⇐ t inn (bind y ⇐ upTo b inn (bind z ⇐ x + c inn pair (z + b) (y + x)))
oneDraw  t b c = bind x ⇐ t inn (bind y ⇐ upTo b inn pair (y + x) (y + c))
twoDraws t b c = bind x ⇐ t inn pair (fresh (upTo b) + x) (fresh (upTo b) + c)
passed   t b c = bind x ⇐ upTo c inn pair (latter failure t) (x + b)

unquoteDecl latterᴸ latterᴱ R₀ = certify binder-links (quote latter) latterᴸ latterᴱ R₀
unquoteDecl deepᴸ deepᴱ R₁ = certify R₀ (quote deep) deepᴸ deepᴱ R₁
unquoteDecl oneDrawᴸ oneDrawᴱ R₂ = certify R₁ (quote oneDraw) oneDrawᴸ oneDrawᴱ R₂
unquoteDecl twoDrawsᴸ twoDrawsᴱ R₃ = certify R₂ (quote twoDraws) twoDrawsᴸ twoDrawsᴱ R₃
unquoteDecl passedᴸ passedᴱ R₄ = certify R₃ (quote passed) passedᴸ passedᴱ R₄
further-links : Registry
further-links = R₄

-- The six and the four, to be asked with t, b, c
in-order : List Case
in-order =
    case Spec.ignoring (termFor further-links ignoring) ignoringᴸ
  ∷ case Spec.asking (termFor further-links asking) askingᴸ
  ∷ case Spec.unread (termFor further-links unread) unreadᴸ
  ∷ case Spec.drawn (termFor further-links drawn) drawnᴸ
  ∷ case Spec.renamed (termFor further-links renamed) renamedᴸ
  ∷ case Spec.inside (termFor further-links inside) insideᴸ
  ∷ case Straight.deep (termFor further-links deep) deepᴸ
  ∷ case Straight.oneDraw (termFor further-links oneDraw) oneDrawᴸ
  ∷ case Straight.twoDraws (termFor further-links twoDraws) twoDrawsᴸ
  ∷ case Straight.passed (termFor further-links passed) passedᴸ ∷ []
