{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA16E: the ten forms again, with their parameters in the order c, t, b. The bodies are
-- those of CA13F.Binders and Further, letter for letter. As in Further, no lemma stands here.
module CA16E.Rotated where

open import Kics.Base
open import Kics.Source
open import Kics.Examples
open import Link.Certify
open import CA13F.Look
open import CA16E.Expected using (module Straight; module Turned)
open import CA16E.Further using (latter; further-links)
open import CA16E.Regression

ignoring asking unread drawn renamed inside deep oneDraw twoDraws passed : Nat → Nat → Nat → Pair
ignoring c t b = bind x ⇐ failure inn (bind y ⇐ upTo c inn pair y t)
asking   c t b = bind x ⇐ failure inn (bind y ⇐ upTo c inn pair y x)
unread   c t b = bind x ⇐ upTo b inn (bind y ⇐ 2 inn pair y t)
drawn    c t b = bind x ⇐ upTo b inn (bind y ⇐ upTo c inn pair x y)
renamed  c t b = bind x ⇐ t inn (bind y ⇐ c inn pair y x)
inside   c t b = bind x ⇐ (bind z ⇐ upTo b inn (z + z)) inn (bind y ⇐ upTo c inn pair y (x + t))
deep     c t b = bind x ⇐ t inn (bind y ⇐ upTo b inn (bind z ⇐ x + c inn pair (z + b) (y + x)))
oneDraw  c t b = bind x ⇐ t inn (bind y ⇐ upTo b inn pair (y + x) (y + c))
twoDraws c t b = bind x ⇐ t inn pair (fresh (upTo b) + x) (fresh (upTo b) + c)
passed   c t b = bind x ⇐ upTo c inn pair (latter failure t) (x + b)

unquoteDecl ignoringᴸ ignoringᴱ R₁ = certify further-links (quote ignoring) ignoringᴸ ignoringᴱ R₁
unquoteDecl askingᴸ askingᴱ R₂ = certify R₁ (quote asking) askingᴸ askingᴱ R₂
unquoteDecl unreadᴸ unreadᴱ R₃ = certify R₂ (quote unread) unreadᴸ unreadᴱ R₃
unquoteDecl drawnᴸ drawnᴱ R₄ = certify R₃ (quote drawn) drawnᴸ drawnᴱ R₄
unquoteDecl renamedᴸ renamedᴱ R₅ = certify R₄ (quote renamed) renamedᴸ renamedᴱ R₅
unquoteDecl insideᴸ insideᴱ R₆ = certify R₅ (quote inside) insideᴸ insideᴱ R₆
unquoteDecl deepᴸ deepᴱ R₇ = certify R₆ (quote deep) deepᴸ deepᴱ R₇
unquoteDecl oneDrawᴸ oneDrawᴱ R₈ = certify R₇ (quote oneDraw) oneDrawᴸ oneDrawᴱ R₈
unquoteDecl twoDrawsᴸ twoDrawsᴱ R₉ = certify R₈ (quote twoDraws) twoDrawsᴸ twoDrawsᴱ R₉
unquoteDecl passedᴸ passedᴱ R₁₀ = certify R₉ (quote passed) passedᴸ passedᴱ R₁₀

rotated-links : Registry
rotated-links = R₁₀

-- To be asked with c, t, b
rotated : List Case
rotated =
    case Turned.ignoring (termFor rotated-links ignoring) ignoringᴸ
  ∷ case Turned.asking (termFor rotated-links asking) askingᴸ
  ∷ case Turned.unread (termFor rotated-links unread) unreadᴸ
  ∷ case Turned.drawn (termFor rotated-links drawn) drawnᴸ
  ∷ case Turned.renamed (termFor rotated-links renamed) renamedᴸ
  ∷ case Turned.inside (termFor rotated-links inside) insideᴸ
  ∷ case Turned.deep (termFor rotated-links deep) deepᴸ
  ∷ case Turned.oneDraw (termFor rotated-links oneDraw) oneDrawᴸ
  ∷ case Turned.twoDraws (termFor rotated-links twoDraws) twoDrawsᴸ
  ∷ case Turned.passed (termFor rotated-links passed) passedᴸ ∷ []
