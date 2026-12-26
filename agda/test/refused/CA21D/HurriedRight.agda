{-# OPTIONS --safe --cubical-compatible #-}

-- The checker that gives up out of allowance, offered with the proof for the right one.
-- expect: UnequalTerms
-- because: CA21D.Controls.give-up w
module CA21D.HurriedRight where

open import Kics.Base
open import CA11J.Rounds using (Session)
open import CA12A.Controls using (deep)
open import CA20J.Checkpoint using (having-spent; resume)
open import CA21D.Checking
open import CA21D.Controls hiding (refused)
open import CA21D.Right

accepted : (w : Nat) (x : Maybe (List Nat × Session Nat)) → answered 1 deep 3 (continue w three) ≡ just x → x ≡ resume {first = 1} {t = deep} (having-spent 3)
accepted w = never-wrong 1 deep 3 (w ∷ [])

refused : (w : Nat) (x : Maybe (List Nat × Session Nat)) → answered 1 deep 3 (hurried w three) ≡ just x → x ≡ resume {first = 1} {t = deep} (having-spent 3)
refused w = never-wrong 1 deep 3 (w ∷ [])
