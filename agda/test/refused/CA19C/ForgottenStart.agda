{-# OPTIONS --safe --cubical-compatible #-}

-- A search that begins with a decision needs a note that begins with it.
-- expect: UnequalTerms
-- because: — != T of type Maybe Bool
module CA19C.ForgottenStart where

open import Kics.Base
open import Kics.Runtime using (search; answers; outcome; exhausted)
open import CA15B.Program using (none; leaf)
open import CA15B.Link using (tree)
open import CA18C.Controls
open import CA19C.Noted
open import CA19C.Controls

accepted : search 0 ((key x , true) ∷ []) (tree 3 key (noted 3 ⟪ — , T , — ⟫ (leaf (always true)))) ≡ outcome ((⟪ — , T , — ⟫ , always true) ∷ []) exhausted
accepted = refl

refused : search 0 ((key x , true) ∷ []) (tree 3 key (noted 3 (none 3) (leaf (always true)))) ≡ outcome ((⟪ — , T , — ⟫ , always true) ∷ []) exhausted
refused = refl
