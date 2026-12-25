{-# OPTIONS --safe --cubical-compatible #-}

-- Equal programs don't make equal terms: this exchange of two binders is seen by syntax alone.
-- expect: UnequalTerms
-- because: levelᴱ ≡ CA13F.Mistaken.level-exchangedᴱ
module CA13F.SilentExchange where

open import Kics.Base
open import CA13F.Look
open import CA13F.Mistaken using (mistaken-links; level; level-exchanged)

accepted : programFor mistaken-links level ≡ programFor mistaken-links level-exchanged
accepted = refl

refused : termFor mistaken-links level ≡ termFor mistaken-links level-exchanged
refused = refl
