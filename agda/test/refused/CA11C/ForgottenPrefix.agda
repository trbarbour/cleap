{-# OPTIONS --safe --cubical-compatible #-}

-- A split that leaves the common bits out of its label loses both keys. Keys that
-- differ in the first bit don't show it.
-- expect: UnequalTerms
-- because: nothing != just false
module CA11C.ForgottenPrefix where

open import Kics.Base
open import CA11C.Compressed
open import CA11C.Controls

kept : at (put even true (put odd false leaf)) odd ≡ just false
kept = refl

no-common-bits : at (forgetful (false ∷ []) true (put (true ∷ []) false leaf)) (true ∷ []) ≡ just false
no-common-bits = refl

forgotten : at (forgetful even true (put odd false leaf)) odd ≡ just false
forgotten = refl
