{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36H: the same block four times. The four triples alone don't close what is carried, though the fresh test names the four already.
-- expect: UnequalTerms
-- because: !=
module CA36H.PairsComeFirst where

open import Kics.Base
open import CA32P.Escape using (six-pairs ; four-triples ; p₁ ; p₂ ; p₃ ; p₄)
open import CA35D.Controls using (four-times)
open import CA35D.Triples using (four)
open import CA36H.Carried
open import CA36H.Controls

accepted : followed-by four-times ((four-triples , glance) ∷ (six-pairs , glance) ∷ []) ≡ never (four p₁ p₂ p₃ p₄)
accepted = refl

refused : followed-by four-times ((four-triples , glance) ∷ []) ≡ never (four p₁ p₂ p₃ p₄)
refused = refl
