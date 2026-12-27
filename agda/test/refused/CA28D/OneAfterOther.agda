{-# OPTIONS --safe --cubical-compatible #-}

-- The new ends followed by the kept paths aren't all paths in their order: here the path that is kept comes first. Where the finished path is the first one, both are the same.
-- expect: UnequalTerms
-- because: one-after-other (news 1 (stops 0 [] stops-first))
module CA28D.OneAfterOther where

open import Kics.Base
open import CA26G.Controls using (late)
open import CA26G.Update using (stops ; new-ends)
open import CA28D.Fused
open import CA28D.Controls

accepted : one-after-other (news 1 (stops 1 [] late)) ≡ new-ends (λ _ → true) 1 (stops 1 [] late)
accepted = refl

refused : one-after-other (news 1 (stops 0 [] stops-first)) ≡ new-ends (λ _ → true) 1 (stops 0 [] stops-first)
refused = refl
