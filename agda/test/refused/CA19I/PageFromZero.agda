{-# OPTIONS --safe --cubical-compatible #-}

-- An answer of the second page, looked up at its place in the page alone, without the length
-- of the first page. The order has the same value there, (2 , 0), with another word.
-- expect: UnequalTerms
-- because: false != true
module CA19I.PageFromZero where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import CA11F.Machine using (length)
open import CA11J.Controls using (draws)
open import CA11J.RoundsStores using (compressed)
open import CA18A.Occurrences using (_‼_; place)
open import CA19I.Controls
open import CA19I.Stores

opaque
  unfolding later-place

  own-place : place (page₂ compressed draws 0 (of 2) (of 3)) in-later ≡ 1
  own-place = refl

accepted : at-place 0 (length (page₁ compressed draws 0 (of 2) (of 3)) + place (page₂ compressed draws 0 (of 2) (of 3)) in-later) ≡ just (branches (origin₂ compressed draws 0 (of 2) (of 3) in-later))
accepted = trans (cong (at-place 0) later-place) (trans (fst (snd from-0)) (sym (cong just later-word)))

refused : at-place 0 (place (page₂ compressed draws 0 (of 2) (of 3)) in-later) ≡ just (branches (origin₂ compressed draws 0 (of 2) (of 3) in-later))
refused = trans (cong (at-place 0) own-place) (trans (fst from-0) (sym (cong just later-word)))
