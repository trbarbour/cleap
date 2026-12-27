{-# OPTIONS --safe --cubical-compatible #-}

-- Both searches have one answer, and one goes on for a transition more. A caller that knows
-- the number 1, and so asks for one answer only, says that there is no difference within 3.
-- expect: UnequalTerms
-- because: nothing != just 3
module CA28S.OneProbe where

open import Kics.Base
open import Kics.Runtime
open import CA11J.Rounds using (more)
open import CA11J.RoundsCertified using (more-is)
open import CA11J.RoundsStores
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA25K.Probing
open import CA28S.Controls
open import CA28S.Pairs

opaque
  unfolding more more-is moreᶜ more-countedᶜ more-counted from-list

  accepted : fst (finds {list} {list} (with-change list 0 goes-on 1) (the-search list 0) (firsts counts 2 1 3)) ≡ just 3
  accepted = refl

  refused : fst (finds {list} {list} (with-change list 0 goes-on 1) (the-search list 0) (firsts counts 1 1 3)) ≡ just 3
  refused = refl
