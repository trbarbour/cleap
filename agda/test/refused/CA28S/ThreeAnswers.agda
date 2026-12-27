{-# OPTIONS --safe --cubical-compatible #-}

-- After its first transition a search holds two subtrees. Two answers in turn use them up, so
-- the last change can add one answer for n = 1, and not two.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA28S.ThreeAnswers where

open import Kics.Base
open import Kics.Runtime
open import CA11J.RoundsStores using (list; SessionIn)
open import CA27J.Fresh using (fresh)

accepted : SessionIn list Nat
accepted = fresh list (just 7 ∷ just 7 ∷ []) tt tt

refused : SessionIn list Nat
refused = fresh list (just 7 ∷ just 7 ∷ just 7 ∷ []) tt tt
