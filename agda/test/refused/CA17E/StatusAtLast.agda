{-# OPTIONS --safe --cubical-compatible #-}

-- Exactly as many places as answers: the reader has them all, and isn't told. One more place tells it.
-- expect: UnequalTerms
-- because: nothing != just exhausted
module CA17E.StatusAtLast where

open import Kics.Base
open import Kics.Runtime
open import CA11J.Engines using (compressed)
open import CA11J.Streams
import CA10F.Workload as W
open import CA17E.Reader

told : read 4 _+_ 0 (stream-by compressed 2 (W.tree W.chain 2)) ≡ (3 , just exhausted)
told = refl

too-early : read 3 _+_ 0 (stream-by compressed 2 (W.tree W.chain 2)) ≡ (3 , just exhausted)
too-early = refl
