{-# OPTIONS --safe --cubical-compatible #-}

-- With fuel 1 `upTo 2` finds one answer and leaves two. The stream says so at its end, with
-- compressed paths as with the list, and a client can't have it that nothing is missing.
-- The twin, with the right status, is accepted.
-- expect: UnequalTerms
-- because: cut != exhausted
module CA11J.CutUntold where

open import Kics.Base
open import Kics.Runtime
import CA10F.Workload as W
open import CA11J.Engines using (compressed)
open import CA11J.Streams

told : final (stream-by compressed 1 (W.tree W.chain 2)) ≡ cut
told = refl

untold : final (stream-by compressed 1 (W.tree W.chain 2)) ≡ exhausted
untold = refl
