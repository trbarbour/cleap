{-# OPTIONS --safe --cubical-compatible #-}

-- A walk that ends at a cut on the left loses the answer on the right. Its status is that of the right walk, so a
-- client that looks at the status alone wouldn't notice.
-- expect: UnequalTerms
-- because: yield 7 (done cut)
module CA16A.SkippedRight where

open import Kics.Base
open import Kics.Runtime
open import CA11J.Engines using (compressed)
open import CA11J.Streams
open import CA13A.Controls using (cut-then)
open import CA16A.Controls

status-is-right : final (Skipping.skipping 1 cut-then) ≡ final (stream-by compressed 1 cut-then)
status-is-right = refl

skipped : Skipping.skipping 1 cut-then ≡ stream-by compressed 1 cut-then
skipped = refl
