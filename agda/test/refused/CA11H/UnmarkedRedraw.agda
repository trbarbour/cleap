{-# OPTIONS --safe --cubical-compatible #-}

-- The mistake of `redrawn` has to be asked for: without `fresh`, the second draw is refused, since it might come from a `let`.
-- expect: GenericDocError
-- because: a call that can choose occurs more than once
module CA11H.UnmarkedRedraw where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime
open import Kics.Examples
open import Link.Certify
open import CA11H.Workload

marked unmarked : Nat → Nat → Pair
marked   t b = bind x ⇐ upTo b inn settled (minus t (fresh (upTo b))) (pair x x)
unmarked t b = bind x ⇐ upTo b inn settled (minus t (upTo b)) (pair x x)

unquoteDecl markedᴸ markedᴱ R-marked = certify coin-links (quote marked) markedᴸ markedᴱ R-marked          -- accepted
unquoteDecl unmarkedᴸ unmarkedᴱ R-unmarked = certify R-marked (quote unmarked) unmarkedᴸ unmarkedᴱ R-unmarked
