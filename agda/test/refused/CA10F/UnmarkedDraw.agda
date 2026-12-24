{-# OPTIONS --safe --cubical-compatible #-}

-- Two draws from one number have to be marked: without `fresh` they could come from a `let` that was meant to share.
-- expect: GenericDocError
-- because: a call that can choose occurs more than once
module CA10F.UnmarkedDraw where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime
open import Kics.Examples
open import Link.Certify

marked unmarked : Nat → Pair
marked   n = pair (upTo n) (upTo (fresh (upTo n)))
unmarked n = pair (upTo n) (upTo (upTo n))

unquoteDecl markedᴸ markedᴱ R-marked = certify links (quote marked) markedᴸ markedᴱ R-marked          -- accepted
unquoteDecl unmarkedᴸ unmarkedᴱ R-unmarked = certify R-marked (quote unmarked) unmarkedᴸ unmarkedᴱ R-unmarked
