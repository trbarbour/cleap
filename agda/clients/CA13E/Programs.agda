{-# OPTIONS --safe --cubical-compatible #-}

-- Recursions whose steps choose, in a registry of their own. Together with `upTo` and
-- `shared` they have the call at every kind of place that CA13E.Step describes.
module CA13E.Programs where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime
open import Kics.Examples
open import Link.Certify

-- The call in the body of a binding, as the second argument of `_+_`.
tally : Nat → Nat
tally zero    = 0
tally (suc n) = bind x ⇐ coin inn (x + tally n)

-- The call under a constructor, in the first alternative. The other argument stays as it is.
spread : Nat → Nat → Nat
spread a zero    = a
spread a (suc n) = suc (spread a n) ⁇ (a + coin)

-- The call inside two others, beside a part that chooses.
mixed : Nat → Nat
mixed zero    = coin
mixed (suc n) = double (mixed n) + coin

-- The call in either field of a pair.
first second : Nat → Nat
pairing : Pair → Nat
pairing _ = 1
first zero    = 0
first (suc n) = pairing (pair (first n) coin)
second zero    = 0
second (suc n) = pairing (pair coin (second n))

-- Both arms choose.
ends : Nat → Nat
ends zero    = 0 ⁇ 1
ends (suc n) = 2 ⁇ ends n

unquoteDecl tallyᴸ tallyᴱ R-tally = certify links (quote tally) tallyᴸ tallyᴱ R-tally
unquoteDecl spreadᴸ spreadᴱ R-spread = certify R-tally (quote spread) spreadᴸ spreadᴱ R-spread
unquoteDecl mixedᴸ mixedᴱ R-mixed = certify R-spread (quote mixed) mixedᴸ mixedᴱ R-mixed
unquoteDecl pairingᴸ pairingᴱ R-pairing = certify R-mixed (quote pairing) pairingᴸ pairingᴱ R-pairing
unquoteDecl firstᴸ firstᴱ R-first = certify R-pairing (quote first) firstᴸ firstᴱ R-first
unquoteDecl secondᴸ secondᴱ R-second = certify R-first (quote second) secondᴸ secondᴱ R-second
unquoteDecl endsᴸ endsᴱ R-ends = certify R-second (quote ends) endsᴸ endsᴱ R-ends

steps : Registry
steps = R-ends
