{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19F, the queries and what the producer offers for them. All that `unquoteDecl`
-- introduces is generated.
module CA19F.Queries where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime hiding (run)
open import Kics.Examples
open import Link.Certify
open import Meaning.Demand hiding (join)
open import CA11H.Workload using (minus; settled; coin-links; change; redrawn)
open import CA18B.Fee using (withFee; R-withFee)
open import CA18B.Forgiving using (forgiving; R-forgiving)
open import CA19F.Package
open import CA19F.HandOver

------------------------------------------------------------------------
-- Three draws, and the second one depends on the first. `x` and `y` come once and twice,
-- `z` three times, with one unit more. The target is the second parameter.
bundle : Nat → Nat → Nat → Pair
bundle b t c = bind x ⇐ upTo b inn (bind y ⇐ upTo x inn (bind z ⇐ upTo c inn
  settled (minus t ((x + suc (y + y)) + (z + (z + z)))) (pair (x + y) z)))

-- `change` in a wider context: a parameter `u` and a draw `w` that nothing uses. So every
-- reference has another number.
wider : Nat → Nat → Nat → Nat → Pair
wider t u b c = bind x ⇐ upTo b inn (bind w ⇐ upTo u inn (bind y ⇐ upTo c inn settled (minus t (x + (y + y))) (pair x y)))

-- A number that is computed from two others, by a function with two arguments that treats
-- them differently. It has no choice of its own and repeats the keys of `x`.
weighed-in : Nat → Nat → Pair
weighed-in b t = bind x ⇐ upTo b inn (bind y ⇐ weigh x (x + 1) inn settled (minus t (y + x)) (pair x y))

-- A draw that fails. So the target doesn't show in the tree, for any arguments.
never : Nat → Nat
never _ = failure

unpaid : Nat → Nat → Pair
unpaid t u = bind x ⇐ never t inn settled (minus t x) (pair x x)

-- A product isn't a sum.
_×ⁿ_ : Nat → Nat → Nat
zero  ×ⁿ n = 0
suc m ×ⁿ n = (m ×ⁿ n) + n

area : Nat → Nat → Nat → Pair
area t b c = bind x ⇐ upTo b inn (bind y ⇐ upTo c inn settled (minus t (x ×ⁿ y)) (pair x y))

-- The target is drawn.
drawn-target : Nat → Nat → Pair
drawn-target b c = bind x ⇐ upTo b inn (bind y ⇐ upTo c inn settled (minus x (y + y)) (pair x y))

-- No test
free-pair : Nat → Nat → Pair
free-pair b c = bind x ⇐ upTo b inn (bind y ⇐ upTo c inn pair x y)

unquoteDecl bundleᴸ bundleᴱ R-bundle = certify coin-links (quote bundle) bundleᴸ bundleᴱ R-bundle
unquoteDecl weighed-inᴸ weighed-inᴱ R-weighed-in = certify R-bundle (quote weighed-in) weighed-inᴸ weighed-inᴱ R-weighed-in
unquoteDecl widerᴸ widerᴱ R-wider = certify R-weighed-in (quote wider) widerᴸ widerᴱ R-wider
unquoteDecl neverᴸ neverᴱ R-never = certify R-wider (quote never) neverᴸ neverᴱ R-never
unquoteDecl unpaidᴸ unpaidᴱ R-unpaid = certify R-never (quote unpaid) unpaidᴸ unpaidᴱ R-unpaid
unquoteDecl ×ᴸ ×ᴱ R-× = certify R-unpaid (quote _×ⁿ_) ×ᴸ ×ᴱ R-×
unquoteDecl areaᴸ areaᴱ R-area = certify R-× (quote area) areaᴸ areaᴱ R-area
unquoteDecl drawn-targetᴸ drawn-targetᴱ R-drawn = certify R-area (quote drawn-target) drawn-targetᴸ drawn-targetᴱ R-drawn
unquoteDecl free-pairᴸ free-pairᴱ R-free = certify R-drawn (quote free-pair) free-pairᴸ free-pairᴱ R-free

------------------------------------------------------------------------
-- The offers. The first two are for CA18B's queries, without anything written for them.

unquoteDecl change-offer = hand-over R-free (quote change) change-offer
unquoteDecl fee-offer = hand-over R-withFee (quote withFee) fee-offer
unquoteDecl bundle-offer = hand-over R-free (quote bundle) bundle-offer
unquoteDecl weighed-offer = hand-over R-free (quote weighed-in) weighed-offer
unquoteDecl wider-offer = hand-over R-free (quote wider) wider-offer
unquoteDecl unpaid-offer = hand-over R-free (quote unpaid) unpaid-offer

unquoteDecl area-offer = hand-over R-free (quote area) area-offer
unquoteDecl drawn-offer = hand-over R-free (quote drawn-target) drawn-offer
unquoteDecl free-offer = hand-over R-free (quote free-pair) free-offer
unquoteDecl redrawn-offer = hand-over R-free (quote redrawn) redrawn-offer
unquoteDecl forgiving-offer = hand-over R-forgiving (quote forgiving) forgiving-offer
