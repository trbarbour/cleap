{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12E, the source declarations of the examples, and what the unchanged generator
-- makes of them. The registry extends the one of Kics.Examples.
module CA12E.Programs where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime
open import Kics.Examples hiding (one)
open import Link.Certify hiding (empty)

-- A test for zero, and a predecessor that fails at zero. Neither calls itself.
isNought : Nat → Nat
isNought zero    = 1
isNought (suc _) = 0

below : Nat → Nat
below zero    = failure
below (suc n) = n

-- Subtraction: a step hands the result of the step below to `below`, which matches and can
-- fail. `m` is fixed, and matched on nowhere. The matched argument comes last here ...
less : Nat → Nat → Nat
less m zero    = m
less m (suc n) = below (less m n)

-- ... and first here, with the other one in the step as well.
interleave : Nat → Nat → Nat
interleave zero    m = suc m
interleave (suc n) m = suc (m + interleave n m)

-- The arm for zero chooses, and the step doesn't.
ending : Nat → Nat → Nat
ending a zero    = coin ⁇ a
ending a (suc n) = suc (ending a n)

-- The step shares the result of the step below, which is one value.
sharing : Nat → Nat
sharing zero    = 1
sharing (suc n) = bind x ⇐ sharing n inn (x + x)

-- A match with a pair as its result.
halves : Nat → Nat → Pair
halves zero    m = pair 0 m
halves (suc n) m = pair (suc n) (m + n)

-- The same body but for the callee: `again` gives back what it gets, `other` ignores it and
-- draws a coin. Neither step has a choice in its text.
throughAgain throughOther : Nat → Nat
throughAgain zero    = 0
throughAgain (suc n) = suc (again (throughAgain n))
throughOther zero    = 0
throughOther (suc n) = suc (other (throughOther n))

-- Queries on an argument that holds a shared choice.
sharedWeigh sharedLess drawnThrough : Nat
sharedWeigh  = bind x ⇐ coin inn weigh x x
sharedLess   = bind x ⇐ coin inn less (suc x) x
drawnThrough = throughOther 1

unquoteDecl isNoughtᴸ isNoughtᴱ R-isNought = certify links (quote isNought) isNoughtᴸ isNoughtᴱ R-isNought
unquoteDecl belowᴸ belowᴱ R-below = certify R-isNought (quote below) belowᴸ belowᴱ R-below
unquoteDecl lessᴸ lessᴱ R-less = certify R-below (quote less) lessᴸ lessᴱ R-less
unquoteDecl interleaveᴸ interleaveᴱ R-interleave = certify R-less (quote interleave) interleaveᴸ interleaveᴱ R-interleave
unquoteDecl endingᴸ endingᴱ R-ending = certify R-interleave (quote ending) endingᴸ endingᴱ R-ending
unquoteDecl sharingᴸ sharingᴱ R-sharing = certify R-ending (quote sharing) sharingᴸ sharingᴱ R-sharing
unquoteDecl halvesᴸ halvesᴱ R-halves = certify R-sharing (quote halves) halvesᴸ halvesᴱ R-halves
unquoteDecl throughAgainᴸ throughAgainᴱ R-throughAgain = certify R-halves (quote throughAgain) throughAgainᴸ throughAgainᴱ R-throughAgain
unquoteDecl throughOtherᴸ throughOtherᴱ R-throughOther = certify R-throughAgain (quote throughOther) throughOtherᴸ throughOtherᴱ R-throughOther
unquoteDecl sharedWeighᴸ sharedWeighᴱ R-sharedWeigh = certify R-throughOther (quote sharedWeigh) sharedWeighᴸ sharedWeighᴱ R-sharedWeigh
unquoteDecl sharedLessᴸ sharedLessᴱ R-sharedLess = certify R-sharedWeigh (quote sharedLess) sharedLessᴸ sharedLessᴱ R-sharedLess
unquoteDecl drawnThroughᴸ drawnThroughᴱ R-drawnThrough = certify R-sharedLess (quote drawnThrough) drawnThroughᴸ drawnThroughᴱ R-drawnThrough

registered : Registry
registered = R-drawnThrough
