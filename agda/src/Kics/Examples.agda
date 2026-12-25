{-# OPTIONS --safe --cubical-compatible #-}

-- Ordinary source declarations and what is GENERATED from them: everything
-- introduced by `unquoteDecl`. `certify` gives a declaration its lifted program
-- (ᴸ) and its source term (ᴱ), and extends the registry with that association.
module Kics.Examples where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime
open import Kics.Lift
open import Link.Certify
open import Kics.Types public

------------------------------------------------------------------------
-- Source

coin : Nat
coin = 0 ⁇ 1

double : Nat → Nat
double x = x + x

one : Nat → Nat
one _ = 1

sharedCoin freshCoins sharedByCall letCoin ignoredCoin ignoredFailure doubleRec contracted : Nat
sharedCoin     = bind x ⇐ coin inn (x + x)
freshCoins     = coin + fresh coin
sharedByCall   = double coin
letCoin        = let x = coin in x + x
ignoredCoin    = one coin
ignoredFailure = one failure

sharedPair : Pair
sharedPair = bind x ⇐ coin inn pair x x

-- Structural recursion that chooses at every step.
upTo : Nat → Nat
upTo zero    = 0
upTo (suc n) = suc n ⁇ upTo n

-- Structural recursion on an argument that is itself a choice.
twice : Nat → Nat
twice zero    = 0
twice (suc n) = suc (suc (twice n))

doubleRec = twice coin

-- Agda contracts the binder away; the generator puts it back.
contracted = bind x ⇐ coin inn double x

-- Two calls of one shape whose arguments are bound differently: no copy.
differentBinders : Nat → Nat
differentBinders n = upTo n + (bind z ⇐ 1 inn (upTo z + n))

upToThree : Nat
upToThree = upTo 3

-- The three cases of doc/REVIEW-CA0-CA1.md, section 2.
unusedFailure : Nat
unusedFailure = bind x ⇐ failure inn 1

freshPair twoWayPair : Pair
freshPair  = pair coin (fresh coin)
twoWayPair = bind x ⇐ (0 ⁇ 0) inn pair x x

failedSum : Nat
failedSum = coin + failure

-- The cases of doc/REVIEW-CA2.md. The recursive result is used twice, through a
-- binding.
shared : Nat → Nat
shared zero    = coin
shared (suc n) = bind x ⇐ shared n inn (x + x)

sharedOnce : Nat
sharedOnce = shared 1

-- Arguments of one type that are treated differently, so that a wrong order
-- would show. The second one is matched and the first one stays as it is.
weigh : Nat → Nat → Nat
weigh a zero    = suc a
weigh a (suc n) = suc (suc (weigh a n))

weighed : Nat
weighed = weigh 1 (0 ⁇ 3)

-- `fresh` belongs to each occurrence that reflection sees. A `let` copies it.
letFresh boundFresh : Nat
letFresh   = let x = fresh coin in x + x
boundFresh = bind x ⇐ fresh coin inn (x + x)

-- The source meaning takes the bound choice first, and the observer the first
-- field. So the two enumerations differ in order.
orderedPair : Pair
orderedPair = bind x ⇐ coin inn pair (fresh coin) x

-- The callers of doc/REVIEW-CA3.md. `again` gives back what it gets, and `other`
-- makes a choice of its own. On a coin alone the two have the same answers.
again other : Nat → Nat
again x = x
other _ = coin

againAlone otherAlone : Nat
againAlone  = again coin
otherAlone = other coin

withAgain withOther withDouble twoOthers : Pair
withAgain   = bind x ⇐ coin inn pair x (again x)
withOther  = bind x ⇐ coin inn pair x (other x)
withDouble = bind x ⇐ coin inn pair x (double x)
twoOthers  = bind x ⇐ coin inn pair (other x) (fresh (other x))

-- `suc failure` and `failure` have no answers, and a client that looks at the
-- first constructor alone tells them apart.
isZero : Nat → Nat
isZero zero    = 1
isZero (suc _) = 0

sucFailure zeroTest failedTest : Nat
sucFailure = suc failure
zeroTest   = isZero (suc failure)
failedTest = isZero failure

-- The callers of doc/REVIEW-CA4A.md: a recursion that chooses at each step, on an
-- argument that fails, and on one whose choices the caller may have decided. In
-- `rankedLast` the recursion is asked before anything else.
upToTwo upToFailed sharedTwice : Nat
upToTwo     = upTo 2
upToFailed  = upTo (suc failure)
sharedTwice = shared 2

ranked rankedLast : Pair
ranked     = bind x ⇐ coin inn pair x (upTo (suc x))
rankedLast = bind x ⇐ coin inn pair (upTo (suc x)) x

-- A call with three arguments, each a choice of its own and each counted differently
-- (step CA12F). Two faults of the generator would show only from the third one on.
slots : Nat → Nat → Nat → Pair
slots a b c = pair a (b + twice c)

slotted : Pair
slotted = slots coin (fresh coin) (fresh coin)

-- A binding inside a binding, and the outer or the inner variable is used (step CA12H).
-- The answers are the same. Only a source term written by hand tells the two apart.
outerOfTwo innerOfTwo : Nat
outerOfTwo = bind x ⇐ coin inn (bind y ⇐ fresh coin inn x)
innerOfTwo = bind x ⇐ coin inn (bind y ⇐ fresh coin inn y)

-- Bindings of plain parameters, read in the other order (step CA13F). To read `x` as the
-- parameter itself would be well typed and give the same answers.
rebound : Nat → Nat → Pair
rebound b c = bind x ⇐ b inn (bind y ⇐ c inn pair y x)

------------------------------------------------------------------------
-- Generated programs and source terms

unquoteDecl _+ᴸ_ +ᴱ R-+ = certify R-Pair (quote _+_) _+ᴸ_ +ᴱ R-+
unquoteDecl coinᴸ coinᴱ R-coin = certify R-+ (quote coin) coinᴸ coinᴱ R-coin
unquoteDecl oneᴸ oneᴱ R-one = certify R-coin (quote one) oneᴸ oneᴱ R-one
unquoteDecl upToᴸ upToᴱ R-upTo = certify R-one (quote upTo) upToᴸ upToᴱ R-upTo
unquoteDecl twiceᴸ twiceᴱ R-twice = certify R-upTo (quote twice) twiceᴸ twiceᴱ R-twice
unquoteDecl doubleᴸ doubleᴱ R-double = certify R-twice (quote double) doubleᴸ doubleᴱ R-double
unquoteDecl sharedCoinᴸ sharedCoinᴱ R-sharedCoin = certify R-double (quote sharedCoin) sharedCoinᴸ sharedCoinᴱ R-sharedCoin
unquoteDecl freshCoinsᴸ freshCoinsᴱ R-freshCoins = certify R-sharedCoin (quote freshCoins) freshCoinsᴸ freshCoinsᴱ R-freshCoins
unquoteDecl sharedByCallᴸ sharedByCallᴱ R-sharedByCall = certify R-freshCoins (quote sharedByCall) sharedByCallᴸ sharedByCallᴱ R-sharedByCall
unquoteDecl ignoredCoinᴸ ignoredCoinᴱ R-ignoredCoin = certify R-sharedByCall (quote ignoredCoin) ignoredCoinᴸ ignoredCoinᴱ R-ignoredCoin
unquoteDecl ignoredFailureᴸ ignoredFailureᴱ R-ignoredFailure = certify R-ignoredCoin (quote ignoredFailure) ignoredFailureᴸ ignoredFailureᴱ R-ignoredFailure
unquoteDecl sharedPairᴸ sharedPairᴱ R-sharedPair = certify R-ignoredFailure (quote sharedPair) sharedPairᴸ sharedPairᴱ R-sharedPair
unquoteDecl doubleRecᴸ doubleRecᴱ R-doubleRec = certify R-sharedPair (quote doubleRec) doubleRecᴸ doubleRecᴱ R-doubleRec
unquoteDecl contractedᴸ contractedᴱ R-contracted = certify R-doubleRec (quote contracted) contractedᴸ contractedᴱ R-contracted
unquoteDecl upToThreeᴸ upToThreeᴱ R-upToThree = certify R-contracted (quote upToThree) upToThreeᴸ upToThreeᴱ R-upToThree
unquoteDecl differentBindersᴸ differentBindersᴱ R-differentBinders = certify R-upToThree (quote differentBinders) differentBindersᴸ differentBindersᴱ R-differentBinders
unquoteDecl failedSumᴸ failedSumᴱ R-failedSum = certify R-differentBinders (quote failedSum) failedSumᴸ failedSumᴱ R-failedSum
unquoteDecl unusedFailureᴸ unusedFailureᴱ R-unusedFailure = certify R-failedSum (quote unusedFailure) unusedFailureᴸ unusedFailureᴱ R-unusedFailure
unquoteDecl freshPairᴸ freshPairᴱ R-freshPair = certify R-unusedFailure (quote freshPair) freshPairᴸ freshPairᴱ R-freshPair
unquoteDecl twoWayPairᴸ twoWayPairᴱ R-twoWayPair = certify R-freshPair (quote twoWayPair) twoWayPairᴸ twoWayPairᴱ R-twoWayPair
unquoteDecl sharedᴸ sharedᴱ R-shared = certify R-twoWayPair (quote shared) sharedᴸ sharedᴱ R-shared
unquoteDecl sharedOnceᴸ sharedOnceᴱ R-sharedOnce = certify R-shared (quote sharedOnce) sharedOnceᴸ sharedOnceᴱ R-sharedOnce
unquoteDecl weighᴸ weighᴱ R-weigh = certify R-sharedOnce (quote weigh) weighᴸ weighᴱ R-weigh
unquoteDecl weighedᴸ weighedᴱ R-weighed = certify R-weigh (quote weighed) weighedᴸ weighedᴱ R-weighed
unquoteDecl letFreshᴸ letFreshᴱ R-letFresh = certify R-weighed (quote letFresh) letFreshᴸ letFreshᴱ R-letFresh
unquoteDecl boundFreshᴸ boundFreshᴱ R-boundFresh = certify R-letFresh (quote boundFresh) boundFreshᴸ boundFreshᴱ R-boundFresh
unquoteDecl orderedPairᴸ orderedPairᴱ R-orderedPair = certify R-boundFresh (quote orderedPair) orderedPairᴸ orderedPairᴱ R-orderedPair
unquoteDecl againᴸ againᴱ R-again = certify R-orderedPair (quote again) againᴸ againᴱ R-again
unquoteDecl otherᴸ otherᴱ R-other = certify R-again (quote other) otherᴸ otherᴱ R-other
unquoteDecl againAloneᴸ againAloneᴱ R-againAlone = certify R-other (quote againAlone) againAloneᴸ againAloneᴱ R-againAlone
unquoteDecl otherAloneᴸ otherAloneᴱ R-otherAlone = certify R-againAlone (quote otherAlone) otherAloneᴸ otherAloneᴱ R-otherAlone
unquoteDecl withAgainᴸ withAgainᴱ R-withAgain = certify R-otherAlone (quote withAgain) withAgainᴸ withAgainᴱ R-withAgain
unquoteDecl withOtherᴸ withOtherᴱ R-withOther = certify R-withAgain (quote withOther) withOtherᴸ withOtherᴱ R-withOther
unquoteDecl withDoubleᴸ withDoubleᴱ R-withDouble = certify R-withOther (quote withDouble) withDoubleᴸ withDoubleᴱ R-withDouble
unquoteDecl twoOthersᴸ twoOthersᴱ R-twoOthers = certify R-withDouble (quote twoOthers) twoOthersᴸ twoOthersᴱ R-twoOthers
unquoteDecl isZeroᴸ isZeroᴱ R-isZero = certify R-twoOthers (quote isZero) isZeroᴸ isZeroᴱ R-isZero
unquoteDecl sucFailureᴸ sucFailureᴱ R-sucFailure = certify R-isZero (quote sucFailure) sucFailureᴸ sucFailureᴱ R-sucFailure
unquoteDecl zeroTestᴸ zeroTestᴱ R-zeroTest = certify R-sucFailure (quote zeroTest) zeroTestᴸ zeroTestᴱ R-zeroTest
unquoteDecl failedTestᴸ failedTestᴱ R-failedTest = certify R-zeroTest (quote failedTest) failedTestᴸ failedTestᴱ R-failedTest
unquoteDecl upToTwoᴸ upToTwoᴱ R-upToTwo = certify R-failedTest (quote upToTwo) upToTwoᴸ upToTwoᴱ R-upToTwo
unquoteDecl upToFailedᴸ upToFailedᴱ R-upToFailed = certify R-upToTwo (quote upToFailed) upToFailedᴸ upToFailedᴱ R-upToFailed
unquoteDecl sharedTwiceᴸ sharedTwiceᴱ R-sharedTwice = certify R-upToFailed (quote sharedTwice) sharedTwiceᴸ sharedTwiceᴱ R-sharedTwice
unquoteDecl rankedᴸ rankedᴱ R-ranked = certify R-sharedTwice (quote ranked) rankedᴸ rankedᴱ R-ranked
unquoteDecl rankedLastᴸ rankedLastᴱ R-rankedLast = certify R-ranked (quote rankedLast) rankedLastᴸ rankedLastᴱ R-rankedLast
unquoteDecl slotsᴸ slotsᴱ R-slots = certify R-rankedLast (quote slots) slotsᴸ slotsᴱ R-slots
unquoteDecl slottedᴸ slottedᴱ R-slotted = certify R-slots (quote slotted) slottedᴸ slottedᴱ R-slotted
unquoteDecl outerOfTwoᴸ outerOfTwoᴱ R-outerOfTwo = certify R-slotted (quote outerOfTwo) outerOfTwoᴸ outerOfTwoᴱ R-outerOfTwo
unquoteDecl innerOfTwoᴸ innerOfTwoᴱ R-innerOfTwo = certify R-outerOfTwo (quote innerOfTwo) innerOfTwoᴸ innerOfTwoᴱ R-innerOfTwo
unquoteDecl reboundᴸ reboundᴱ R-rebound = certify R-innerOfTwo (quote rebound) reboundᴸ reboundᴱ R-rebound

-- All of the above, and the environment of Kics.Lift that belongs to it.
links : Registry
links = R-rebound

Γ₂ : Env
Γ₂ = envOf links
