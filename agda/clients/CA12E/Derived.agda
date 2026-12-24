{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12E, the derived translations. First those of the simplest matches, then of the
-- recursion `weigh`, then of every other match in Kics.Examples whose step is quiet, and
-- of the declarations of CA12E.Programs. None is written by hand.
module CA12E.Derived where

open import Kics.Base
open import Kics.Examples hiding (one)
import Kics.Examples as X
open import Link.Certify hiding (empty)
open import Link.Places
open import Link.Derive using (derive)
open import CA12E.Quiet
open import CA12E.Produce
open import CA12E.Programs

-- A test for zero, and a predecessor with a failing arm.
isNought° : QuietFor registered isNought
isNought° = quietly [] registered isNought
below° : QuietFor registered below
below° = quietly [] registered below

-- The recursion of the brief, on the second of two arguments.
weigh° : QuietFor registered weigh
weigh° = quietly [] registered weigh

-- The rest of the library: three more matches, and the functions without one.
+° : QuietFor registered _+_
+° = quietly [] registered _+_
twice° : QuietFor registered twice
twice° = quietly [] registered twice
isZero° : QuietFor registered isZero
isZero° = quietly [] registered isZero
again° : QuietFor registered again
again° = quietly [] registered again
one° : QuietFor registered X.one
one° = quietly [] registered X.one

library : Certificates
library = (quote +ᴱ , quote +°) ∷ (quote againᴱ , quote again°) ∷ []

double° : QuietFor registered double
double° = quietly library registered double

-- `shared` draws a coin at zero. Its step doesn't.
coinᵗ : TranslatesFor registered coin
coinᵗ = derive [] registered coin
sharedᵗ : TranslatesFor registered shared
sharedᵗ = stepwise library ((quote coinᴱ , quote coinᵗ) ∷ []) registered shared

-- Steps with calls: of a function that matches and fails, with the other argument, of a
-- shared value, and under a pair.
less° : QuietFor registered less
less° = quietly ((quote belowᴱ , quote below°) ∷ []) registered less
interleave° : QuietFor registered interleave
interleave° = quietly library registered interleave
endingᵗ : TranslatesFor registered ending
endingᵗ = stepwise [] ((quote coinᴱ , quote coinᵗ) ∷ []) registered ending
sharing° : QuietFor registered sharing
sharing° = quietly library registered sharing
halves° : QuietFor registered halves
halves° = quietly library registered halves
throughAgain° : QuietFor registered throughAgain
throughAgain° = quietly library registered throughAgain
