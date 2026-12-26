{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23B, the same check, and WRONG ON PURPOSE: it hands all transitions of a call to
-- CA22A's `after-transitions`, which stops at the end of the search and doesn't say so.
-- A call whose allowance reaches a number past the end takes that number for the end. With
-- a smaller allowance something is still missing, and the number is refused as it should.
module CA23B.Clamped where

open import Kics.Base
open import Kics.Runtime
open import Agda.Builtin.Nat using (_-_)
open import CA11J.Rounds
open import CA21D.Checking using (smaller)
open import CA22A.Replay using (after-transitions)
open import CA23B.Forgetful

module _ {A : Set} {first : Nat} {t : Tree A} {T : Nat} where
  opaque
    clamped : Nat → Verified first t T → Verified first t T
    clamped w (pending (r left-at x)) = settle (suc r - smaller w (suc r)) (after-transitions (smaller w (suc r)) x)
    clamped w v                       = v
