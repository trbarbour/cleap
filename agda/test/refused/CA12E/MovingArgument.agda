{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12E: a recursion that hands its predecessor to both places. It has no source term,
-- so there is nothing to derive from. Accepted with the first argument unchanged:
-- CA12E.Derived.weigh°.
-- expect: GenericDocError
-- because: its recursive call must be on the immediate predecessor, with the other arguments unchanged and in their places
module CA12E.MovingArgument where

open import Kics.Base
open import Link.Certify
open import CA12E.Quiet
open import CA12E.Produce
open import CA12E.Programs using (registered)

moving : Nat → Nat → Nat
moving a zero    = suc a
moving a (suc n) = suc (suc (moving n n))

unquoteDecl movingᴸ movingᴱ R-moving = certify registered (quote moving) movingᴸ movingᴱ R-moving

moving° : QuietFor R-moving moving
moving° = quietly [] R-moving moving
