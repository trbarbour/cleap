{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38Q: the fuel runs out behind two guards, and a rule is said to make the reply complete.
-- expect: UnequalTerms
-- because: of type CA35Q.Caller.Reply
module CA38Q.CutIsComplete where

open import Kics.Base
open import CA35Q.Caller using (complete; incomplete)
open import CA38Q.Controls
open import CA38Q.Picked

accepted : user by-target apart-pairs 2 7 1 2 ≡ incomplete []
accepted = refl

refused : user by-target apart-pairs 2 7 1 2 ≡ complete []
refused = refl
