{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38Q: the theorem on refusals is used for a request that two guards say.
-- expect: UnequalTerms
-- because: != nothing of type
module CA38Q.SupportedIsRefused where

open import Kics.Base
open import CA28O.Way using (all-on)
open import CA35Q.Caller using (unsupported)
open import CA38Q.Controls
open import CA38Q.Picked

accepted : (t c fuel : Nat) → ask always 9 all-on [] too-many 3 t c fuel ≡ unsupported
accepted = always-refused 9 all-on [] always too-many 3 refl refl

refused : (t c fuel : Nat) → ask always 9 all-on [] apart-pairs 2 t c fuel ≡ unsupported
refused = always-refused 9 all-on [] always apart-pairs 2 refl refl
