{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24B, two checks that are WRONG ON PURPOSE, for either store.
--
--   `clamped`   takes the end of the search for a number that is too large, if a call's
--               allowance reaches that number. Its verdicts differ.
--   `Holding`   the right check, beside a function that begins again. Its verdicts are the
--               right ones, but the function has the tree in it, and so everything that was
--               looked at is kept between the calls. Only the memory shows it.
module CA24B.Wrong where

open import Kics.Base
open import Kics.Runtime
open import Agda.Builtin.Nat using (_-_)
open import CA11J.RoundsStores using (Keeping; list; compressed; sessionᶜ; SessionIn; by-rounds-in)
open import CA11J.Rounds using (session)
open import CA21D.Checking using (smaller)
open import CA24B.Checking

private variable
  A : Set

the-end : (h : Keeping) → SessionIn h A
the-end list       = session [] []
the-end compressed = sessionᶜ [] []

module _ {h : Keeping} {first : Nat} {t : Tree A} {T : Nat} where
  opaque
    clamped : Nat → Verified h first t T → Verified h first t T
    clamped w (pending r x) = settle (suc r - smaller w (suc r)) (or-end (stretch-in h (smaller w (suc r)) x))
      where
      or-end : Maybe (SessionIn h A) → SessionIn h A
      or-end (just y) = y
      or-end nothing  = the-end h
    clamped w v             = v

data Holding (h : Keeping) {A : Set} (first : Nat) (t : Tree A) (T : Nat) : Set where
  _or-again_ : Verified h first t T → (⊤ → Verified h first t T) → Holding h first t T

begin-holding : (h : Keeping) (first : Nat) (t : Tree A) (T : Nat) → Holding h first t T
begin-holding h first t T = begin h first t T or-again λ _ → begin h first t T

on-holding : {h : Keeping} {first : Nat} {t : Tree A} {T : Nat} → Nat → Holding h first t T → Holding h first t T
on-holding w (v or-again again) = go-on w v or-again again
