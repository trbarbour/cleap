{-# OPTIONS --safe --cubical-compatible #-}

-- A caller is told how many answers came. One that wants the number of transitions of its
-- request as well isn't a caller.
-- expect: UnequalTerms
-- because: Nat !=< (Tally Nat)
module CA26I.ReadsTheCost where

open import Kics.Base
open import CA26I.Probing

accepted : (L : Nat) → Caller Nat
accepted L = look L λ answers → done answers

refused : (L : Nat) → Caller Nat
refused L = look L λ reply → done (Tally.made {R = Nat} reply)
