{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29S: a path is claimed after a decision that hides a key of the evidence. The
-- neighbour reads that key in another number of its sum.
-- expect: UnequalTerms
-- because: false != true
module CA29S.Hidden where

open import Kics.Base
open import CA19F.Package using (Route; hints-for; plain; route)
open import CA27B.Numbers using (go-on)
open import CA28O.Way using (through?)
open import CA29S.Controls using (shown; accepted; both-args; nothing-kept)
open import CA29S.Queries using (kept-only-offer; kept-and-read-offer)

by-landed : Route → Bool
by-landed (hints-for _ P) = shown (through? nothing-kept (go-on nothing-kept) P)
by-landed plain           = true

neighbour : accepted nothing-kept (go-on nothing-kept) (route kept-and-read-offer [] (both-args 1 9)) ≡ true
neighbour = refl

-- CA27B's condition refuses the neighbour before the decision is taken.
refused-before : by-landed (route kept-and-read-offer [] (both-args 1 9)) ≡ false
refused-before = refl

refused : accepted nothing-kept (go-on nothing-kept) (route kept-only-offer [] (both-args 1 9)) ≡ true
refused = refl
