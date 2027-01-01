{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38M, the four kinds of beginnings of a search that began with no decisions. This is the part that runs.
-- CA38M.Kinds says what they mean.
module CA38M.Kind where

open import Kics.Base
open import CA35M.Traces using (Trace)
open import CA37M.Places

data Kind : Set where
  impossible : Kind                     -- no search gives these replies
  over       : Kind                     -- each search that does is over here
  both       : (m : Nat) → Kind         -- over here, or m transitions later, or any number above m
  later      : (m : Nat) → Kind         -- not over here, but m transitions later, or any number above m

of-ends : Ends-left → Kind
of-ends (ends false nothing)  = impossible
of-ends (ends true  nothing)  = over
of-ends (ends true  (just m)) = both m
of-ends (ends false (just m)) = later m

-- After at least one transition. Before it the end can be right behind the first one and then not before the third,
-- or the fourth if the first limit is 0: no single number says that.
kind-of : (first : Nat) → Bool → Trace → Kind
kind-of first b bs = of-ends (possible first b bs)
