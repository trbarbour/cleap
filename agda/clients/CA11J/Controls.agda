{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11J, the control for the compressed store, with either `join`: a run that is cut
-- and has found answers twice. Two independent `upTo 2` with fuel 4 give ten answers, with
-- (2,1) at the second and the fourth position. Each copy goes to the list and back to
-- itself, and with more fuel it is still the same copy. Equal lists of values can't tell
-- the two apart. The general statement is CA11J.Certified.and-back.
module CA11J.Controls where

open import Kics.Base
open import Kics.Runtime
import CA10F.Workload as W
open import CA10J.Linked
open import CA11D.Maps
open import CA11J.Engines
open import CA11J.Certified

draws : Linked
draws = member W.independent 2

found : List (Nat × Nat)
found = (2 , 2) ∷ (2 , 1) ∷ (2 , 0) ∷ (2 , 1) ∷ (2 , 0) ∷ (2 , 0) ∷ (1 , 2) ∷ (1 , 0) ∷ (0 , 2) ∷ (0 , 0) ∷ []

-- What each engine returns, by computing it.
run-of : (j : Join) → search-by (compressed with-join j) 4 (shape draws) ≡ outcome found cut
run-of strict  = refl
run-of waiting = refl

module Copies (j : Join) where

  engine : Engine
  engine = compressed with-join j

  second fourth : (2 , 1) ∈ answers (outcome found cut)
  second = inr (inl refl)
  fourth = inr (inr (inr (inl refl)))

  there : {v : Nat × Nat} → v ∈ answers (search-by engine 4 (shape draws)) → v ∈ answers (search-by reference 4 (shape draws))
  there = move (change engine reference draws 4 4 tt)
  back : {v : Nat × Nat} → v ∈ answers (search-by reference 4 (shape draws)) → v ∈ answers (search-by engine 4 (shape draws))
  back = move (change reference engine draws 4 4 tt)

module S = Copies strict
module L = Copies waiting

_ : S.back (S.there S.second) ≡ S.second
_ = refl
_ : S.back (S.there S.fourth) ≡ S.fourth
_ = refl
_ : S.there S.fourth ≡ S.fourth
_ = refl
_ : L.back (L.there L.second) ≡ L.second
_ = refl
_ : L.back (L.there L.fourth) ≡ L.fourth
_ = refl
_ : L.there L.fourth ≡ L.fourth
_ = refl

-- With fuel 5 the search is finished, and the fourth position is still the fourth.
_ : move (change (compressed with-join strict) (compressed with-join waiting) draws 4 5 tt) S.fourth ≡ inr (inr (inr (inl refl)))
_ = refl
