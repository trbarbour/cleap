{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11J, the controls for the streams: a run that is cut and finds answers twice, with
-- each store, and a client that stops exactly at the last answer. The lists are written by hand.
module CA11J.StreamsControls where

open import Kics.Base
open import Kics.Runtime
import CA10F.Workload as W
open import CA10J.Linked
open import CA11D.Maps
open import CA11J.Controls using (draws; found; module Copies)
open import CA11J.Engines
open import CA11J.Streams
open import CA11J.StreamsCertified

cut-run : (s : Store) → decode (stream-by s 4 (shape draws)) ≡ outcome found cut
cut-run list       = refl
cut-run trie       = refl
cut-run compressed = refl

-- The fourth answer has the value of the second one, and is still the fourth.
kept : move (engine-to-stream compressed draws 4 (compressed with-join strict)) (Copies.fourth strict) ≡ inr (inr (inr (inl refl)))
kept = refl

private
  numbers : Nat → Stream Nat
  numbers fuel = stream-by compressed fuel (W.tree W.chain 2)

whole : numbers 2 ≡ yield 2 (yield 1 (yield 0 (done exhausted)))
whole = refl

-- After exactly the last answer there is no status yet. One more place shows the end.
unknown : take 3 (numbers 2) ≡ taken (2 ∷ 1 ∷ 0 ∷ []) nothing
unknown = refl
known : take 4 (numbers 2) ≡ taken (2 ∷ 1 ∷ 0 ∷ []) (just exhausted)
known = refl
nothing-asked : take 0 (numbers 0) ≡ taken [] nothing
nothing-asked = refl

-- A cut is told at the end.
summed : fold _+_ 0 (numbers 1) ≡ (2 , cut)
summed = refl
