{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11B: two stores and three joins behind one name. `strict` is CA11B.Strict's.
-- `waiting` is CA10C's and CA10J's own code. `current` is whatever the runtime's `join`
-- is today, and is here to show what a change to it does. No proof is here.
module CA11B.Engines where

open import Kics.Base
open import Kics.Runtime using (Tree; Outcome; search)
open import CA10C.Postponed using (postponed)
open import CA10D.Trie using (leaf; searchᵗ)
open import CA10J.Searches public using (Store; list; trie)
open import CA10J.Searches using (waitingFrom)
open import CA11B.Strict

data Join : Set where
  strictJoin waitingJoin currentJoin : Join

searchWith : {A : Set} → Store → Join → Nat → Tree A → Outcome A
searchWith list strictJoin  n t = strict n [] t
searchWith list waitingJoin n t = postponed n [] t
searchWith list currentJoin n t = search n [] t
searchWith trie strictJoin  n t = strictᵗ n leaf t
searchWith trie waitingJoin n t = waitingFrom n leaf t
searchWith trie currentJoin n t = searchᵗ n t
