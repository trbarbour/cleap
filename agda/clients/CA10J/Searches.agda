{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10J, the part that runs: the four searches that differ in their store and in
-- their `join`, behind one name. Three are other steps' own: the runtime's `search`,
-- CA10C's `postponed` and CA10D's `searchᵗ`. The fourth puts the last two together.
-- No proof is here.
module CA10J.Searches where

open import Kics.Base
open import Kics.Runtime
open import CA10C.Postponed using (postpone; postponed)
open import CA10D.Trie

waitingFrom  : {A : Set} → Nat → Trie Bool → Tree A → Outcome A
waitingFromC : {A : Set} → Maybe Bool → Nat → Trie Bool → ID → Tree A → Tree A → Outcome A
waitingFrom n δ (ret v)        = outcome (v ∷ []) exhausted
waitingFrom n δ (choice i l r) = waitingFromC (at δ i) n δ i l r
waitingFrom n δ fail           = outcome [] exhausted
waitingFromC (just false) n       δ i l r = waitingFrom n δ l
waitingFromC (just true)  n       δ i l r = waitingFrom n δ r
waitingFromC nothing      zero    δ i l r = outcome [] cut
waitingFromC nothing      (suc n) δ i l r =
  postpone (waitingFrom n (put i false δ) l) (waitingFrom n (put i true δ) r)

data Store : Set where
  list trie : Store

-- `strict` is the runtime's `join`: compiled, it finishes both sides before it gives
-- anything. `waiting` takes the sides apart only when they are asked for.
data Join : Set where
  strict waiting : Join

searchBy : {A : Set} → Store → Join → Nat → Tree A → Outcome A
searchBy list strict  n t = search n [] t
searchBy list waiting n t = postponed n [] t
searchBy trie strict  n t = searchᵗ n t
searchBy trie waiting n t = waitingFrom n leaf t
