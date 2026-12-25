{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11J, the part that runs of the second interface that a client can choose: the
-- answers one at a time, and the status where they end. It is CA13A's stream, and Tim
-- chose it on 25 December to be offered by name, beside the outcome and not in its place.
-- No proof is here; CA11J.StreamsCertified has what holds of it.
--
-- For a client that reads every answer and wants the status last, or that wants the first
-- few. Who wants the status alone should ask an engine whose `join` waits: here it stands
-- behind every answer, so it costs the whole search.
--
--   `fold`   a summary of all answers, with the status, in one pass that keeps no answer.
--            It doesn't force the summary. A program that adds up should use `fold!` of
--            CA13A.Demands, which has the same value (`fold!-same`). It should also read each
--            answer: one that is only counted leaves the rest of its computation in memory.
--   `take`   at most k answers. There is a status only if the end was seen, and `take`
--            doesn't look for it: exactly k answers may be all, and it says `nothing`.
module CA11J.Streams where

open import Kics.Base
open import Kics.Runtime using (ID; Tree; ret; choice; fail; Status; exhausted; cut)
open import CA13A.Stream using (Stream; yield; done; fold; final; Taken; taken; front; ended; take; decode) public
open import CA13A.Stream using (stream)
open import CA11J.Engines using (Store; list; trie; compressed)
import CA10D.Trie as Plain
import CA11C.Compressed as Paths

-- CA13A's walk with the decisions in any store. A node of the tree is one step, `p` is the
-- status of what lies to its left, and `k` goes on to its right.
module Walk (State : Set) (at : State → ID → Maybe Bool) (put : ID → Bool → State → State) where

  walk  : {A : Set} → Nat → State → Tree A → Status → (Status → Stream A) → Stream A
  walkC : {A : Set} → Maybe Bool → Nat → State → ID → Tree A → Tree A → Status → (Status → Stream A) → Stream A
  walk n τ (ret v)        p k = yield v (k p)
  walk n τ (choice i l r) p k = walkC (at τ i) n τ i l r p k
  walk n τ fail           p k = k p
  walkC (just false) n       τ i l r p k = walk n τ l p k
  walkC (just true)  n       τ i l r p k = walk n τ r p k
  walkC nothing      zero    τ i l r p k = k cut
  walkC nothing      (suc n) τ i l r p k = walk n (put i false τ) l p (λ q → walk n (put i true τ) r q k)

module Trieʷ       = Walk (Plain.Trie Bool) Plain.at Plain.put
module Compressedʷ = Walk (Paths.Trie Bool) Paths.at Paths.put

-- A store, the fuel and the tree. There is no `join` to choose, since nothing is joined.
stream-by : {A : Set} → Store → Nat → Tree A → Stream A
stream-by list       n t = stream n t
stream-by trie       n t = Trieʷ.walk n Plain.leaf t exhausted done
stream-by compressed n t = Compressedʷ.walk n Paths.leaf t exhausted done
