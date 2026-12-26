{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11J, the part that runs of the search by rounds with a choice of store. The search
-- is that of CA11J.Rounds: the same order, requests and rules for a client. Only the
-- place for the decisions differs, and Tim chose on 25 December to offer the second by
-- name. No proof is here; CA11J.RoundsStoresCertified has what holds of both.
--
--   list         the reference, and what CA11J.Rounds uses: the runtime's list
--   compressed   CA11C's trie with compressed paths, in CA17D's machine
--
-- Neither is better everywhere (REPORT-CA17D). Take `compressed` when a path makes more
-- than some ten choices: from 60 on it was up to 65 times faster. Stay with `list`
--   * when memory is short and many deep paths wait whose keys begin one another, as those
--     of generated programs do. A list shares what two paths have in common. A trie copies
--     the way to each new key. Expect 40 bytes x the paths that wait x their depth: 20.8 MB
--     and not 0.4 with 512 paths of 1,000 choices;
--   * when many short paths wait: beside failing trees, an answer of price 14 took 32 ms
--     and not 22, and 7.7 MB and not 4.9.
-- The number of keys alone doesn't decide it, so nothing here switches by itself.
--
-- CA11J.RoundsCounted has the same requests with their transitions reported.
module CA11J.RoundsStores where

open import Kics.Base
open import Kics.Runtime using (Tree; Outcome; outcome; Status; exhausted; cut)
open import CA11C.Compressed using (leaf)
open import CA11F.Machine using (onto)
open import CA11J.Rounds using (Session; by-rounds; by-one; Request; _answers-within_; more; state-of)
import CA17D.Machine as C

-- The plain trie isn't offered here, so this isn't the `Store` of CA11J.Engines.
data Keeping : Set where
  list compressed : Keeping

-- What a client holds between two requests, as in CA11J.Rounds.
record Sessionᶜ (A : Set) : Set where
  constructor sessionᶜ
  field
    pending : List (C.Item A)
    waiting : List (C.Waiting A)

resumedᶜ : {A : Set} → Sessionᶜ A → C.Search A
resumedᶜ (sessionᶜ ps ws) = C.search′ zero (C.state [] ps ws)

pausedᶜ : {A : Set} → C.Search A → List A × Sessionᶜ A
pausedᶜ (C.search′ _ (C.state vs ps ws)) = onto vs [] , sessionᶜ ps ws

-- Opaque for the reason given at CA11J.Rounds.more.
opaque
  moreᶜ : {A : Set} → Request → Sessionᶜ A → List A × Sessionᶜ A
  moreᶜ (k answers-within quota) x = pausedᶜ (C.ask by-one k quota (resumedᶜ x))

state-ofᶜ : {A : Set} → Sessionᶜ A → Status
state-ofᶜ (sessionᶜ [] []) = exhausted
state-ofᶜ (sessionᶜ _  _)  = cut

------------------------------------------------------------------------
-- What a client uses. The store is part of a session's type, so a session can't go on with
-- the other one. As with `more`: match on a result, or pass it to a function.

SessionIn : Keeping → Set → Set
SessionIn list       = Session
SessionIn compressed = Sessionᶜ

by-rounds-in : {A : Set} (s : Keeping) (first : Nat) → Tree A → SessionIn s A
by-rounds-in list       first t = by-rounds first t
by-rounds-in compressed first t = sessionᶜ (C.item first leaf t ∷ []) []

more-in : {A : Set} (s : Keeping) → Request → SessionIn s A → List A × SessionIn s A
more-in list       = more
more-in compressed = moreᶜ

state-in : {A : Set} (s : Keeping) → SessionIn s A → Status
state-in list       = state-of
state-in compressed = state-ofᶜ

serve-in : {A : Set} (s : Keeping) → List Request → SessionIn s A → List A × SessionIn s A
serve-on : {A : Set} (s : Keeping) → List Request → List A × SessionIn s A → List A × SessionIn s A
serve-in s []       x = [] , x
serve-in s (r ∷ rs) x = serve-on s rs (more-in s r x)
serve-on {A} s rs (vs , x) = before (serve-in s rs x)
  where
  before : List A × SessionIn s A → List A × SessionIn s A
  before (ws , y) = (vs ++ ws) , y

given-in : {A : Set} (s : Keeping) → List Request → SessionIn s A → Outcome A
given-in {A} s rs x = whole (serve-in s rs x)
  where
  whole : List A × SessionIn s A → Outcome A
  whole (vs , y) = outcome vs (state-in s y)
