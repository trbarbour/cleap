{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35L, closed cases with results written by hand, and wrong ways refuted. The requests
-- are CA29I's `six` and CA34L's `idle`.
module CA35L.Controls where

open import Kics.Base
open import Kics.Runtime using (Tree ; choice ; ret ; fail)
open import CA14C.Program using (map)
open import CA20C.Controls using (x ; y)
open import CA27G.Index using (Session ; session ; opened ; after)
open import CA28Q.Bounded using (Bounded)
open import CA29I.Controls using (Word ; word)
open import CA30K.Pool using (Question ; question ; live ; tagged ; Command ; open-new ; fork ; lookup ; release ; clear)
open import CA31L.Common using (Member ; member)
open import CA32L.Controls using (_then_)
open import CA33L.Controls using (two-share)
open import CA33S.Wished
open import CA34L.Controls using (near ; far ; left-if ; idle ; two-names) renaming (costs to by-forms ; said to said-by-forms)
open import CA34L.Tidy using (normal-in)
open import CA35L.Carry

------------------------------------------------------------------------
-- 1. What is shown of a history

costs : When → (slots budget : Nat) → List (Command Nat) → List Nat
costs w s b cs = map (λ r → Ledger.charged (snd r)) (carried-pool w s b cs)

said : When → (slots budget : Nat) → List (Command Nat) → List Word
said w s b cs = map (λ r → word (fst (fst r))) (carried-pool w s b cs)

-- For each command, the places that each walk passes
work : When → (slots budget : Nat) → List (Command Nat) → List (List Nat)
work w s b cs = go cs (nobody-asks s b) leaf no-entries
  where
  go : List (Command Nat) → Heeding Nat → Marks → Ledger → List (List Nat)
  go []       V K L = []
  go (c ∷ cs) V K L = by (carry-step w c V K L)
    where
    by : Said Nat × Marks → List (List Nat)
    by (((_ , V′) , L′) , K′) = walks w c V V′ K L ∷ go cs V′ K′ L′

-- The wish of session n about version j at the end
wish-of : When → (n j : Nat) → List (Command Nat) → Maybe (List Bool)
wish-of w n j cs = go cs (nobody-asks 3 9) leaf no-entries
  where
  go : List (Command Nat) → Heeding Nat → Marks → Ledger → Maybe (List Bool)
  go []       V K L = find (Asks.parts (asks-of j (Heeding.wishes V))) (path n)
  go (c ∷ cs) V K L = by (carry-step w c V K L)
    where
    by : Said Nat × Marks → Maybe (List Bool)
    by (((_ , V′) , L′) , K′) = go cs V′ K′ L′

------------------------------------------------------------------------
-- 2. A sibling replaces the version and goes

-- Session 1 gives up the side 1, where number 5 has read two places. Session 0 reads two more
-- on the side 0, and is released. Now nobody needs the side 1. CA34L's wish ended with its
-- version, so all five places stay. Here the wish goes on, and two places go.
sibling-goes : List (Command Nat)
sibling-goes = two-share then clear 1 (true ∷ []) ∷ lookup 0 0 ∷ release 0 ∷ []

more-freed : (by-forms 2 9 sibling-goes ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 5 ∷ 5 ∷ []) × (costs at-once 2 9 sibling-goes ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 5 ∷ 3 ∷ []) × (costs when-asked 2 9 sibling-goes ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 5 ∷ 3 ∷ [])
more-freed = refl , refl , refl

-- What is told stays the same, also for what was given back.
told-the-same : (said at-once 2 9 (sibling-goes then lookup 1 5 ∷ []) ≡ said-by-forms 2 9 (sibling-goes then lookup 1 5 ∷ []))
              × (said when-asked 2 9 (sibling-goes then lookup 1 5 ∷ []) ≡ said-by-forms 2 9 (sibling-goes then lookup 1 5 ∷ []))
told-the-same = refl , refl

-- The neighbour: the one that looks up is the one that wished. It uses the index, so its wish ends.
own-lookup : (costs at-once 2 9 (two-share then clear 1 (true ∷ []) ∷ lookup 1 0 ∷ release 0 ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 5 ∷ 5 ∷ [])
           × (wish-of at-once 1 1 (two-share then clear 1 (true ∷ []) ∷ lookup 1 0 ∷ []) ≡ nothing)
own-lookup = refl , refl

------------------------------------------------------------------------
-- 3. A wish that is cut short

-- Before the lookup the side 0 isn't read, and the way 0, 1 stops there. Its normal form is
-- 0, 0. Noted, it is 0, 1 still.
index-in : (Session Nat 3 → List Bool) → List (Command Nat) → List Bool
index-in f cs = go cs (nobody-asks 2 9) no-entries
  where
  of : Maybe (Member Nat) → List Bool
  of (just (member (tagged (live _ (question 3 _ _ _ _) S) _) _)) = f (Bounded.index S)
  of _                                                               = []
  go : List (Command Nat) → Heeding Nat → Ledger → List Bool
  go []       V L = of (who 0 V)
  go (c ∷ cs) V L = by (by-wish c V L)
    where
    by : Said Nat → List Bool
    by ((_ , V′) , L′) = go cs V′ L′

nothing-lost : (index-in (λ s → normal-in s (false ∷ true ∷ [])) near ≡ false ∷ false ∷ []) × (index-in (λ s → note-in s (false ∷ true ∷ [])) near ≡ false ∷ true ∷ [])
nothing-lost = refl , refl

-- In the longer version the old normal form frees a place that session 0 still needs. The noted
-- way frees what the wish frees: nothing, for nothing below 0, 1 was read.
later-version : (left-if far (index-in (λ s → note-in s (false ∷ true ∷ [])) near) (false ∷ []) ≡ 5) × (left-if far (false ∷ true ∷ []) (false ∷ []) ≡ 5)
              × (left-if far (index-in (λ s → normal-in s (false ∷ true ∷ [])) near) (false ∷ []) ≡ 4)
later-version = refl , refl , refl

-- The same in the pool: session 0's wish goes on, and session 1 gives up the whole side 0.
carried-on : (costs at-once 2 9 (near then clear 0 (false ∷ true ∷ []) ∷ lookup 1 0 ∷ clear 1 (false ∷ []) ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 5 ∷ 5 ∷ [])
           × (wish-of at-once 0 1 (near then clear 0 (false ∷ true ∷ []) ∷ lookup 1 0 ∷ []) ≡ just (false ∷ true ∷ []))
-- The neighbour: the wish names the place that the lookup has read, and it goes.
           × (costs at-once 2 9 (near then clear 0 (false ∷ false ∷ []) ∷ lookup 1 0 ∷ clear 1 (false ∷ []) ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 5 ∷ 4 ∷ [])
carried-on = refl , refl , refl

------------------------------------------------------------------------
-- 4. A key that no path draws

-- In one question it stays so (`Noted.kinds-agree`). With more fuel a path may go on and draw
-- it, and that is another question, with other paths. The first key here is y. With fuel 1 only
-- the path with x = 0 wins, and it doesn't draw y. With fuel 2 two more paths win, and draw it.
more-fuel : Tree Nat
more-fuel = choice x (ret 10) (choice y (ret 11) (ret 12))

with-fuel : Nat → Session Nat 2
with-fuel f = after (0 ∷ []) (opened 2 (y , (x , tt)) f [] more-fuel)

other-question : (note-in (with-fuel 1) (true ∷ []) ≡ false ∷ []) × (note-in (with-fuel 2) (true ∷ []) ≡ true ∷ [])
other-question = refl , refl

-- So a way that was noted for the one question must not be used for the other: it would name the other side.
not-for-another : (note-in (with-fuel 2) (note-in (with-fuel 1) (true ∷ [])) ≡ note-in (with-fuel 2) (true ∷ [])) → ⊥
not-for-another ()

-- CA34L's place with two names is freed at either time.
two-names-too : (costs at-once 2 9 two-names ≡ 0 ∷ 2 ∷ 2 ∷ 2 ∷ 1 ∷ []) × (costs when-asked 2 9 two-names ≡ 0 ∷ 2 ∷ 2 ∷ 2 ∷ 1 ∷ [])
two-names-too = refl , refl

------------------------------------------------------------------------
-- 5. When the ways are noted

-- Session 2 keeps the index throughout. At once, two walks are made for the clears, and two more
-- when session 2 looks up. When asked, none is made.
kept-throughout : List (Command Nat)
kept-throughout = two-share then fork 0 ∷ clear 0 (true ∷ []) ∷ clear 1 (true ∷ []) ∷ lookup 2 0 ∷ []

not-needed : (work at-once 3 9 kept-throughout ≡ [] ∷ [] ∷ [] ∷ [] ∷ (1 ∷ []) ∷ (1 ∷ []) ∷ (1 ∷ 1 ∷ []) ∷ []) × (work when-asked 3 9 kept-throughout ≡ [] ∷ [] ∷ [] ∷ [] ∷ [] ∷ [] ∷ [] ∷ [])
not-needed = refl , refl

-- Then session 2 goes. Now both ways are noted, once each, and by either rule two places go.
then-needed : (work when-asked 3 9 (kept-throughout then release 2 ∷ []) ≡ [] ∷ [] ∷ [] ∷ [] ∷ [] ∷ [] ∷ [] ∷ (1 ∷ 1 ∷ []) ∷ [])
            × (costs when-asked 3 9 (kept-throughout then release 2 ∷ []) ≡ costs at-once 3 9 (kept-throughout then release 2 ∷ []))
            × (costs at-once 3 9 (kept-throughout then release 2 ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 5 ∷ 3 ∷ [])
then-needed = refl , refl , refl

-- If the parts lie apart, nothing goes, and the ways stay noted. The next clear notes its own only.
marked-once : work when-asked 2 9 (two-share then lookup 0 0 ∷ clear 0 (true ∷ []) ∷ clear 1 (false ∷ []) ∷ clear 1 (false ∷ false ∷ []) ∷ []) ≡ [] ∷ [] ∷ [] ∷ [] ∷ [] ∷ (1 ∷ 1 ∷ []) ∷ (2 ∷ []) ∷ []
marked-once = refl

-- Until then the wish stands as it was asked. No path draws the first key of `idle`, so its noted
-- way is 0.
as-asked-until-then : (wish-of when-asked 1 0 (open-new idle ∷ lookup 0 0 ∷ fork 0 ∷ clear 1 (true ∷ []) ∷ []) ≡ just (true ∷ []))
                    × (wish-of at-once 1 0 (open-new idle ∷ lookup 0 0 ∷ fork 0 ∷ clear 1 (true ∷ []) ∷ []) ≡ just (false ∷ []))
as-asked-until-then = refl , refl
