{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33S, closed cases with results written by hand, and wrong ways refuted. The histories
-- are built from CA33L's: `two-share` has two sessions with one index of three places, and in
-- `both-sides` it has five, two of them on each side.
module CA33S.Controls where

open import Kics.Base
open import CA14C.Program using (map)
open import CA29I.Controls using (Word ; word ; six ; two)
open import CA30K.Pool using (Command ; open-new ; fork ; lookup ; release ; clear ; cleared ; released)
open import CA31L.Common using (Member ; entry-of ; called)
open import CA32K.Laws using (back)
open import CA32L.Controls using (too-early ; _then_)
open import CA33L.Controls using (two-share ; both-sides ; unrelated) renaming (costs to by-scan ; said to said-by-scan)
open import CA33S.Wished

------------------------------------------------------------------------
-- 1. What is shown of a history

run : (slots budget : Nat) → List (Command Nat) → List (Said Nat)
run s b cs = wished cs (nobody-asks s b) no-entries

said : (slots budget : Nat) → List (Command Nat) → List Word
said s b cs = map (λ r → word (fst (fst r))) (run s b cs)

costs : (slots budget : Nat) → List (Command Nat) → List Nat
costs s b cs = map (λ r → Ledger.charged (snd r)) (run s b cs)

-- For one version after each command: how many sessions have it, and how many of them wish
book : (version slots budget : Nat) → List (Command Nat) → List (Nat × Nat)
book j s b cs = map (λ ((_ , V) , L) → holders-by j L , Asks.many (asks-of j (Heeding.wishes V))) (run s b cs)

After : Set
After = Heeding Nat × Ledger

after-in : List (Command Nat) → After → After
after-in []       r       = r
after-in (c ∷ cs) (V , L) = go (by-wish c V L)
  where
  go : Said Nat → After
  go ((_ , V′) , L′) = after-in cs (V′ , L′)

after : (slots budget : Nat) → List (Command Nat) → After
after s b cs = after-in cs (nobody-asks s b , no-entries)

-- The wishes that are left, each version with its number, and each session with its part
left-over : (slots budget : Nat) → List (Command Nat) → List (Nat × (Nat × List (Nat × List Bool)))
left-over s b cs = listed (λ (asks n P) → n , listed (λ bs → bs) P) (Heeding.wishes (fst (after s b cs)))
  where
  here : {E F : Set} → (E → F) → Path → Maybe E → List (Nat × F)
  here f p nothing  = []
  here f p (just e) = (back p , f e) ∷ []
  listed-under : {E F : Set} → (E → F) → (Path → Path) → Index E → List (Nat × F)
  listed-under f to leaf         = []
  listed-under f to (node l x r) = here f (to []) x ++ (listed-under f (λ p → to (false ∷ p)) l ++ listed-under f (λ p → to (true ∷ p)) r)
  listed : {E F : Set} → (E → F) → Index E → List (Nat × F)
  listed f = listed-under f (λ p → p)

------------------------------------------------------------------------
-- 2. Beside the scan

beside : (costs 2 3 too-early ≡ by-scan 2 3 too-early) × (said 2 3 too-early ≡ said-by-scan 2 3 too-early)
       × (costs 4 9 unrelated ≡ by-scan 4 9 unrelated) × (left-over 4 9 unrelated ≡ (1 , 1 , (3 , []) ∷ []) ∷ [])
beside = refl , refl , refl , refl

------------------------------------------------------------------------
-- 3. The book of one version

-- Two have version 0. One wishes, asks again for something else, and wishes the whole index at
-- last: it is one wish all the time. With the release of the other all is given back.
once-each : book 0 2 9 (two-share then clear 1 [] ∷ clear 1 (true ∷ []) ∷ clear 1 [] ∷ release 0 ∷ []) ≡ (0 , 0) ∷ (1 , 0) ∷ (2 , 0) ∷ (2 , 1) ∷ (2 , 1) ∷ (2 , 1) ∷ (0 , 0) ∷ []
once-each = refl

-- Use and replacement between the wishes. The lookup of 5 ends the wish of session 1, and the
-- lookup of 0 replaces version 0, with the wish of session 0. Version 1 begins without wishes,
-- goes with the second one, and version 2 has no places.
mixed : List (Command Nat)
mixed = two-share then clear 1 [] ∷ lookup 1 5 ∷ clear 0 [] ∷ lookup 1 0 ∷ clear 1 [] ∷ clear 0 [] ∷ []

in-turn : (costs 2 9 mixed ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 5 ∷ 5 ∷ 0 ∷ [])
        × (book 0 2 9 mixed ≡ (0 , 0) ∷ (1 , 0) ∷ (2 , 0) ∷ (2 , 1) ∷ (2 , 0) ∷ (2 , 1) ∷ (0 , 0) ∷ (0 , 0) ∷ (0 , 0) ∷ [])
        × (book 1 2 9 mixed ≡ (0 , 0) ∷ (0 , 0) ∷ (0 , 0) ∷ (0 , 0) ∷ (0 , 0) ∷ (0 , 0) ∷ (2 , 0) ∷ (2 , 1) ∷ (0 , 0) ∷ [])
        × (book 2 2 9 mixed ≡ (0 , 0) ∷ (0 , 0) ∷ (0 , 0) ∷ (0 , 0) ∷ (0 , 0) ∷ (0 , 0) ∷ (0 , 0) ∷ (0 , 0) ∷ (2 , 0) ∷ [])
in-turn = refl , refl , refl , refl

-- A fork of a session that wishes keeps the version. When it goes, the row and the wishes meet.
fork-keeps : book 0 3 9 (two-share then clear 1 [] ∷ fork 1 ∷ release 0 ∷ release 2 ∷ []) ≡ (0 , 0) ∷ (1 , 0) ∷ (2 , 0) ∷ (2 , 1) ∷ (3 , 1) ∷ (2 , 1) ∷ (0 , 0) ∷ []
fork-keeps = refl

-- All wish, but the parts lie apart. Both wishes stay, until one of the two goes.
wait-apart : (book 1 2 9 (both-sides then clear 0 (true ∷ []) ∷ clear 1 (false ∷ []) ∷ release 1 ∷ []) ≡ (0 , 0) ∷ (0 , 0) ∷ (1 , 0) ∷ (2 , 0) ∷ (2 , 1) ∷ (2 , 2) ∷ (0 , 0) ∷ [])
           × (left-over 2 9 (both-sides then clear 0 (true ∷ []) ∷ clear 1 (false ∷ []) ∷ []) ≡ (1 , 2 , (0 , true ∷ []) ∷ (1 , false ∷ []) ∷ []) ∷ [])
wait-apart = refl , refl

------------------------------------------------------------------------
-- 4. Wrong ways to keep the book. Each has the counterpart that is right.

places : Said Nat → Nat
places (_ , L) = Ledger.charged L

-- Session 1 has asked for a clear, and asks once more, while session 0 keeps the index.
asked-once : After
asked-once = after 2 9 (two-share then clear 1 [] ∷ [])

settle-with : (Wishes → Wishes) → After → Said Nat
settle-with f (heeding P W , L) = on-wish′ (find (Named.sessions (Grouped.pool P)) (path 1))
  where
  on-wish′ : Maybe (Member Nat) → Said Nat
  on-wish′ nothing  = (cleared , heeding P W) , L
  on-wish′ (just M) = settle-at cleared M P L (f W)

-- Wrong: a wish is added without taking the earlier one away. Two wishes, two holders.
twice once : Nat
twice = places (settle-with (remember 0 (path 1) []) asked-once)
once  = places (settle-with (λ W → remember 0 (path 1) [] (forget 0 (path 1) W)) asked-once)

one-voice : (once ≡ 3) × (twice ≡ 0)
one-voice = refl , refl

-- Wrong: a lookup that finds all it needs leaves the wish of its session. When the other one
-- asks, the places go that were just used.
used-since : After
used-since = after 2 9 (two-share then clear 1 [] ∷ lookup 1 5 ∷ [])

ask-by-other : Wishes → Nat
ask-by-other W = go used-since
  where
  go : After → Nat
  go (heeding P _ , L) = places (by-wish (clear 0 []) (heeding P W) L)

used-counts : (ask-by-other (Heeding.wishes (fst used-since)) ≡ 3) × (ask-by-other (Heeding.wishes (fst asked-once)) ≡ 0)
used-counts = refl , refl

-- Wrong: at a release the row is read as it was before. The one that goes still counts, and
-- the places wait for a command that never comes.
at-release : (Ledger → Ledger → Ledger) → Nat
at-release which = go asked-once
  where
  go : After → Nat
  go (heeding P W , L) = by (by-family (each (release 0)) P L) (find (Named.sessions (Grouped.pool P)) (path 0))
    where
    by : Done Nat → Maybe (Member Nat) → Nat
    by ((o , P′) , L′) nothing  = Ledger.charged L′
    by ((o , P′) , L′) (just M) = places (settle-at released M P′ (which L L′) (forget-of (entry-of M) (path 0) W))

row-after : (at-release (λ before now → now) ≡ 0) × (at-release (λ before now → before) ≡ 3)
row-after = refl , refl
