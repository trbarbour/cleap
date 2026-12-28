{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32S, closed cases, and wrong ways refuted. The requests are CA29I's: `six` has three
-- keys, and `two` has one. The histories are CA32L's, and each result is also what its list of
-- sessions has.
module CA32S.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA14C.Program using (map)
open import CA28Q.Bounded using (Bounded ; evict)
open import CA29I.Controls using (Word ; word ; six ; no ; done ; new ; gave)
open import CA30K.Pool using (live ; tagged ; is ; open-new ; fork ; lookup ; release ; clear ; no-session)
open import CA31L.Common using (Member ; member ; called ; entry-of)
open import CA31L.Controls using (parts-ways)
open import CA31S.Counted using (Row ; row ; Table ; table ; no-rows ; less)
open import CA32K.Laws using (nodes)
open import CA32L.Controls using (said ; charged ; _then_ ; three ; versions ; too-early ; in-time ; two-share)
open import CA32S.Indexed

------------------------------------------------------------------------
-- 1. What is shown of a history

told-words : (slots budget : Nat) → List (Act Nat) → List Word
told-words s b as = map (λ r → word (fst (fst r))) (acts-by as (nobody s b) no-rows)

totals : (slots budget : Nat) → List (Act Nat) → List Nat
totals s b as = map (λ r → Table.total (snd r)) (acts-by as (nobody s b) no-rows)

behind : (slots budget : Nat) → List (Act Nat) → Named Nat × Table
behind s b as = go as (nobody s b) no-rows
  where
  go   : List (Act Nat) → Named Nat → Table → Named Nat × Table
  next : List (Act Nat) → Step Nat → Named Nat × Table
  go []       P t = P , t
  go (a ∷ as) P t = next as (indexed a P t)
  next as ((_ , P) , t) = go as P t

-- The table at the end: each entry, how many OTHERS refer to it, and its places
rows-at-end : (slots budget : Nat) → List (Act Nat) → List Row
rows-at-end s b as = Table.rows (snd (behind s b as))

-- The entries that the sessions 0, 1 and 2 have at the end
entries-at-end : (slots budget : Nat) → List (Act Nat) → List (Maybe (Maybe Nat))
entries-at-end s b as = map (λ n → map-maybe entry-of (find (Named.sessions (fst (behind s b as))) (path n))) (0 ∷ 1 ∷ 2 ∷ [])

-- The next identity, how many sessions there are, and how many nodes the map has
sizes : (slots budget : Nat) → List (Act Nat) → Nat × (Nat × Nat)
sizes s b as = Named.fresh-id P , (Named.count P , nodes (Named.sessions P))
  where P = fst (behind s b as)

------------------------------------------------------------------------
-- 2. Repeated clears. Three sessions have one index of three places.

-- In vain, by one and by two of them: no row, no identity and no session changes.
in-vain : List (Act Nat)
in-vain = together 1 [] [] ∷ together 1 (2 ∷ []) [] ∷ together 0 (1 ∷ []) [] ∷ together 1 [] [] ∷ []

repeated : (totals 3 9 (three then in-vain) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ []) × (rows-at-end 3 9 (three then in-vain) ≡ row 0 2 3 ∷ [])
         × (entries-at-end 3 9 (three then in-vain) ≡ just (just 0) ∷ just (just 0) ∷ just (just 0) ∷ []) × (sizes 3 9 (three then in-vain) ≡ sizes 3 9 three)
repeated = refl , refl , refl , refl

-- All are named. The row of the new entry counts the same two others. Again nothing is left to
-- give back, so no identity is used, however often it is asked.
all-of-them : List (Act Nat)
all-of-them = together 1 (2 ∷ 0 ∷ []) [] ∷ together 0 (1 ∷ 2 ∷ []) [] ∷ together 1 (2 ∷ 0 ∷ []) [] ∷ []

given-back-once : (totals 3 9 (three then all-of-them) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 0 ∷ 0 ∷ 0 ∷ []) × (rows-at-end 3 9 (three then all-of-them) ≡ row 1 2 0 ∷ [])
                × (entries-at-end 3 9 (three then all-of-them) ≡ just (just 1) ∷ just (just 1) ∷ just (just 1) ∷ []) × (sizes 3 9 (three then all-of-them) ≡ (2 , (3 , 3)))
given-back-once = refl , refl , refl , refl

-- In two parts: the side on which number 5 stands, and then the rest
in-parts : (totals 3 9 (three then together 1 (2 ∷ 0 ∷ []) (true ∷ []) ∷ together 2 (0 ∷ 1 ∷ []) [] ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 1 ∷ 0 ∷ [])
in-parts = refl

------------------------------------------------------------------------
-- 3. The last release

-- The same clear is made after each release. Only when nobody else is left, it gives all back.
-- After the last session has gone, no row and no node is left.
last-release : List (Act Nat)
last-release = three then together 1 [] [] ∷ each (release 0) ∷ together 1 [] [] ∷ each (release 2) ∷ together 1 [] [] ∷ each (release 1) ∷ []

released-last : (totals 3 9 last-release ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 0 ∷ 0 ∷ []) × (rows-at-end 3 9 last-release ≡ []) × (sizes 3 9 last-release ≡ (2 , (0 , 0)))
released-last = refl , refl , refl

-- The smaller index is released member by member. Its places go with the last one.
smaller-released : totals 3 9 (three then together 0 (1 ∷ 2 ∷ []) (true ∷ []) ∷ each (release 1) ∷ each (release 0) ∷ each (release 2) ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 1 ∷ 1 ∷ 1 ∷ 0 ∷ []
smaller-released = refl

-- A clear before the sibling goes isn't remembered, and the other request finds no room.
early-and-late : (totals 2 3 (map thrifty too-early) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ []) × (totals 2 3 (map thrifty in-time) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 0 ∷ 0 ∷ 1 ∷ [])
early-and-late = refl , refl

------------------------------------------------------------------------
-- 4. Who is counted

-- Conflicting versions, made by CA31L's own clear: session 1 has the entry 2, and session 0 the
-- entry 0. A clear by one of them is about its own row, whoever is named beside.
conflict : (rows-at-end 2 9 versions ≡ row 2 0 3 ∷ row 0 0 3 ∷ []) × (rows-at-end 2 9 (versions then together 1 [] [] ∷ []) ≡ row 3 0 0 ∷ row 0 0 3 ∷ [])
         × (rows-at-end 2 9 (versions then together 1 (0 ∷ []) [] ∷ []) ≡ row 3 0 0 ∷ row 0 0 3 ∷ [])
         × (totals 2 9 (versions then together 1 [] [] ∷ together 0 [] [] ∷ []) ≡ charged 2 9 (versions then together 1 [] [] ∷ together 0 [] [] ∷ []))
conflict = refl , refl , refl , refl

-- A name that is given twice, the name of the one that asks, and names that nobody has
names-again : (totals 3 9 (three then together 1 (2 ∷ 2 ∷ []) [] ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ []) × (totals 3 9 (three then together 1 (1 ∷ 1 ∷ []) [] ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ [])
            × (totals 3 9 (three then together 1 (7 ∷ 8 ∷ []) [] ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ []) × (totals 3 9 (three then together 1 (0 ∷ 0 ∷ 1 ∷ 7 ∷ 2 ∷ []) [] ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 0 ∷ [])
names-again = refl , refl , refl , refl

-- A member that joined after the others had an index, and one that has none yet
newcomer : List (Act Nat)
newcomer = each (open-new six) ∷ each (fork 0) ∷ each (lookup 0 5) ∷ each (fork 1) ∷ []

served-too : (rows-at-end 3 9 newcomer ≡ row 0 2 3 ∷ []) × (rows-at-end 3 9 (newcomer then together 0 (1 ∷ 2 ∷ []) [] ∷ []) ≡ row 1 2 0 ∷ [])
served-too = refl , refl

edges : (told-words 1 9 (together 0 [] [] ∷ each (open-new six) ∷ together 0 [] [] ∷ each (lookup 0 5) ∷ together 7 (0 ∷ []) [] ∷ []) ≡ no no-session ∷ new 0 ∷ done ∷ gave (just 7) ∷ no no-session ∷ [])
      × (totals 1 9 (together 0 [] [] ∷ each (open-new six) ∷ together 0 [] [] ∷ each (lookup 0 5) ∷ together 7 (0 ∷ []) [] ∷ []) ≡ 0 ∷ 0 ∷ 0 ∷ 3 ∷ 3 ∷ [])
      × (totals 2 0 (map thrifty parts-ways) ≡ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ [])
edges = refl , refl , refl

-- The same words as the scan's
same-words : (told-words 2 3 (map thrifty too-early) ≡ said 2 3 (map thrifty too-early)) × (told-words 2 9 (map thrifty parts-ways) ≡ said 2 9 (map thrifty parts-ways))
same-words = refl , refl

------------------------------------------------------------------------
-- 5. Wrong ways

shared-by : List (Act Nat) → Named Nat × Table
shared-by = behind 3 9

-- Wrong: names are counted, and not sessions. Whoever is named twice counts twice.
names-counted : Nat → List Nat → Index (Member Nat) → Nat
names-counted j []       T = 0
names-counted j (n ∷ ns) T = by (find T (path n)) + names-counted j ns T
  where
  by : Maybe (Member Nat) → Nat
  by nothing  = 0
  by (just M) = one-if (is j (entry-of M))

keepers-by : (Nat → List Nat → Index (Member Nat) → Nat) → List Nat → Nat
keepers-by count ns = others-in 0 (snd (shared-by three)) - count 0 ns (drop (path 1) (Named.sessions (fst (shared-by three))))

-- Session 1 asks, and names session 2 twice. Session 0 keeps the index.
twice-named : (keepers-by given-up (2 ∷ 2 ∷ []) ≡ 1) × (keepers-by names-counted (2 ∷ 2 ∷ []) ≡ 0) × (keepers-by names-counted (2 ∷ []) ≡ 1)
twice-named = refl , refl , refl

-- Wrong: the new row doesn't count the others. Then the first release takes the places off,
-- though a sibling still has them.
alone-in-row : Table → Table
alone-in-row (table (row i n w ∷ rs) t) = table (row i 0 w ∷ rs) t
alone-in-row t                          = t

after-part : Table
after-part = snd (behind 2 9 (two-share then together 1 (0 ∷ []) (true ∷ []) ∷ []))

others-forgotten : (Table.total (less (just 1) after-part) ≡ 1) × (Table.total (less (just 1) (alone-in-row after-part)) ≡ 0) × (Table.total (less (just 1) (less (just 1) after-part)) ≡ 0)
others-forgotten = refl , refl , refl
