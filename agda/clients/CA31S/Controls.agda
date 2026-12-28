{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31S, closed cases with tables written by hand, and wrong ways refuted. The requests
-- are CA29I's: `six` has three keys and `two` has one. A row is an identity, how many OTHER
-- sessions refer to it, and its places.
module CA31S.Controls where

open import Kics.Base
open import CA14C.Program using (map)
open import CA29I.Controls using (Word ; word ; six ; two ; cold-forks ; hot-prefix)
open import CA30K.Controls using (one-goes-on)
open import CA30K.Pool using (Command ; open-new ; fork ; lookup ; release ; clear)
open import CA31K.Rows using (find)
open import CA31L.Controls using (words ; charges ; parts-ways)
open import CA31S.Counted

------------------------------------------------------------------------
-- 1. What is shown of a history

-- The rows after each command
tables : (slots budget : Nat) → List (Command Nat) → List (List Row)
tables s b cs = map (λ r → Table.rows (snd r)) (history-by cs (none-yet s b) no-rows)

totals : (slots budget : Nat) → List (Command Nat) → List Nat
totals s b cs = map (λ r → Table.total (snd r)) (history-by cs (none-yet s b) no-rows)

-- The pool and the table behind a history
behind-by : List (Command Nat) → Commons Nat → Table → Commons Nat × Table
behind-by []       P t = P , t
behind-by (c ∷ cs) P t = go (told-by c P t)
  where
  go : Tabled Nat → Commons Nat × Table
  go ((_ , P′) , t′) = behind-by cs P′ t′

table-behind : (slots budget : Nat) → List (Command Nat) → Table
table-behind s b cs = snd (behind-by cs (none-yet s b) no-rows)

-- What the table behind a history says of an identity
found-behind : (slots budget : Nat) → List (Command Nat) → Nat → Maybe (Nat × Nat)
found-behind s b cs i = find i (Table.rows (table-behind s b cs))

------------------------------------------------------------------------
-- 2. Cold forks: the first number makes one row for all four at once, and a longer index
-- takes its place, again for all four.

cold : (tables 4 6 cold-forks ≡ [] ∷ [] ∷ [] ∷ [] ∷ [] ∷ (row 0 3 3 ∷ []) ∷ (row 0 3 3 ∷ []) ∷ (row 0 3 3 ∷ []) ∷ (row 1 3 5 ∷ []) ∷ [])
     × (totals 4 6 cold-forks ≡ charges 4 6 cold-forks)
cold = refl , refl

-- Hot forks: one reference more for each. If one session goes on, the row of the older index
-- goes with both references, and the new one has both.
hot : (tables 9 3 hot-prefix ≡ [] ∷ (row 0 0 3 ∷ []) ∷ (row 0 1 3 ∷ []) ∷ (row 0 2 3 ∷ []) ∷ (row 0 3 3 ∷ []) ∷ (row 0 3 3 ∷ []) ∷ [])
    × (tables 2 5 one-goes-on ≡ [] ∷ (row 0 0 3 ∷ []) ∷ (row 0 1 3 ∷ []) ∷ (row 1 1 5 ∷ []) ∷ [])
hot = refl , refl

-- A growth that fails: with room for four, number 5 is answered and not kept, and the table is
-- the one before it.
failed-growth : (tables 2 4 one-goes-on ≡ [] ∷ (row 0 0 3 ∷ []) ∷ (row 0 1 3 ∷ []) ∷ (row 0 1 3 ∷ []) ∷ [])
              × (totals 2 4 one-goes-on ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ [])
failed-growth = refl , refl

-- A member clears for itself, and grows again: its rows are its own, and the others' row stays.
-- With room for five the second growth fails.
apart-by-clear : (tables 2 9 parts-ways ≡ [] ∷ (row 0 0 3 ∷ []) ∷ (row 0 1 3 ∷ []) ∷ (row 1 0 0 ∷ row 0 0 3 ∷ []) ∷ (row 2 0 3 ∷ row 0 0 3 ∷ []) ∷ [])
               × (tables 2 5 parts-ways ≡ [] ∷ (row 0 0 3 ∷ []) ∷ (row 0 1 3 ∷ []) ∷ (row 1 0 0 ∷ row 0 0 3 ∷ []) ∷ (row 1 0 0 ∷ row 0 0 3 ∷ []) ∷ [])
apart-by-clear = refl , refl

------------------------------------------------------------------------
-- 3. The row goes with the last reference and not before, whoever asked first, and however the
-- references came about.

cold-releases hot-releases grown-releases : List (Command Nat)
cold-releases  = open-new six ∷ fork 0 ∷ fork 1 ∷ lookup 1 0 ∷ release 1 ∷ release 0 ∷ release 2 ∷ open-new two ∷ lookup 3 1 ∷ []
hot-releases   = open-new six ∷ lookup 0 0 ∷ fork 0 ∷ fork 1 ∷ release 0 ∷ release 2 ∷ release 1 ∷ open-new two ∷ lookup 3 1 ∷ []
grown-releases = open-new six ∷ lookup 0 0 ∷ fork 0 ∷ lookup 1 5 ∷ release 1 ∷ release 0 ∷ []

last-reference : (tables 3 3 cold-releases ≡ [] ∷ [] ∷ [] ∷ (row 0 2 3 ∷ []) ∷ (row 0 1 3 ∷ []) ∷ (row 0 0 3 ∷ []) ∷ [] ∷ [] ∷ (row 1 0 1 ∷ []) ∷ [])
               × (tables 3 3 hot-releases ≡ [] ∷ (row 0 0 3 ∷ []) ∷ (row 0 1 3 ∷ []) ∷ (row 0 2 3 ∷ []) ∷ (row 0 1 3 ∷ []) ∷ (row 0 0 3 ∷ []) ∷ [] ∷ [] ∷ (row 1 0 1 ∷ []) ∷ [])
               × (tables 2 5 grown-releases ≡ [] ∷ (row 0 0 3 ∷ []) ∷ (row 0 1 3 ∷ []) ∷ (row 1 1 5 ∷ []) ∷ (row 1 0 5 ∷ []) ∷ [] ∷ [])
               × (totals 2 5 grown-releases ≡ 0 ∷ 3 ∷ 3 ∷ 5 ∷ 5 ∷ 0 ∷ [])
last-reference = refl , refl , refl , refl

------------------------------------------------------------------------
-- 4. A stale identity has no row, whether it went by its last release or by a longer index,
-- and none of the operations makes one for it.

stale : (found-behind 3 3 cold-releases 0 ≡ nothing) × (found-behind 3 3 hot-releases 0 ≡ nothing) × (found-behind 2 5 one-goes-on 0 ≡ nothing) × (found-behind 2 5 one-goes-on 1 ≡ just (1 , 5))
      × (again (just 0) (table-behind 2 5 one-goes-on) ≡ table (row 1 1 5 ∷ []) 5)
      × (less (just 0) (table-behind 2 5 one-goes-on) ≡ table (row 1 1 5 ∷ []) 5)
      × (extended (just 0) (table-behind 2 5 one-goes-on) ≡ table (row 1 1 5 ∷ []) 5)
stale = refl , refl , refl , refl , refl , refl , refl

-- Edges: no slot, no budget, names that nobody has
edges : (tables 0 9 (open-new six ∷ lookup 0 0 ∷ []) ≡ [] ∷ [] ∷ [])
      × (tables 1 9 (open-new six ∷ lookup 0 0 ∷ fork 0 ∷ release 7 ∷ clear 7 [] ∷ []) ≡ [] ∷ (row 0 0 3 ∷ []) ∷ (row 0 0 3 ∷ []) ∷ (row 0 0 3 ∷ []) ∷ (row 0 0 3 ∷ []) ∷ [])
      × (tables 2 0 (open-new six ∷ lookup 0 3 ∷ fork 0 ∷ clear 0 [] ∷ release 1 ∷ []) ≡ [] ∷ [] ∷ [] ∷ [] ∷ [] ∷ [])
edges = refl , refl , refl

------------------------------------------------------------------------
-- 5. Wrong ways. Two sessions share an entry with three places, and one goes on to five.

two-share : Table
two-share = table-behind 2 5 (open-new six ∷ lookup 0 0 ∷ fork 0 ∷ [])

-- Right: the old row goes as a whole, and the new one has a reference for the sibling too.
right-way : Table
right-way = for-all 1 1 5 (extended (just 0) two-share)

as-in-the-pool : table-behind 2 5 one-goes-on ≡ right-way
as-in-the-pool = refl

-- Wrong: only the session that asked is counted. Its release then drops the row, though the
-- sibling has five places.
sibling-uncounted : Table
sibling-uncounted = for-all 1 0 5 (extended (just 0) two-share)

siblings : (Table.total (less (just 1) right-way) ≡ 5) × (Table.total (less (just 1) sibling-uncounted) ≡ 0)
siblings = refl , refl

-- Wrong: the old row loses only the reference of the session that asked. Three places are
-- charged to nobody, and stay charged after both releases.
old-row-stays : Table
old-row-stays = for-all 1 1 5 (less (just 0) two-share)

after-both : Table → Nat
after-both t = Table.total (less (just 1) (less (just 1) t))

charged-to-nobody : (Table.total right-way ≡ 5) × (Table.total old-row-stays ≡ 8) × (after-both right-way ≡ 0) × (after-both old-row-stays ≡ 3)
charged-to-nobody = refl , refl , refl , refl

-- Wrong: a growth that fails, but the old row that was set aside for it is not put back.
not-put-back : (totals 2 4 one-goes-on ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ []) × (Table.total (extended (just 0) two-share) ≡ 0)
not-put-back = refl , refl

-- What is told is CA31L's.
same-words : (map (λ r → word (fst (fst r))) (history-by cold-releases (none-yet 3 3) no-rows) ≡ words 3 3 cold-releases)
           × (map (λ r → word (fst (fst r))) (history-by parts-ways (none-yet 2 5) no-rows) ≡ words 2 5 parts-ways)
same-words = refl , refl
