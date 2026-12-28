{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31K, closed cases with tables written by hand, and wrong ways refuted. The requests
-- are CA29I's: `six` has three keys and `two` has one.
module CA31K.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA14C.Program using (map)
open import CA29I.Controls using (Word ; new ; new-shared ; gave ; done ; no ; word ; six ; two ; hot-prefix)
open import CA30K.Controls using (clear-a-part ; one-goes-on)
open import CA31K.Table
open import CA31K.Rows using (find)

------------------------------------------------------------------------
-- 1. What is shown of a history

-- The rows after each command
tables : Policy → (slots budget : Nat) → List (Command Nat) → List (List Row)
tables p s b cs = map (λ r → Table.rows (snd r)) (history-by p cs (empty s b) no-rows)

totals : Policy → (slots budget : Nat) → List (Command Nat) → List Nat
totals p s b cs = map (λ r → Table.total (snd r)) (history-by p cs (empty s b) no-rows)

-- The table behind a history
behind-by : Policy → List (Command Nat) → Pool Nat → Table → Table
behind-by p []       P t = t
behind-by p (c ∷ cs) P t = go (told-by p c P t)
  where
  go : Tabled Nat → Table
  go ((_ , P′) , t′) = behind-by p cs P′ t′

-- What the table behind a history says of an identity
found-behind : Policy → (slots budget : Nat) → List (Command Nat) → Nat → Maybe (Nat × Nat)
found-behind p s b cs i = find i (Table.rows (behind-by p cs (empty s b) no-rows))

------------------------------------------------------------------------
-- 2. A hot prefix: one row, and each fork is one reference more.

hot : tables keep-all 9 3 hot-prefix ≡ [] ∷ (row 0 0 3 ∷ []) ∷ (row 0 1 3 ∷ []) ∷ (row 0 2 3 ∷ []) ∷ (row 0 3 3 ∷ []) ∷ (row 0 3 3 ∷ []) ∷ []
hot = refl

-- One session goes on to an entry of its own, and the other one keeps the old row.
goes-on : (tables keep-all 2 8 one-goes-on ≡ [] ∷ (row 0 0 3 ∷ []) ∷ (row 0 1 3 ∷ []) ∷ (row 1 0 5 ∷ row 0 0 3 ∷ []) ∷ [])
        × (totals keep-all 2 8 one-goes-on ≡ 0 ∷ 3 ∷ 3 ∷ 8 ∷ [])
goes-on = refl , refl

------------------------------------------------------------------------
-- 3. A growth that fails changes nothing: with room for seven, number 5 is answered and not
-- kept, and the table is the one before it.

failed-growth : (tables keep-all 2 7 one-goes-on ≡ [] ∷ (row 0 0 3 ∷ []) ∷ (row 0 1 3 ∷ []) ∷ (row 0 1 3 ∷ []) ∷ [])
              × (totals keep-all 2 7 one-goes-on ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ [])
failed-growth = refl , refl

------------------------------------------------------------------------
-- 4. Clear while shared. The old row loses one reference and stays. The smaller entry is a
-- new row if it fits, and otherwise the session has no reference.

clear-shared : (tables keep-all 2 8 clear-a-part ≡ [] ∷ (row 0 0 3 ∷ []) ∷ (row 1 0 5 ∷ []) ∷ (row 1 1 5 ∷ []) ∷ (row 2 0 3 ∷ row 1 0 5 ∷ []) ∷ (row 2 0 3 ∷ row 1 0 5 ∷ []) ∷ [])
             × (tables keep-all 2 7 clear-a-part ≡ [] ∷ (row 0 0 3 ∷ []) ∷ (row 1 0 5 ∷ []) ∷ (row 1 1 5 ∷ []) ∷ (row 1 0 5 ∷ []) ∷ (row 1 0 5 ∷ []) ∷ [])
clear-shared = refl , refl

------------------------------------------------------------------------
-- 5. The row goes with the last reference, and not before.

releases : List (Command Nat)
releases = open-new six ∷ lookup 0 0 ∷ fork 0 ∷ fork 1 ∷ release 0 ∷ release 2 ∷ release 1 ∷ open-new two ∷ lookup 3 1 ∷ []

last-reference : (tables keep-all 3 3 releases ≡ [] ∷ (row 0 0 3 ∷ []) ∷ (row 0 1 3 ∷ []) ∷ (row 0 2 3 ∷ []) ∷ (row 0 1 3 ∷ []) ∷ (row 0 0 3 ∷ []) ∷ [] ∷ [] ∷ (row 1 0 1 ∷ []) ∷ [])
               × (totals keep-all 3 3 releases ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 0 ∷ 0 ∷ 1 ∷ [])
last-reference = refl , refl

-- An entry that is given up loses its row at once, with all its references.
given-up : tables oldest-first 3 3 (open-new six ∷ lookup 0 0 ∷ fork 0 ∷ open-new two ∷ lookup 2 1 ∷ []) ≡ [] ∷ (row 0 0 3 ∷ []) ∷ (row 0 1 3 ∷ []) ∷ (row 0 1 3 ∷ []) ∷ (row 1 0 1 ∷ []) ∷ []
given-up = refl

------------------------------------------------------------------------
-- 6. A stale identity has no row, and none of the operations makes one for it.

stale : (found-behind keep-all 3 3 releases 0 ≡ nothing) × (found-behind keep-all 3 3 releases 1 ≡ just (0 , 1))
      × (again (just 0) (behind-by keep-all releases (empty 3 3) no-rows) ≡ table (row 1 0 1 ∷ []) 1)
      × (less (just 0) (behind-by keep-all releases (empty 3 3) no-rows) ≡ table (row 1 0 1 ∷ []) 1)
      × (shared-row (just 0) (behind-by keep-all releases (empty 3 3) no-rows) ≡ false)
stale = refl , refl , refl , refl , refl

-- Edges: no slot, no session, and nothing to give back
edges : (tables keep-all 0 9 (open-new six ∷ lookup 0 0 ∷ []) ≡ [] ∷ [] ∷ [])
      × (tables keep-all 1 9 (open-new six ∷ lookup 0 0 ∷ fork 0 ∷ release 7 ∷ clear 7 [] ∷ []) ≡ [] ∷ (row 0 0 3 ∷ []) ∷ (row 0 0 3 ∷ []) ∷ (row 0 0 3 ∷ []) ∷ (row 0 0 3 ∷ []) ∷ [])
      × (tables oldest-first 2 0 (open-new six ∷ lookup 0 3 ∷ fork 0 ∷ clear 0 [] ∷ release 1 ∷ []) ≡ [] ∷ [] ∷ [] ∷ [] ∷ [] ∷ [])
edges = refl , refl , refl

------------------------------------------------------------------------
-- 7. Wrong ways

shared-by-two : Table
shared-by-two = behind-by keep-all (open-new six ∷ lookup 0 0 ∷ fork 0 ∷ []) (empty 3 5) no-rows

-- Wrong: a fork that isn't counted. The first release then drops the row, though the other
-- session still has three places.
uncounted : Table
uncounted = behind-by keep-all (open-new six ∷ lookup 0 0 ∷ []) (empty 3 5) no-rows

fork-uncounted : (less (just 0) uncounted ≡ no-rows) × (less (just 0) shared-by-two ≡ table (row 0 0 3 ∷ []) 3)
fork-uncounted = refl , refl

-- Wrong: a growth that fails, but the reference that was set aside for it is not put back.
not-put-back : Table → Table
not-put-back t = less (just 0) t

growth-forgets : (totals keep-all 2 4 (open-new six ∷ lookup 0 0 ∷ lookup 0 5 ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ [])
               × (Table.total (not-put-back uncounted) ≡ 0)
growth-forgets = refl , refl

-- Wrong: the places are given back with each reference, and not with the last one.
each-gives-back : Table → Table
each-gives-back (table (row i (suc n) w ∷ rs) t) = table (row i n w ∷ rs) (t - w)
each-gives-back t                                = t

given-back-early : (Table.total (each-gives-back shared-by-two) ≡ 0) × (Table.total (less (just 0) shared-by-two) ≡ 3)
given-back-early = refl , refl

same-words : map (λ r → word (fst (fst r))) (history-by keep-all releases (empty 3 3) no-rows)
           ≡ new 0 ∷ gave (just 0) ∷ new-shared 1 ∷ new-shared 2 ∷ done ∷ done ∷ done ∷ new 3 ∷ gave (just 11) ∷ []
same-words = refl
