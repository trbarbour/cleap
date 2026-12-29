{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33K, closed cases, and wrong ways refuted. The requests are CA29I's: `six` has three
-- keys, and `two` has one. Most histories are CA32L's and CA32S's.
module CA33K.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA14C.Program using (map)
open import CA28Q.Bounded using (Bounded)
open import CA29I.Controls using (Word ; word ; six ; two)
open import CA30K.Pool using (Question ; live ; tagged ; open-new ; fork ; lookup ; release ; clear)
open import CA31L.Common using (Member ; member ; entry-of ; given)
open import CA32K.Laws using (nodes ; entries)
open import CA32L.Controls using (_then_ ; three ; versions)
open import CA32S.Controls using (told-words ; totals ; last-release)
open import CA33K.Families

------------------------------------------------------------------------
-- 1. What is shown of a history

behind : (slots budget : Nat) → List (Act Nat) → Grouped Nat × Ledger
behind s b as = go as (nobody-yet s b) no-entries
  where
  go   : List (Act Nat) → Grouped Nat → Ledger → Grouped Nat × Ledger
  next : List (Act Nat) → Done Nat → Grouped Nat × Ledger
  go []       P L = P , L
  go (a ∷ as) P L = next as (by-family a P L)
  next as ((_ , P) , L) = go as P L

words : (slots budget : Nat) → List (Act Nat) → List Word
words s b as = map (λ r → word (fst (fst r))) (families as (nobody-yet s b) no-entries)

charges : (slots budget : Nat) → List (Act Nat) → List Nat
charges s b as = map (λ r → Ledger.charged (snd r)) (families as (nobody-yet s b) no-entries)

-- Which of the names 0 to 7 a group has
names-in : Group → List Nat
names-in G = go 8 0
  where
  put-if : Maybe ⊤ → Nat → List Nat → List Nat
  put-if nothing   n ns = ns
  put-if (just tt) n ns = n ∷ ns
  go : Nat → Nat → List Nat
  go zero    n = []
  go (suc k) n = put-if (find G (path n)) n (go k (suc n))

group-at-end : (slots budget : Nat) → List (Act Nat) → Nat → List Nat
group-at-end s b as f = names-in (members-of f (Grouped.groups (fst (behind s b as))))

-- How many groups are kept
groups-at-end : (slots budget : Nat) → List (Act Nat) → Nat
groups-at-end s b as = entries (Grouped.groups (fst (behind s b as)))

entry-at : (slots budget : Nat) → List (Act Nat) → Nat → Maybe (Maybe Nat)
entry-at s b as n = map-maybe entry-of (find (Named.sessions (Grouped.pool (fst (behind s b as)))) (path n))

row-at : (slots budget : Nat) → List (Act Nat) → Nat → Maybe (Nat × Nat)
row-at s b as j = find (Ledger.rows (snd (behind s b as))) (path j)

------------------------------------------------------------------------
-- 2. Who belongs together

-- Two families: 0 with the forks 2 and 3, of which 3 was forked from 2, and 1 with the fork 4
two-families : List (Act Nat)
two-families = each (open-new six) ∷ each (open-new six) ∷ each (fork 0) ∷ each (fork 2) ∷ each (fork 1) ∷ []

joined-as-born : (group-at-end 5 9 two-families 0 ≡ 0 ∷ 2 ∷ 3 ∷ []) × (group-at-end 5 9 two-families 1 ≡ 1 ∷ 4 ∷ []) × (group-at-end 5 9 two-families 2 ≡ []) × (groups-at-end 5 9 two-families ≡ 2)
joined-as-born = refl , refl , refl , refl

-- An index of one family goes to its members, and to nobody else.
first-extended : List (Act Nat)
first-extended = two-families then each (lookup 3 5) ∷ []

one-family-served : (map (entry-at 5 9 first-extended) (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ []) ≡ just (just 0) ∷ just nothing ∷ just (just 0) ∷ just (just 0) ∷ just nothing ∷ [])
                  × (row-at 5 9 first-extended 0 ≡ just (2 , 3))
                  × (map (entry-at 5 9 (first-extended then each (lookup 1 5) ∷ [])) (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ []) ≡ just (just 0) ∷ just (just 1) ∷ just (just 0) ∷ just (just 0) ∷ just (just 1) ∷ [])
                  × (row-at 5 9 (first-extended then each (lookup 1 5) ∷ []) 1 ≡ just (1 , 3))
one-family-served = refl , refl , refl , refl

-- The one that a family began with may go first. The family keeps its name, and goes with the
-- last member.
beginner-goes : (group-at-end 5 9 (two-families then each (release 0) ∷ []) 0 ≡ 2 ∷ 3 ∷ []) × (group-at-end 5 9 (two-families then each (release 0) ∷ each (fork 3) ∷ []) 0 ≡ 2 ∷ 3 ∷ 5 ∷ [])
              × (groups-at-end 5 9 (two-families then each (release 0) ∷ each (release 3) ∷ []) ≡ 2) × (groups-at-end 5 9 (two-families then each (release 0) ∷ each (release 3) ∷ each (release 2) ∷ []) ≡ 1)
beginner-goes = refl , refl , refl , refl

-- Names that nobody has, or that have gone, change no group.
stale-names : (group-at-end 5 9 (two-families then each (release 2) ∷ each (release 2) ∷ each (fork 2) ∷ each (release 7) ∷ []) 0 ≡ 0 ∷ 3 ∷ []) × (groups-at-end 5 9 (two-families then each (release 7) ∷ []) ≡ 2)
stale-names = refl , refl

------------------------------------------------------------------------
-- 3. The same as with a pass over all sessions

-- The last release, with a clear after each one: the charge, the rows and the groups
last-one : (charges 3 9 last-release ≡ totals 3 9 last-release) × (words 3 9 last-release ≡ told-words 3 9 last-release) × (groups-at-end 3 9 last-release ≡ 0) × (nodes (Ledger.rows (snd (behind 3 9 last-release))) ≡ 0)
last-one = refl , refl , refl , refl

-- Clears that name somebody twice, the one that asks, or one of another family
named-again : (charges 3 9 (three then together 1 (2 ∷ 2 ∷ []) [] ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ []) × (charges 3 9 (three then together 1 (0 ∷ 0 ∷ 1 ∷ 7 ∷ 2 ∷ []) [] ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 0 ∷ [])
            × (row-at 3 9 (three then together 1 (0 ∷ 0 ∷ 1 ∷ 7 ∷ 2 ∷ []) [] ∷ []) 1 ≡ just (2 , 0)) × (row-at 5 9 (first-extended then together 0 (1 ∷ 4 ∷ 2 ∷ []) [] ∷ []) 0 ≡ just (2 , 3))
named-again = refl , refl , refl , refl

-- Conflicting versions in one family: session 1 has the entry 2, and session 0 the entry 0. They
-- stay in one group, and an index goes only to the one that it is for.
conflict : (group-at-end 2 9 versions 0 ≡ 0 ∷ 1 ∷ []) × (row-at 2 9 versions 2 ≡ just (0 , 3)) × (row-at 2 9 versions 0 ≡ just (0 , 3))
         × (map (entry-at 2 9 (versions then together 1 [] [] ∷ [])) (0 ∷ 1 ∷ []) ≡ just (just 0) ∷ just (just 3) ∷ [])
conflict = refl , refl , refl , refl

edges : (words 0 9 (each (open-new six) ∷ each (lookup 0 0) ∷ []) ≡ told-words 0 9 (each (open-new six) ∷ each (lookup 0 0) ∷ [])) × (groups-at-end 0 9 (each (open-new six) ∷ []) ≡ 0)
      × (group-at-end 1 9 (each (open-new six) ∷ each (fork 0) ∷ []) 0 ≡ 0 ∷ []) × (charges 2 0 (each (open-new six) ∷ each (lookup 0 5) ∷ each (fork 0) ∷ []) ≡ 0 ∷ 0 ∷ 0 ∷ [])
edges = refl , refl , refl , refl

------------------------------------------------------------------------
-- 4. Wrong ways

-- Wrong: a release takes the session out of the map, and leaves its name in the group. Nobody
-- is served wrongly, since nobody stands there, but the walk gets longer with each fork.
come-and-go : (Path → Group → Group) → (rounds name : Nat) → Group → Group
come-and-go leaving zero    n G = G
come-and-go leaving (suc k) n G = come-and-go leaving k (suc n) (leaving (path n) (put (path n) tt G))

names-left : (nodes (come-and-go drop 20 0 leaf) ≡ 0) × (nodes (come-and-go (λ _ G → G) 20 0 leaf) ≡ 20)
names-left = refl , refl

-- Wrong: a fork joins the family of the session that it was forked from by that one's name, and
-- not by the family's. Session 3 was forked from 2, and is missed when an index is handed out.
handed-by : Index Group → List (Maybe Nat)
handed-by F = map (λ n → or-none (map-maybe entry-of (find T′ (path n)))) (0 ∷ 2 ∷ 3 ∷ [])
  where
  or-none : Maybe (Maybe Nat) → Maybe Nat
  or-none nothing  = nothing
  or-none (just e) = e
  T : Index (Member Nat)
  T = Named.sessions (Grouped.pool (fst (behind 5 9 two-families)))
  serve : Maybe (Member Nat) → Index (Member Nat)
  serve nothing                                        = leaf
  serve (just (member (tagged (live n q S) e) f)) = along (given 0 nothing q S 0) (members-of 0 F) T
  T′ : Index (Member Nat)
  T′ = serve (find T (path 0))

by-family-name by-forked-from : Index Group
by-family-name = join 0 3 (join 0 2 (join 0 0 leaf))
by-forked-from = join 2 3 (join 0 2 (join 0 0 leaf))

missed : (handed-by by-family-name ≡ just 0 ∷ just 0 ∷ just 0 ∷ []) × (handed-by by-forked-from ≡ just 0 ∷ just 0 ∷ nothing ∷ [])
missed = refl , refl

-- Wrong: the new row counts all members of the family. One that has an index of its own isn't
-- served. After both have gone, places stay charged.
after-both : Nat → Nat
after-both others = Ledger.charged (one-less (just 5) (one-less (just 0) (new-entry 5 others 1 (taken-off (just 2) (snd (behind 2 9 versions))))))

in-the-family served-of-them : Nat
in-the-family  = entries (members-of 0 (Grouped.groups (fst (behind 2 9 versions)))) - 1
served-of-them = total-along (serves 0 (just 2)) (members-of 0 (Grouped.groups (fst (behind 2 9 versions)))) (Named.sessions (Grouped.pool (fst (behind 2 9 versions)))) - 1

group-counted : (after-both served-of-them ≡ 0) × (after-both in-the-family ≡ 1)
group-counted = refl , refl
