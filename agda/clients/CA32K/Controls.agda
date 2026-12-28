{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32K, closed cases, and wrong ways refuted. The requests are CA29I's: `six` has three
-- keys and `two` has one. The histories are CA31S's, and some with names that are far apart.
module CA32K.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA14C.Program using (map)
open import CA29I.Controls using (Word ; word ; six ; two ; cold-forks ; hot-prefix)
open import CA30K.Controls using (one-goes-on)
open import CA30K.Pool using (Command ; open-new ; fork ; lookup ; release ; clear)
open import CA31L.Common using (Member ; member ; called ; entry-of)
open import CA31L.Controls using (words ; charges ; parts-ways)
open import CA31S.Controls using (tables ; cold-releases ; hot-releases ; grown-releases)
open import CA31S.Counted using (Row ; row ; Table ; table ; no-rows ; extended ; for-all ; less)
open import CA32K.Laws using (met ; nodes ; entries)
open import CA32K.Named

------------------------------------------------------------------------
-- 1. What is shown of a history

told-words : (slots budget : Nat) → List (Command Nat) → List Word
told-words s b cs = map (λ r → word (fst (fst r))) (steps cs (nobody s b) no-rows)

rows-told : (slots budget : Nat) → List (Command Nat) → List (List Row)
rows-told s b cs = map (λ r → Table.rows (snd r)) (steps cs (nobody s b) no-rows)

totals : (slots budget : Nat) → List (Command Nat) → List Nat
totals s b cs = map (λ r → Table.total (snd r)) (steps cs (nobody s b) no-rows)

behind : (slots budget : Nat) → List (Command Nat) → Named Nat × Table
behind s b cs = go cs (nobody s b) no-rows
  where
  go   : List (Command Nat) → Named Nat → Table → Named Nat × Table
  next : List (Command Nat) → Step Nat → Named Nat × Table
  go []       P t = P , t
  go (c ∷ cs) P t = next cs (step c P t)
  next cs ((_ , P) , t) = go cs P t

map-behind : (slots budget : Nat) → List (Command Nat) → Index (Member Nat)
map-behind s b cs = Named.sessions (fst (behind s b cs))

-- Who stands under a name: the session's name and its entry
at-name : (slots budget : Nat) → List (Command Nat) → Nat → Maybe (Nat × Maybe Nat)
at-name s b cs n = map-maybe (λ M → called M , entry-of M) (find (map-behind s b cs) (path n))

------------------------------------------------------------------------
-- 2. Paths. The names 0, 1 to 2, 3 to 6, 7 to 14 have 0, 1, 2, 3 steps.

some-paths : map path (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ 7 ∷ [])
           ≡ [] ∷ (false ∷ []) ∷ (true ∷ []) ∷ (false ∷ false ∷ []) ∷ (true ∷ false ∷ []) ∷ (false ∷ true ∷ []) ∷ (true ∷ true ∷ []) ∷ (false ∷ false ∷ false ∷ []) ∷ []
some-paths = refl

------------------------------------------------------------------------
-- 3. The same words and rows as the list, command by command

same-words : (told-words 4 6 cold-forks ≡ words 4 6 cold-forks) × (told-words 9 3 hot-prefix ≡ words 9 3 hot-prefix) × (told-words 2 5 parts-ways ≡ words 2 5 parts-ways)
same-words = refl , refl , refl

same-rows : (rows-told 4 6 cold-forks ≡ tables 4 6 cold-forks) × (rows-told 2 5 one-goes-on ≡ tables 2 5 one-goes-on) × (rows-told 2 4 one-goes-on ≡ tables 2 4 one-goes-on)
          × (rows-told 2 9 parts-ways ≡ tables 2 9 parts-ways) × (rows-told 2 5 parts-ways ≡ tables 2 5 parts-ways)
same-rows = refl , refl , refl , refl , refl

last-reference : (rows-told 3 3 cold-releases ≡ tables 3 3 cold-releases) × (rows-told 3 3 hot-releases ≡ tables 3 3 hot-releases) × (totals 2 5 grown-releases ≡ 0 ∷ 3 ∷ 3 ∷ 5 ∷ 5 ∷ 0 ∷ [])
last-reference = refl , refl , refl

-- A longer index goes to the sibling too. One that a member made for itself after a clear
-- doesn't.
members-served : (at-name 2 5 one-goes-on 0 ≡ just (0 , just 1)) × (at-name 2 5 one-goes-on 1 ≡ just (1 , just 1))
               × (at-name 2 9 parts-ways 0 ≡ just (0 , just 0)) × (at-name 2 9 parts-ways 1 ≡ just (1 , just 2))
members-served = refl , refl , refl , refl

------------------------------------------------------------------------
-- 4. Names that are far apart. Twenty forks, each released before the next one, and then one
-- that stays: the sessions 0 and 21 are left.

again-and-again : (rounds name : Nat) → List (Command Nat) → List (Command Nat)
again-and-again zero    n cs = cs
again-and-again (suc k) n cs = fork 0 ∷ release n ∷ again-and-again k (suc n) cs

sparse : List (Command Nat) → List (Command Nat)
sparse cs = open-new six ∷ lookup 0 0 ∷ again-and-again 20 1 (fork 0 ∷ cs)

-- The way to 21 has four steps, so there are five nodes, and there was never one more.
sparse-map : (entries (map-behind 2 3 (sparse [])) ≡ 2) × (nodes (map-behind 2 3 (sparse [])) ≡ 5) × (nodes (map-behind 2 3 (sparse (release 21 ∷ []))) ≡ 1)
           × (nodes (map-behind 2 3 (sparse (release 21 ∷ release 0 ∷ []))) ≡ 0)
sparse-map = refl , refl , refl , refl

-- A name that was released, one that is never given, and one that stands above a session
nobody-there : (at-name 2 3 (sparse []) 21 ≡ just (21 , just 0)) × (at-name 2 3 (sparse []) 20 ≡ nothing) × (at-name 2 3 (sparse []) 1000 ≡ nothing) × (at-name 2 3 (sparse []) 1 ≡ nothing)
             × (met (map-behind 2 3 (sparse [])) (path 1000) ≡ 2) × (met (map-behind 2 3 (sparse [])) (path 21) ≡ 5)
nobody-there = refl , refl , refl , refl , refl , refl

-- Commands about names that nobody has are refused, and leave the pool as it is.
invalid : List (Command Nat)
invalid = lookup 7 0 ∷ fork 7 ∷ release 7 ∷ clear 7 [] ∷ []

state : (slots budget : Nat) → List (Command Nat) → (Nat × Nat × Nat × Nat) × (Maybe (Nat × Maybe Nat) × Maybe (Nat × Maybe Nat)) × Table
state s b cs = (Named.next P , Named.fresh-id P , Named.count P , nodes (Named.sessions P)) , (at-name s b cs 0 , at-name s b cs 21) , snd (behind s b cs)
  where P = fst (behind s b cs)

refused-names : (state 2 3 (sparse []) ≡ ((22 , 1 , 2 , 5) , (just (0 , just 0) , just (21 , just 0)) , table (row 0 1 3 ∷ []) 3))
              × (state 2 3 (sparse invalid) ≡ ((22 , 1 , 2 , 5) , (just (0 , just 0) , just (21 , just 0)) , table (row 0 1 3 ∷ []) 3))
              × (told-words 2 3 (open-new six ∷ release 0 ∷ lookup 0 0 ∷ fork 0 ∷ release 0 ∷ clear 0 [] ∷ []) ≡ words 2 3 (open-new six ∷ release 0 ∷ lookup 0 0 ∷ fork 0 ∷ release 0 ∷ clear 0 [] ∷ []))
refused-names = refl , refl , refl

-- A released name isn't given again.
fresh-again : (at-name 1 3 (open-new six ∷ release 0 ∷ open-new two ∷ []) 0 ≡ nothing) × (at-name 1 3 (open-new six ∷ release 0 ∷ open-new two ∷ []) 1 ≡ just (1 , nothing))
fresh-again = refl , refl

-- Edges: no slot, no budget
edges : (rows-told 0 9 (open-new six ∷ lookup 0 0 ∷ []) ≡ [] ∷ [] ∷ [])
      × (told-words 0 9 (open-new six ∷ lookup 0 0 ∷ []) ≡ words 0 9 (open-new six ∷ lookup 0 0 ∷ []))
      × (rows-told 2 0 (open-new six ∷ lookup 0 3 ∷ fork 0 ∷ clear 0 [] ∷ release 1 ∷ []) ≡ [] ∷ [] ∷ [] ∷ [] ∷ [] ∷ [])
edges = refl , refl , refl

------------------------------------------------------------------------
-- 5. Wrong ways

-- Wrong: a release empties the node and leaves the branch. Nobody is found there, but the
-- branches of all names that were ever given stay.
drop-loose : {E : Set} → Path → Index E → Index E
drop-loose p           leaf         = leaf
drop-loose []          (node l x r) = node l nothing r
drop-loose (false ∷ p) (node l x r) = node (drop-loose p l) x r
drop-loose (true ∷ p)  (node l x r) = node l x (drop-loose p r)

come-and-go : ({E : Set} → Path → Index E → Index E) → (rounds name : Nat) → Index Nat → Index Nat
come-and-go dropping zero    n T = T
come-and-go dropping (suc k) n T = come-and-go dropping k (suc n) (dropping (path n) (put (path n) n T))

branches-left : (nodes (come-and-go drop 20 0 leaf) ≡ 0) × (nodes (come-and-go drop-loose 20 0 leaf) ≡ 20) × (find (come-and-go drop-loose 20 0 leaf) (path 7) ≡ nothing)
branches-left = refl , refl , refl

-- Wrong: the pass over the map serves the one that asks as well, and a row counts OTHER
-- references. If it isn't taken off, five places are charged after everybody is released.
two-share : Named Nat × Table
two-share = behind 2 5 (open-new six ∷ lookup 0 0 ∷ fork 0 ∷ [])

new-row : (Nat → Nat) → Table
new-row others = for-all 1 (others (total (serves 0 (just 0)) (Named.sessions (fst two-share)))) 5 (extended (just 0) (snd two-share))

after-both : Table → Nat
after-both t = Table.total (less (just 1) (less (just 1) t))

asker-counted : (new-row (λ n → n - 1) ≡ snd (behind 2 5 one-goes-on)) × (after-both (new-row (λ n → n - 1)) ≡ 0) × (after-both (new-row (λ n → n)) ≡ 5)
asker-counted = refl , refl , refl

-- Wrong: paths with at most two steps. Then 3 and 7 are one name, and the later one takes the
-- other's place.
short-path : Nat → Path
short-path n = path-in 2 n

one-place : (find (put (path 7) 7 (put (path 3) 3 leaf)) (path 3) ≡ just 3) × (find (put (short-path 7) 7 (put (short-path 3) 3 leaf)) (short-path 3) ≡ just 7)
one-place = refl , refl
