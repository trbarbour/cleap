{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32L, closed cases with results written by hand, and wrong ways refuted. The requests
-- are CA29I's: `six` has three keys, and `two` has one.
module CA32L.Controls where

open import Kics.Base
open import CA14C.Program using (map)
open import CA28Q.Bounded using (Bounded ; evict)
open import CA29I.Controls using (Word ; new ; new-shared ; gave ; done ; no ; word ; six ; two)
open import CA30K.Pool using (live ; tagged ; charge ; Command ; open-new ; fork ; lookup ; release ; clear ; no-session)
open import CA31L.Controls using (shown ; words ; charges ; parts-ways)
open import CA32L.Thrift

------------------------------------------------------------------------
-- 1. What is shown of a history

said : (slots budget : Nat) → List (Act Nat) → List Word
said s b as = map (λ r → word (fst r)) (acts as (none-yet s b))

charged : (slots budget : Nat) → List (Act Nat) → List Nat
charged s b as = map (λ r → charge (bare (Commons.members (snd r)))) (acts as (none-yet s b))

after : List (Act Nat) → Commons Nat → Commons Nat
after []       P = P
after (a ∷ as) P = after as (snd (act a P))

-- Each session at the end: its name, its family, its entry, and how many places it has
left-with : (slots budget : Nat) → List (Act Nat) → List (Nat × (Nat × (Maybe Nat × Nat)))
left-with s b as = shown (after as (none-yet s b))

infixr 5 _then_
_then_ : {E : Set} → List E → List E → List E
[]       then ys = ys
(x ∷ xs) then ys = x ∷ (xs then ys)

------------------------------------------------------------------------
-- 2. Three sessions of a family with one index of three places

three : List (Act Nat)
three = each (open-new six) ∷ each (lookup 0 5) ∷ each (fork 0) ∷ each (fork 0) ∷ []

-- One of them, and two of them: a proper part of the family. Nothing changes.
proper-subset : (left-with 3 9 (three then together 1 [] [] ∷ []) ≡ (1 , 0 , just 0 , 3) ∷ (2 , 0 , just 0 , 3) ∷ (0 , 0 , just 0 , 3) ∷ [])
              × (left-with 3 9 (three then together 1 (2 ∷ []) [] ∷ []) ≡ (1 , 0 , just 0 , 3) ∷ (2 , 0 , just 0 , 3) ∷ (0 , 0 , just 0 , 3) ∷ [])
              × (charged 3 9 (three then together 1 (2 ∷ []) [] ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ [])
proper-subset = refl , refl , refl

-- All three are named, in any order, and one name twice. All places are given back, and the
-- family still has one index.
whole-family : (left-with 3 9 (three then together 1 (2 ∷ 0 ∷ []) [] ∷ []) ≡ (1 , 0 , just 1 , 0) ∷ (2 , 0 , just 1 , 0) ∷ (0 , 0 , just 1 , 0) ∷ [])
             × (charged 3 9 (three then together 0 (1 ∷ 1 ∷ 2 ∷ []) [] ∷ each (lookup 2 5) ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 0 ∷ 3 ∷ [])
whole-family = refl , refl

-- Only a part of the index goes: the side on which number 5 stands
part-of-it : (charged 3 9 (three then together 1 (2 ∷ 0 ∷ []) (true ∷ []) ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 1 ∷ [])
part-of-it = refl

-- The last reference. As long as a sibling is there, a clear changes nothing. After its release
-- the same clear gives all back.
last-reference : charged 3 9 (three then together 1 [] [] ∷ each (release 0) ∷ together 1 [] [] ∷ each (release 2) ∷ together 1 [] [] ∷ [])
               ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 0 ∷ []
last-reference = refl

-- Nothing to give back: a side that isn't stored, an index that is empty, a session without
-- one. No new identity is used.
nothing-there : (left-with 1 9 (each (open-new six) ∷ each (lookup 0 5) ∷ together 0 [] (false ∷ []) ∷ []) ≡ (0 , 0 , just 0 , 3) ∷ [])
              × (left-with 1 9 (each (open-new six) ∷ each (lookup 0 5) ∷ together 0 [] [] ∷ together 0 [] [] ∷ []) ≡ (0 , 0 , just 1 , 0) ∷ [])
              × (left-with 1 9 (each (open-new six) ∷ together 0 [] [] ∷ []) ≡ (0 , 0 , nothing , 0) ∷ [])
nothing-there = refl , refl , refl

------------------------------------------------------------------------
-- 3. Conflicting versions. They arise only by CA31L's own clear. Then each index is given back
-- by its own sessions. That another one of the family is named too changes nothing for it.

versions : List (Act Nat)
versions = map each parts-ways

conflict : (charged 2 9 versions ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 6 ∷ [])
         × (left-with 2 9 (versions then together 1 [] [] ∷ []) ≡ (1 , 0 , just 3 , 0) ∷ (0 , 0 , just 0 , 3) ∷ [])
         × (left-with 2 9 (versions then together 1 (0 ∷ []) [] ∷ []) ≡ (1 , 0 , just 3 , 0) ∷ (0 , 0 , just 0 , 3) ∷ [])
         × (charged 2 9 (versions then together 1 [] [] ∷ together 0 [] [] ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 6 ∷ 3 ∷ 0 ∷ [])
conflict = refl , refl , refl , refl

-- The same history with thrifty clears has no conflict. The family's index grows for both.
no-conflict : (charged 2 9 (map thrifty parts-ways) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 5 ∷ []) × (left-with 2 9 (map thrifty parts-ways) ≡ (1 , 0 , just 1 , 5) ∷ (0 , 0 , just 1 , 5) ∷ [])
            × (said 2 9 (map thrifty parts-ways) ≡ words 2 9 parts-ways) × (said 2 3 (map thrifty parts-ways) ≡ words 2 9 parts-ways)
no-conflict = refl , refl , refl , refl

------------------------------------------------------------------------
-- 4. Where keeping the common index hurts. A member asks for a clear while a sibling is there,
-- and then the sibling goes. With CA31L's clear the places are free after that. Here the clear
-- did nothing and isn't remembered, so another request finds no room. A clear after the
-- release helps.

too-early : List (Command Nat)
too-early = open-new six ∷ lookup 0 5 ∷ fork 0 ∷ clear 1 [] ∷ release 0 ∷ open-new two ∷ lookup 2 1 ∷ []

in-time : List (Command Nat)
in-time = open-new six ∷ lookup 0 5 ∷ fork 0 ∷ release 0 ∷ clear 1 [] ∷ open-new two ∷ lookup 2 1 ∷ []

hurts : (charges 2 3 too-early ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 0 ∷ 0 ∷ 1 ∷ [])
      × (charged 2 3 (map thrifty too-early) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ [])
      × (left-with 2 3 (map thrifty too-early) ≡ (2 , 2 , nothing , 0) ∷ (1 , 0 , just 0 , 3) ∷ [])
      × (said 2 3 (map thrifty too-early) ≡ words 2 3 too-early)
      × (charged 2 3 (map thrifty in-time) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 0 ∷ 0 ∷ 1 ∷ [])
hurts = refl , refl , refl , refl , refl

-- Each one of a family asks alone, one after the other: nothing is ever given back.
one-by-one : charged 3 9 (three then together 0 [] [] ∷ together 1 [] [] ∷ together 2 [] [] ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ []
one-by-one = refl

-- Edges: names that nobody has, no budget
edges : (said 1 9 (together 0 [] [] ∷ each (open-new six) ∷ each (lookup 0 5) ∷ together 7 (0 ∷ []) [] ∷ together 0 (7 ∷ []) [] ∷ []) ≡ no no-session ∷ new 0 ∷ gave (just 7) ∷ no no-session ∷ done ∷ [])
      × (charged 1 9 (together 0 [] [] ∷ each (open-new six) ∷ each (lookup 0 5) ∷ together 7 (0 ∷ []) [] ∷ together 0 (7 ∷ []) [] ∷ []) ≡ 0 ∷ 0 ∷ 3 ∷ 3 ∷ 0 ∷ [])
      × (charged 2 0 (map thrifty parts-ways) ≡ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ [])
edges = refl , refl , refl

------------------------------------------------------------------------
-- 5. Wrong ways

-- Wrong: the clear is made though another session keeps the index. Session 0 wasn't named, and
-- it loses its three places.
keepers-ignored : Commons Nat → Commons Nat
keepers-ignored (commons s b x i (member (tagged (live n q S) (just j)) f ∷ Ms)) = snd (given-back s b x i (clearing 0 (Bounded.used S) (Bounded.used (evict [] S))) n q S (evict [] S) f j Ms)
keepers-ignored P                                                                = P

places-of-the-last : Commons Nat → Nat
places-of-the-last P = go (shown P)
  where
  go : List (Nat × (Nat × (Maybe Nat × Nat))) → Nat
  go []                                 = 0
  go ((_ , (_ , (_ , p))) ∷ [])         = p
  go (_ ∷ rest@(_ ∷ _))                 = go rest

two-share : List (Act Nat)
two-share = each (open-new six) ∷ each (lookup 0 5) ∷ each (fork 0) ∷ []

not-asked : (places-of-the-last (after (two-share then together 1 [] [] ∷ []) (none-yet 2 9)) ≡ 3) × (places-of-the-last (keepers-ignored (after two-share (none-yet 2 9))) ≡ 0)
not-asked = refl , refl

-- Wrong: a clear by one member gives places back also if another one keeps the index. CA31L's
-- clear makes a copy of what is left, so one place more is charged.
copy-costs : (charged 2 9 (two-share then each (clear 1 (true ∷ [])) ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 4 ∷ []) × (charged 2 9 (two-share then together 1 [] (true ∷ []) ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ [])
           × (charged 2 9 (two-share then together 1 (0 ∷ []) (true ∷ []) ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 1 ∷ [])
copy-costs = refl , refl , refl
