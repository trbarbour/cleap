{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19K, closed runs with results written by hand: where spending the bound changes
-- a reply, and where it doesn't.
module CA19K.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA11C.Compressed using (leaf)
open import CA11E.Controls using (a; b)
open import CA17A.Sorting using (map)
open import CA17B.Controls using (constant; leaves)
import CA17D.Machine as C
open import CA17D.Workloads using (broom; close)
open import CA18F.Machine
open import CA18F.Replies
open import CA18F.Same using (replies; tries; lists)
import CA17B.Asked as BA
open import CA18F.Atomic using (stretched; liftˢ; ask-stretched)
open import CA19K.Client
open import CA19K.More

one-reply : (k q : Nat) → C.Search Nat → List (Reply Nat)
one-reply k q s = fst (replies constant ((k , q) ∷ []) (liftˢ s))

------------------------------------------------------------------------
-- 1. The smallest case. One choice, two answers, all of them wanted, and 3 transitions of
-- the older search: it puts the choice off, reopens it and has the first answer. That is 4
-- microsteps. The bound is 6, and it finds both answers and the end.

pair : C.Search Nat
pair = C.opening 0 0 (choice a (ret 1) (ret 2))

smallest : (C.latest (C.now′ (C.ask constant 2 3 pair)) ≡ 1 ∷ []) × ((stretched constant 3 pair ≡ 4) × (bound 3 pair ≡ 6))
smallest = refl , refl , refl

bound-changes : (one-reply 2 4 pair ≡ reply (1 ∷ []) running ∷ []) × (one-reply 2 6 pair ≡ reply (1 ∷ 2 ∷ []) (over exhausted) ∷ [])
bound-changes = refl , refl

-- With one answer wanted the same excess is harmless, since the request stops there.
one-wanted : (wanted constant 1 4 (liftˢ pair) ≡ 0) × ((wanted constant 2 4 (liftˢ pair) ≡ 1) × (one-reply 1 6 pair ≡ one-reply 1 4 pair))
one-wanted = refl , refl , refl

-- And with 4 transitions the search is at its end, although more is wanted.
at-the-end : (stretched constant 4 pair ≡ 5) × (Ended (ask constant 9 5 (liftˢ pair)) × (one-reply 9 8 pair ≡ one-reply 9 5 pair))
at-the-end = refl , tt , refl

-- The condition is enough and not necessary. Here an answer is still wanted, and the
-- excess is spent on failures without a change of the reply.
failing : C.Search Nat
failing = C.opening 2 0 (choice a fail (choice b fail (ret 1)))

unseen : (stretched constant 1 failing ≡ 1) × ((wanted constant 1 1 (liftˢ failing) ≡ 1) × (one-reply 1 (bound 1 failing) failing ≡ one-reply 1 1 failing))
unseen = refl , refl , refl

------------------------------------------------------------------------
-- 2. The initial length. Four choices wait. One older transition reopens them all, and is
-- five microsteps. The bound is six, and the sixth begins the round without an answer.

four-wait : C.Search Nat
four-wait = C.ask constant 9 7 (C.opening 2 0 leaves)

from-four : (stretched constant 1 four-wait ≡ 5) × ((bound 1 four-wait ≡ 6) × (one-reply 1 5 four-wait ≡ reply [] running ∷ []))
from-four = refl , refl , refl

-- With 2 transitions there is still no answer, and the bound of 8 finds one.
wide-bound : (stretched constant 2 four-wait ≡ 6) × ((one-reply 1 6 four-wait ≡ reply (1 ∷ []) running ∷ []) × (bound 2 four-wait ≡ 8))
wide-bound = refl , refl , refl

------------------------------------------------------------------------
-- 3. The client's reports, over the tree that is measured, small: three choices whose keys
-- begin one another, the last of them waiting on four paths. Pauses before, within, just
-- after the transfer, and then the rest.

plan : List (Nat × Nat)
plan = (9 , 7) ∷ (9 , 2) ∷ (9 , 3) ∷ (9 , 4) ∷ (9 , 99) ∷ []

reports : List Summary
reports = Summed.once summarise (tries constant Nat) plan (opening-search 2 0 (broom 0 (close 3)))

pauses : reports ≡ summary 0 0 (over cut) ∷ summary 0 0 preparing ∷ summary 0 0 running ∷ summary 2 2 running ∷ summary 6 58 (over exhausted) ∷ []
pauses = refl

with-lists : Summed.once summarise (lists constant Nat) plan (BA.opening-search 2 0 [] (broom 0 (close 3))) ≡ reports
with-lists = refl

asking-twice : Summed.twice summarise (tries constant Nat) plan (opening-search 2 0 (broom 0 (close 3))) ≡ reports
asking-twice = refl
