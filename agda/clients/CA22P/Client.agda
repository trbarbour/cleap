{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22P, what runs: a page of the payments of CA18B's query with the fee, and a status.
-- It takes any guard that CA20M's client takes. If the sum asks for both draws, the payments
-- come one after the other from CA21M's lazy walk, and the status is the rule's. If not, both
-- are taken from CA20M's settled walk, which has to finish before it says anything.
module CA22P.Client where

open import Kics.Base
open import Kics.Runtime using (ID)
open import Kics.Types using (pairᴸ; observePair)
open import CA15E.Prune using (nothing-known)
open import CA18B.Syntax using (Guard; Sum)
open import CA18B.Hints using (size; items)
open import CA18B.Payment using (ones; twos; keys-of)
open import CA18B.Fee using (fee; numbers; tree-of)
open import CA19G.Tools using (result; Tools; tools; module Hints)
open import CA19H.Rule using (rule)
open import CA20M.Asked using (asks-both)
open import CA20M.Client using (Pay; Scope; roles; settled)
open import CA21M.Client using (module Lazily; page; Reply; reply; to-the-end; plain)

payments : (g : Sum Scope) (t b c k m : Nat) → List (Nat × Nat)
payments g t b c k m = with-keys (keys-of b c)
  where
  with-keys : List ID → List (Nat × Nat)
  with-keys ks = Lazily.list T k m [] (nothing-known (size ks)) (Hints.itemsᵀ T (numbers t b c) (observePair (pairᴸ (ones b) (twos c))) (just t) (items g))
    where
    T : Tools Scope ks
    T = tools true false (numbers t b c) ks

page-of : (i n : Nat) → Pay → Reply
page-of i n (result xs s) = reply (page i n xs) s

-- What is given for a guard that asks for both draws, and for any other
answered : Bool → (g : Sum Scope) (i n t b c k m : Nat) → Reply
answered true  g i n t b c k m = reply (page i n (payments g t b c k m)) (rule b c m)
answered false g i n t b c k m = page-of i n (settled g t b c k m)

some : (g : Sum Scope) (i n t b c k m : Nat) → Reply
some g = answered (asks-both roles g) g

with-fee : (i n t b c k m : Nat) → Reply
with-fee = some (Guard.sum fee)

-- A control: the same reply, but the payments are followed to the end first.
strictly : (i n t b c k m : Nat) → Reply
strictly i n t b c k m = whole (payments (Guard.sum fee) t b c k m)
  where
  whole : List (Nat × Nat) → Reply
  whole xs = reply (to-the-end xs (page i n xs)) (rule b c m)

-- The same page from the reference's search without any pruning, one payment after the other
-- as CA21M's `plain` gives them, and with the rule.
plainly : (i n t b c m : Nat) → Reply
plainly i n t b c m = reply (page i n (plain m [] (tree-of t b c))) (rule b c m)
