{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20M, what runs, for any guard that is a sum over the two draws and the three given
-- numbers, as CA18B's reader returns it. The payments come from CA19G's indexed walk. If the
-- sum asks for both draws, the status is the rule's. If not, it is the walk's own, settled
-- status. The rule is given only the numbers, so it can't look at a tree.
module CA20M.Client where

open import Kics.Base
open import Kics.Runtime using (Status; ID)
open import Kics.Types using (pairᴸ; observePair)
open import CA18B.Syntax using (Guard; Sum)
open import CA18B.Hints using (items)
open import CA18B.Payment using (ones; twos; keys-of)
open import CA18B.Fee using (fee; numbers)
open import CA19G.Tools using (Result; result; Tools; tools; module Walk; module Hints)
open import CA19H.Rule using (rule)
open import CA20M.Asked

Pay : Set
Pay = Result (Nat × Nat)

-- The target, the two bounds, and the number of ones and of twos drawn, in this order
Scope = Guard.scope fee

roles : Roles Scope
roles = ((((tt , given) , given) , given) , first) , second

settled : (g : Sum Scope) (t b c k m : Nat) → Pay
settled g t b c k m = with-keys (keys-of b c)
  where
  with-keys : List ID → Pay
  with-keys ks = Walk.begun T k m (Hints.itemsᵀ T (numbers t b c) (observePair (pairᴸ (ones b) (twos c))) (just t) (items g))
    where
    T : Tools Scope ks
    T = tools true false (numbers t b c) ks

payments : {A : Set} → Result A → List A
payments (result xs _) = xs

ending : Bool → Status → Pay → Pay
ending true  s r = result (payments r) s
ending false _ r = r

paid : (g : Sum Scope) (t b c k m : Nat) → Pay
paid g t b c k m = ending (asks-both roles g) (rule b c m) (settled g t b c k m)

-- The query with the fee
with-fee : (t b c k m : Nat) → Pay
with-fee = paid (Guard.sum fee)
