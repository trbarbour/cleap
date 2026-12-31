{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37H, the theorems. For any `force` with `force x f ≡ f x`, any pace, either amount, any parts of the credit and any looks:
--
-- * the client, its parts and what it carries are those of CA36S after each part of the credit (`same-client`). So it pays the same questions
--   and has the same credit left;
-- * the caller sees the same at each look, whatever is looked at (`same-views`);
-- * for CA27F's blocks the limits are those of a fresh reading by regions, and around the number of the union (`paced-agrees`, `paced-around`);
-- * with an interval of i the parts are never more than i solves behind (`never-behind`).
module CA37H.Right where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl ; ≤-suc)
open import CA10E.Budgets using (≤-trans)
open import CA13H.Language using (Val)
open import CA15C.Finite using (size)
open import CA27F.Exact using (Lists)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA32E.Apart using (Way)
open import CA32E.Ready using (module Zeros)
open import CA36H.Carried using (Carried ; How)
open import CA36H.FollowRight using (parts)
open import CA36S.Joined using (module Joining)
open import CA36S.JoinedRight using (Agrees-at ; Around-at ; blocks-agree ; joined-around)
open import CA36S.Kept using (Part)
open import CA37H.Paced

private variable
  j n : Nat

Lawful : Force → Set₁
Lawful force = {A B : Set} (x : A) (f : A → B) → force x f ≡ f x

------------------------------------------------------------------------
-- 1. The client

module Same (force : Force) (law : Lawful force) (which : {m : Nat} → Choice m) (group : Nat) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) (amount : Amount) where
  open Pacing force which group meet number xs ns steps period amount

  private
    turn-is : {B : Set} (see : Paced → B) (p : Pace) (w : Watched) (k : Pace → Watched → Paced) (z : B) → ((p : Pace) → see (k p w) ≡ z) → see (turn p w k) ≡ z
    turn-is see waiting             w k z e = e waiting
    turn-is see (passing (suc m) i d) w k z e = e (passing m i d)
    turn-is see (passing zero    i d) w k z e = trans (cong see (law _ _)) (e _)

  -- CA36S's `watch`
  run-is : (a : Nat) (p : Pace) (w : Watched) → without-pace (run a p w) ≡ watch a w
  run-is zero    p w              = refl
  run-is (suc a) p (watched s ps) = by (spend 1 s)
    where
    by : (r : State × Nat) → without-pace (behind a p s ps r) ≡ after a s ps r
    by (new , zero)  = turn-is without-pace p _ (run a) _ (λ q → run-is a q (watched new (newest s new (paid new) ps)))
    by (new , suc _) = refl

  private
    kept-is : (p : Pace) (j : Joined) → its-joined (kept p j) ≡ j
    kept-is waiting       j              = refl
    kept-is (passing _ _ _) (joined w l c) = cong its-joined (law _ _)

    looking-is : (how : How) (c : Carried n) (r : Paced) {v : Watched × Nat} → without-pace r ≡ v → its-joined (looking how c r) ≡ look-on how c v
    looking-is how c (paced p w left) refl = kept-is p (look-on how c (w , left))

  one-part : (q : Nat × How) (g : Going) → its-joined (proceed q g) ≡ grant q (its-joined g)
  one-part (a , how) (going p (joined w left c)) = looking-is how c (run (left + a) p w) (run-is (left + a) p w)

  same-client : (qs : List (Nat × How)) (g : Going) → its-joined (proceeds qs g) ≡ grants qs (its-joined g)
  same-client []       g = refl
  same-client (q ∷ qs) g = trans (same-client qs (proceed q g)) (cong (grants qs) (one-part q g))

  same-views : {V : Set} (see : Joined → V) (qs : List (Nat × How)) (g : Going) → views see qs g ≡ lazy-views which group meet number xs ns steps period see qs (its-joined g)
  same-views see []       g = refl
  same-views see (q ∷ qs) g = trans (cong (see (its-joined (proceed q g)) ∷_) (same-views see qs (proceed q g)))
    (cong (λ j → see j ∷ lazy-views which group meet number xs ns steps period see qs j) (one-part q g))

  ----------------------------------------------------------------------
  -- 2. How far the parts can be behind. `left` more solves are passed over before they are brought up to date, of `interval`. So
  -- `interval - left` solves have passed since the last time.

  Within : Nat → Pace → Set
  Within i (passing left k false) = (left ≤ i) × (k ≡ i)
  Within i _                      = ⊥

  starts-within : (i : Nat) → Within i (each-of (suc i))
  starts-within i = ≤-refl i , refl

  private
    turn-within : (i : Nat) (p : Pace) (w : Watched) (k : Pace → Watched → Paced) → Within i p → ((p : Pace) → Within i p → Within i (its-pace (k p w))) → Within i (its-pace (turn p w k))
    turn-within i (passing (suc m) k′ false) w k (h , r) e = e (passing m k′ false) (≤-trans m (suc m) i (≤-suc m m (≤-refl m)) h , r)
    turn-within i (passing zero    .i false) w k (_ , refl) e = subst (λ r → Within i (its-pace r)) (sym (law _ _)) (e (passing i i false) (≤-refl i , refl))

  never-behind : (i a : Nat) (p : Pace) (w : Watched) → Within i p → Within i (its-pace (run a p w))
  never-behind i zero    p w              h = h
  never-behind i (suc a) p (watched s ps) h = by (spend 1 s)
    where
    by : (r : State × Nat) → Within i (its-pace (behind a p s ps r))
    by (new , zero)  = turn-within i p _ (run a) h (λ q → never-behind i a q (watched new (newest s new (paid new) ps)))
    by (new , suc _) = h

------------------------------------------------------------------------
-- 3. CA27F's blocks

module _ (force : Force) (law : Lawful force) (which : {m : Nat} → Choice m) (group : Nat) (way : Way j) (as : Family (Block j) n) (tried : Hints n) (steps : List Step) (period : Maybe Nat) (amount : Amount) (b : Nat)
         (us : List (Val j)) (U : Lists (D.Some as) us) (pace : Pace) (q : Nat × How) (qs : List (Nat × How)) where
  private
    module P = Pacing force which group joint tuples as (each tuples as) steps period amount
    module S = Same force law which group joint tuples as (each tuples as) steps period amount
    zs = Zeros.proved way as tried
    start = P.begin-going pace zs b

  -- The limits are those that CA36D reads afresh from the whole ledger of CA35S's client after the same credit.
  paced-agrees : Agrees-at which group joint tuples as (each tuples as) steps period (P.its-joined (P.proceeds (q ∷ qs) start)) (P.spend-all (parts (q ∷ qs)) (P.opening zs b , 0))
  paced-agrees = subst (λ g → Agrees-at which group joint tuples as (each tuples as) steps period g (P.spend-all (parts (q ∷ qs)) (P.opening zs b , 0)))
    (sym (S.same-client (q ∷ qs) start)) (blocks-agree which group way as tried steps period b us U q qs)

  paced-around : Around-at which group joint tuples as steps period (P.its-joined (P.proceeds (q ∷ qs) start)) (size us)
  paced-around = subst (λ g → Around-at which group joint tuples as steps period g (size us)) (sym (S.same-client (q ∷ qs) start)) (joined-around which group way as tried steps period b us U q qs)
