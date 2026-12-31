{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36S, the theorems about the client that carries both. For any parts of the credit, with any look of CA36H's after each part:
--
-- * its client and CA36H's test are exactly as in CA36H, and its parts are right (`follows`, `grants-well`);
-- * its limits are those that CA36D reads afresh from the whole ledger at CA35S's state (`joined-agrees`);
-- * for CA27F's blocks they are always around the number of the union (`joined-around`).

module CA36S.JoinedRight where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13H.Language using (Val)
open import CA15C.Finite using (size)
open import CA27F.Exact using (Lists)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each)
open import CA30R.Ledger using (lowest ; highest)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA32E.Apart using (Way)
open import CA32E.Ready using (module Zeros)
open import CA36D.Resumed using (Between-at ; between ; union-between)
open import CA36H.Carried using (Carried ; How)
open import CA36H.Follow using (module Following)
open import CA36H.FollowRight using (parts ; Limits-as-in ; Limits-stay ; as-in ; blocks-same-limits)
open import CA36S.Joined
open import CA36S.Client using (by-parts)
open import CA36S.Kept
open import CA36S.Right

private variable
  j n : Nat

module _ (which : {m : Nat} → Choice m) (group : Nat) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where
  open Joining which group meet number xs ns steps period
  private
    module H = Following which group meet number xs ns steps period
    well = Well which group meet number xs ns steps period

  its-watched : Joined → Watched
  its-watched (joined w _ _) = w

  private
    look-follows : (how : How) (c : Carried n) (r : Watched × Nat) {v : State × Nat} → (its-state (fst r) , snd r) ≡ v → as-followed (look-on how c r) ≡ H.seen how v c
    look-follows how c r refl = refl

    grant-follows : (p : Nat × How) (j : Joined) → as-followed (grant p j) ≡ H.onwards p (as-followed j)
    grant-follows (a , how) (joined w left c) = look-follows how c (watch (left + a) w) (watch-state which group meet number xs ns steps period (left + a) w)

  follows : (ps : List (Nat × How)) (j : Joined) → as-followed (grants ps j) ≡ H.after ps (as-followed j)
  follows []       j = refl
  follows (p ∷ ps) j = trans (follows ps (grant p j)) (cong (H.after ps) (grant-follows p j))

  grants-well : (ps : List (Nat × How)) (j : Joined) → well (its-watched j) → well (its-watched (grants ps j))
  grants-well []             j                 h = h
  grants-well ((a , how) ∷ ps) (joined w left c) h = grants-well ps (look-on how c (watch (left + a) w)) (watch-well which group meet number xs ns steps period (left + a) w h)

  -- These are the limits that CA36D reads at this state. A record, so that Agda compares states and not what the limits unfold to
  record Agrees-at (j : Joined) (w : State × Nat) : Set where
    constructor agrees-at
    field
      same : joined-limits j ≡ regional (fst w)

  Agrees-after : Hints n → (budget : Nat) → List (Nat × How) → Set
  Agrees-after zs b ps = Agrees-at (grants ps (begin-joined zs b)) (spend-all (parts ps) (opening zs b , 0))

  private
    reached-after : (ps : List (Nat × How)) (f : H.Followed) → H.reached (H.after ps f) ≡ H.spend-all (parts ps) (H.reached f)
    reached-after []       f = refl
    reached-after (p ∷ ps) f = reached-after ps (H.onwards p f)

    -- For any state, so that Agda needn't compare what the clients do
    at-state : (j : Joined) (f : H.Followed) (w : State × Nat) → as-followed j ≡ f → H.reached f ≡ w → Limits-as-in which group meet number xs ns steps period w f → well (its-watched j) →
               Agrees-at j w
    at-state (joined v@(watched s ps) left c) _ _ refl refl (as-in e) h = agrees-at (trans (cong (by-parts ps) e) (well-limits which group meet number xs ns steps period v h))

  -- `Limits-stay` is CA36H's theorem. It holds for sound ledgers, and so for all that a client can reach.
  joined-agrees : (zs : Hints n) (b : Nat) (ps : List (Nat × How)) → Limits-stay which group meet number xs ns steps period zs b ps → Agrees-after zs b ps
  joined-agrees zs b ps e = at-state (grants ps (begin-joined zs b)) (H.after ps (H.opened-with zs b)) (spend-all (parts ps) (opening zs b , 0))
    (follows ps (begin-joined zs b)) (reached-after ps (H.opened-with zs b)) e (grants-well ps (begin-joined zs b) (begin-well which group meet number xs ns steps period zs b))

-- This number is between the limits.
module _ (which : {m : Nat} → Choice m) (group : Nat) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (steps : List Step) (period : Maybe Nat) where
  private
    module J = Joining which group meet number xs (each number xs) steps period

  record Around-at (j : J.Joined) (u : Nat) : Set where
    constructor around
    field
      at-least : lowest (J.joined-limits j) ≤ u
      at-most  : u ≤ highest (J.joined-limits j)

  Around-after : Hints n → (budget : Nat) → List (Nat × How) → Nat → Set
  Around-after zs b ps = Around-at (J.grants ps (J.begin-joined zs b))

  around-from : (j : J.Joined) (w : J.State × Nat) (u : Nat) → Agrees-at which group meet number xs (each number xs) steps period j w → Between-at which group meet number xs steps period w u → Around-at j u
  around-from j w u (agrees-at e) (between l h) = around (subst (λ k → lowest k ≤ u) (sym e) l) (subst (λ k → u ≤ highest k) (sym e) h)

------------------------------------------------------------------------
-- CA27F's blocks

module _ (which : {m : Nat} → Choice m) (group : Nat) (way : Way j) (as : Family (Block j) n) (tried : Hints n) (steps : List Step) (period : Maybe Nat) (b : Nat)
         (us : List (Val j)) (U : Lists (D.Some as) us) (p : Nat × How) (ps : List (Nat × How)) where
  private
    module J = Joining which group joint tuples as (each tuples as) steps period
    zs = Zeros.proved way as tried

  blocks-agree : Agrees-after which group joint tuples as (each tuples as) steps period zs b (p ∷ ps)
  blocks-agree = joined-agrees which group joint tuples as (each tuples as) steps period zs b (p ∷ ps) (blocks-same-limits which group way as tried steps period b us U p ps)

  -- The number of the union is always between them.
  joined-around : Around-after which group joint tuples as steps period zs b (p ∷ ps) (size us)
  joined-around = around-from which group joint tuples as steps period (J.grants (p ∷ ps) (J.begin-joined zs b)) (J.spend-all (parts (p ∷ ps)) (J.opening zs b , 0)) (size us)
    blocks-agree (union-between which group way as tried steps period b us U (parts (p ∷ ps)))
