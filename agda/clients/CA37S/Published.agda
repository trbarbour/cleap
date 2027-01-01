{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37S, the theorems about what is published, for any `force` with the law, any pace, policy, budget, parts of the credit and looks:
--
-- * the limits that the queues give are CA36D's limits by region at the same state (`well-limits`);
-- * what is published is the cut of all these readings until then (`same-published`);
-- * it never gets wider, and isn't wider than the newest reading (`never-wider`, `within-now`);
-- * for CA27F's blocks it holds the number of the union (`published-around`).
module CA37S.Published where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; smaller ; smaller-greatest)
open import CA13H.Language using (Val)
open import CA15C.Finite using (size)
open import CA27F.Exact using (Lists)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family ; at)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each ; same)
open import CA30R.Ledger using (Ledger ; Limits ; larger ; lowest ; highest)
open import CA31E.Resume using (meets)
open import CA31E.Splits using (_⊒_)
open import CA31P.Hints using (Hints)
open import CA31R.Client using (narrower)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA32E.Apart using (Way)
open import CA32E.Ready using (module Zeros)
open import CA33F.Tail using (Known ; ledger ; Asked)
open import CA36D.Client using (narrowed-by)
open import CA36D.Regions using (regions ; all-in ; plus)
open import CA37D.Client using (module Regional)
open import CA37D.Right using (Between-at ; between ; union-between)
open import CA37D.Turns hiding (turn)
open import CA37H.Paced using (Pace ; Force)
open import CA37H.Right using (Lawful)
open import CA37S.Client
open import CA37S.Queues
open import CA37S.Stay

open import CA37S.Right

private variable
  j n : Nat

------------------------------------------------------------------------
-- 1. Numbers

private
  below : (a b : Nat) → (a ≤ᵇ b) ≡ true → a ≤ b
  below zero    b       _ = tt
  below (suc a) (suc b) e = below a b e
  below (suc a) zero    ()

  beyond-it : (a b : Nat) → (a ≤ᵇ b) ≡ false → b ≤ a
  beyond-it zero    b       ()
  beyond-it (suc a) zero    _ = tt
  beyond-it (suc a) (suc b) e = beyond-it a b e

  larger-least : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
  larger-least a b z p q = by (a ≤ᵇ b)
    where
    by : (d : Bool) → choose d b a ≤ z
    by true  = q
    by false = p

  larger-first : (a b : Nat) → a ≤ larger a b
  larger-first a b = by (a ≤ᵇ b) refl
    where
    by : (d : Bool) → (a ≤ᵇ b) ≡ d → a ≤ choose d b a
    by true  e = below a b e
    by false _ = ≤-refl a

  larger-second : (a b : Nat) → b ≤ larger a b
  larger-second a b = by (a ≤ᵇ b) refl
    where
    by : (d : Bool) → (a ≤ᵇ b) ≡ d → b ≤ choose d b a
    by true  _ = ≤-refl b
    by false e = beyond-it a b e

  smaller-first : (a b : Nat) → smaller a b ≤ a
  smaller-first a b = by (a ≤ᵇ b) refl
    where
    by : (d : Bool) → (a ≤ᵇ b) ≡ d → choose d a b ≤ a
    by true  _ = ≤-refl a
    by false e = beyond-it a b e

  smaller-second : (a b : Nat) → smaller a b ≤ b
  smaller-second a b = by (a ≤ᵇ b) refl
    where
    by : (d : Bool) → (a ≤ᵇ b) ≡ d → choose d a b ≤ b
    by true  e = below a b e
    by false _ = ≤-refl b

Inside : Limits → Nat → Set
Inside k u = (lowest k ≤ u) × (u ≤ highest k)

cut-inside : (k l : Limits) (u : Nat) → Inside k u → Inside l u → Inside (narrower k l) u
cut-inside k l u (a , b) (c , d) = larger-least (lowest k) (lowest l) u a c , smaller-greatest (highest k) (highest l) u b d

cut-first : (k l : Limits) → k ⊒ narrower k l
cut-first k l = larger-first (lowest k) (lowest l) , smaller-first (highest k) (highest l)

cut-second : (k l : Limits) → l ⊒ narrower k l
cut-second k l = larger-second (lowest k) (lowest l) , smaller-second (highest k) (highest l)

------------------------------------------------------------------------
-- 2. Fresh readings, cut with all earlier ones. Only CA37D's client is named here.

module Cuts (which : {m : Nat} → Choice m) (policy : Policy) (last : Known n → List (Asked n)) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where
  open Regional which policy last meet number xs ns steps period

  cuts : List Nat → State × Nat → Limits → Limits
  cuts []       w k = k
  cuts (a ∷ as) w k = cuts as (spend-more a w) (narrower k (regional (fst (spend-more a w))))

  cuts-inside : (u : Nat) (as : List Nat) (w : State × Nat) (k : Limits) → ((cs : List Nat) → Inside (regional (fst (spend-all cs w))) u) → Inside k u → Inside (cuts as w k) u
  cuts-inside u []       w k h i = i
  cuts-inside u (a ∷ as) w k h i = cuts-inside u as (spend-more a w) _ (λ cs → h (a ∷ cs)) (cut-inside k (regional (fst (spend-more a w))) u i (h (a ∷ [])))

------------------------------------------------------------------------
-- 3. What is published

module Publishes (force : Force) (law : Lawful force) (which : {m : Nat} → Choice m) (policy : Policy) (last : Known n → List (Asked n)) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where
  open Queueing force which policy last meet number xs ns steps period
  open Alike force law which policy last meet number xs ns steps period
  open Cuts which policy last meet number xs ns steps period using (cuts)

  well-limits : (s : State) → queue-limits (queued s (fresh-queues s)) ≡ regional s
  well-limits s = cong (choose (meets (limits s)) (limits s)) (by (regions t))
    where
    t = ledger (its-known s)
    new = new-queue which ns (its-known s) (places (place s))
    sums : (gs : List (Region n)) → sum-of (map-list new gs) ≡ all-in which ns t gs
    sums []       = refl
    sums (g ∷ gs) = cong (plus (its-limits (new g))) (sums gs)
    by : (gs : List (Region n)) → cut-with (map-list new gs) (limits s) ≡ narrowed-by which ns t gs (limits s)
    by []               = refl
    by (_ ∷ [])         = refl
    by gs@(_ ∷ _ ∷ _) = cong (narrower (limits s)) (sums gs)

  private
    limits-are : (w : State × Nat) (r : Running) → As-fresh w r → queue-limits (fst (without-pace r)) ≡ regional (fst w)
    limits-are w r e = trans (cong (λ v → queue-limits (fst v)) (is-so e)) (well-limits (fst w))

    published-is : (as : List Nat) (w : State × Nat) (r : Running) (k : Limits) → As-fresh w r → published (publish-all as (publishing r k)) ≡ cuts as w k
    published-is []       w r                  k e = refl
    published-is (a ∷ as) w (running p q left) k e = by (run (left + a) p q) (more-is a w p q left e)
      where
      by : (r : Running) → As-fresh (spend-more a w) r → published (publish-all as (look k r)) ≡ cuts as (spend-more a w) (narrower k (regional (fst (spend-more a w))))
      by r@(running _ _ _) f = trans (published-is as (spend-more a w) r _ f) (cong (λ l → cuts as (spend-more a w) (narrower k l)) (limits-are (spend-more a w) r f))

  same-published : (pace : Pace) (zs : Hints n) (b : Nat) (as : List Nat) → published (publish-all as (begin-publishing pace zs b)) ≡ cuts as (opening zs b , 0) (regional (opening zs b))
  same-published pace zs b as = trans (published-is as (opening zs b , 0) (running pace (begin-queued zs b) 0) _ (as-fresh refl)) (cong (cuts as (opening zs b , 0)) (well-limits (opening zs b)))

  -- One look more never makes it wider, and it isn't wider than the fresh reading at this look.
  never-wider : (a : Nat) (x : Publishing) → published x ⊒ published (publish a x)
  never-wider a (publishing (running p w left) k) = by (run (left + a) p w)
    where
    by : (r : Running) → k ⊒ published (look k r)
    by (running _ w _) = cut-first k (queue-limits w)

  within-now : (a : Nat) (x : Publishing) → queue-limits (fst (without-pace (its-run (publish a x)))) ⊒ published (publish a x)
  within-now a (publishing (running p w left) k) = by (run (left + a) p w)
    where
    by : (r : Running) → queue-limits (fst (without-pace (its-run (look k r)))) ⊒ published (look k r)
    by (running _ w _) = cut-second k (queue-limits w)

------------------------------------------------------------------------
-- 4. CA27F's blocks

module _ (force : Force) (law : Lawful force) (which : {m : Nat} → Choice m) (policy : Policy) (last : Known n → List (Asked n)) (way : Way j) (as : Family (Block j) n) (tried : Hints n) (steps : List Step) (period : Maybe Nat) (b : Nat) where
  private
    module C = Regional which policy last joint tuples as (each tuples as) steps period
    module Q = Queueing force which policy last joint tuples as (each tuples as) steps period
    module S = Publishes force law which policy last joint tuples as (each tuples as) steps period
    module K = Cuts which policy last joint tuples as (each tuples as) steps period
    zs = Zeros.proved way as tried

    from : {w : C.State × Nat} {u : Nat} → Between-at which policy last joint tuples as steps period w u → Inside (C.regional (fst w)) u
    from (between h i) = h , i

  record Holds (x : Q.Publishing) (u : Nat) : Set where
    constructor holds
    field
      it-is : Inside (Q.published x) u

  published-around : (us : List (Val j)) → Lists (D.Some as) us → (pace : Pace) (parts : List Nat) → Holds (Q.publish-all parts (Q.begin-publishing pace zs b)) (size us)
  published-around us U pace parts = holds (subst (λ k → Inside k (size us)) (sym (S.same-published pace zs b parts)) (K.cuts-inside (size us) parts (C.opening zs b , 0) _ each-time (each-time [])))
    where
    each-time : (cs : List Nat) → Inside (C.regional (fst (C.spend-all cs (C.opening zs b , 0)))) (size us)
    each-time cs = from {w = C.spend-all cs (C.opening zs b , 0)} (union-between which policy last way as tried steps period b us U cs)
