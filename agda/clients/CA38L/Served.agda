{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38L, whose turn it is. Looks and what they carry change no state, for any blocks and any ledger. So CA37S's fairness holds for this client, with the same premises:
--   * the regions take turns (CA37D's `in-rotation`);
--   * the region is there, isn't done and isn't asked for each of a further solves, with p paid for it (`Waits`);
--   * credit and budget pay for a probe with each of these a solves;
--   * a is more than r · (p + 1), for the r regions that there are in the end.
-- Then it doesn't wait all the time. The looks may lie anywhere and be of either kind. Without the rotation there is no such promise: CA37D's other order may
-- leave a large region for the end.
module CA38L.Served where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA15C.Finite using (size)
open import CA29D.Forest using (Family)
open import CA31E.Splits using (sum)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA33F.Tail using (Known ; Asked ; ledger ; worth ; in-round)
open import CA32R.Combined using (many-bounds)
open import CA35S.Spent using (parts-don't-matter′)
open import CA36D.Regions using (regions)
open import CA36H.Carried using (Carried ; How)
open import CA36H.FollowRight using (parts)
open import CA37D.Right using (any-parts)
open import CA37D.Turns using (Policy ; Region ; in-rotation ; ask-by-region)
open import CA37H.Paced using (Force ; Pace)
open import CA37H.Right using (Lawful)
open import CA37S.Right using (module Alike)
open import CA37S.Fair using (times-of ; Waits ; its-turn-comes)
open import CA38L.Client

private variable
  n : Nat

module Of (force : Force) (law : Lawful force) (which : {m : Nat} → Choice m) (policy : Policy) (last : Known n → List (Asked n)) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where
  open Carrying force which policy last meet number xs ns steps period
  open Alike force law which policy last meet number xs ns steps period using (run-after ; As-fresh ; as-fresh ; is-so ; more-is)

  -- CA37D's state after the same parts of the credit, whatever was carried and seen
  seen-run : (cut : _) (how : How) (c : Carried n) (r : Running) → its-run (without-it (seen cut how c r)) ≡ r
  seen-run cut how c (running _ (queued _ _) _) = refl

  grants-run : (gs : List (Nat × How)) (w : State × Nat) (x : Carrying) → As-fresh w (its-run (without-it x)) → As-fresh (spend-all (parts gs) w) (its-run (without-it (grants gs x)))
  grants-run []               w x e = e
  grants-run ((a , how) ∷ gs) w (carrying (publishing (running p q left) k) c) e =
    grants-run gs (spend-more a w) _ (subst (As-fresh (spend-more a w)) (sym (seen-run _ how c (run (left + a) p q))) (more-is a w p q left e))

  state-after : Carrying → State
  state-after x = its-state (fst (without-pace (its-run (without-it x))))

  left-after : Carrying → Nat
  left-after x = snd (without-pace (its-run (without-it x)))

  -- The state after all parts at once
  module _ (how : How) (pace : Pace) (zs : Hints n) (b : Nat) where
    its-run-is : (gs : List (Nat × How)) → As-fresh (spend (sum (parts gs)) (opening zs b)) (its-run (without-it (grants gs (begin-carrying how pace zs b))))
    its-run-is gs = subst (λ w → As-fresh w (its-run (without-it (grants gs (begin-carrying how pace zs b))))) (any-parts which policy last meet number xs ns steps period b zs (parts gs))
      (grants-run gs ((opening zs b) , 0) (begin-carrying how pace zs b) (as-fresh refl))

    state-is : (gs : List (Nat × How)) → state-after (grants gs (begin-carrying how pace zs b)) ≡ fst (spend (sum (parts gs)) (opening zs b))
    state-is gs = cong (λ w → its-state (fst w)) (is-so (its-run-is gs))

    left-is : (gs : List (Nat × How)) → left-after (grants gs (begin-carrying how pace zs b)) ≡ snd (spend (sum (parts gs)) (opening zs b))
    left-is gs = cong snd (is-so (its-run-is gs))

    -- And more looks after it, if no credit was left
    further : (gs hs : List (Nat × How)) → left-after (grants gs (begin-carrying how pace zs b)) ≡ 0 → state-after (grants hs (grants gs (begin-carrying how pace zs b))) ≡ fst (spend (sum (parts hs)) (fst (spend (sum (parts gs)) (opening zs b))))
    further gs hs all-used = trans (cong (λ w → its-state (fst w)) (is-so (grants-run hs (s , l) (grants gs (begin-carrying how pace zs b)) (its-run-is gs))))
      (trans (cong (λ l → fst (spend-all (parts hs) (s , l))) (trans (sym (left-is gs)) all-used)) (cong fst (parts-don't-matter′ (worth ns) (λ t → many-bounds which ns (ledger t)) (in-round which 0 ns) last period learn keep (ask-by-region which policy ns) (parts hs) s)))
      where
      s = fst (spend (sum (parts gs)) (opening zs b))
      l = snd (spend (sum (parts gs)) (opening zs b))

-- A region that waits, for this client: looks until now (`gs`), and then further ones (`hs`) that pay for a solves. Nothing that is carried is in the premises.
module _ (force : Force) (law : Lawful force) (which : {m : Nat} → Choice m) (last : Known n → List (Asked n)) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where
  open Carrying force which in-rotation last meet number xs ns steps period
  open Of force law which in-rotation last meet number xs ns steps period

  its-turn-comes-too : (how : How) (pace : Pace) (zs : Hints n) (b : Nat) (gs hs : List (Nat × How)) (h : Region n) (p : Nat) →
                       let x = grants gs (begin-carrying how pace zs b) ; y = grants hs x ; a = sum (parts hs) in
                       left-after x ≡ 0 → probed (state-after y) ≡ probed (state-after x) + a → suc (times-of (size (regions (its-ledger (state-after y)))) (suc p)) ≤ a →
                       Waits which last meet number xs ns steps period h p a (state-after x) → ⊥
  its-turn-comes-too how pace zs b gs hs h p all-used = by (state-is how pace zs b gs) (further how pace zs b gs hs all-used)
    where
    a = sum (parts hs)
    by : {s e : State} → s ≡ fst (spend (sum (parts gs)) (opening zs b)) → e ≡ fst (spend a (fst (spend (sum (parts gs)) (opening zs b)))) →
         probed e ≡ probed s + a → suc (times-of (size (regions (its-ledger e))) (suc p)) ≤ a → Waits which last meet number xs ns steps period h p a s → ⊥
    by refl refl = its-turn-comes which last meet number xs ns steps period zs b (sum (parts gs)) h p a
