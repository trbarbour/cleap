{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31N, the theorems, none of them with a premise about the shelf. Every call gives the
-- ordinary results, whatever was kept, used or thrown out before it. Every call keeps its own
-- places and work. The shelf is within its two limits after every call. And what a look finds
-- is what finding the keys again would give, for the same name, fuel and decisions.
module CA31N.ShelfRight where

open import Agda.Builtin.Nat using (_-_)
open import Kics.Base
open import Kics.Bag using (Dec ; yes ; no ; Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime
open import CA20L.Product using (pair)
open import CA22J.Continue using (Client)
open import CA22K.Condition using (trimmed)
open import CA23R.Routes using (over ; flat)
open import CA13A.Stream using (Stream)
open import CA23R.Serve using (Going ; Gives)
open import CA28M.Work using (Paid ; collected ; visits)
open import CA29M.Scoped using (Event ; only)
open import CA29M.Tally using (Kept ; highest ; spent)
open import CA30N.Session using (Known-keys ; find-keys)
open import CA30N.SessionRight using (carried-right ; carried-kept ; carried-entries ; carried-work)
open import CA31N.Shelf

------------------------------------------------------------------------
-- 1. Two summaries for one label are the same, up to their proofs. So what `look` finds for
-- it is what `find-keys` gives, with any work that is enough: both have this type.

module _ {B : Set} {n : Nat} {δ : Decisions} {u : Tree B} where

  kept-or-found : (k k′ : Known-keys n δ u) → (Known-keys.part k ≡ Known-keys.part k′) × (Known-keys.its-keys k ≡ Known-keys.its-keys k′)
  kept-or-found k k′ = trans (Known-keys.same-part k) (sym (Known-keys.same-part k′)) , trans (Known-keys.all-keys k) (sym (Known-keys.all-keys k′))

------------------------------------------------------------------------
-- 2. The two limits

private
  -- What `less-or-not` leaves
  left-over : (x y : Nat) {z : Nat} → less-or-not x y ≡ just z → x + z ≡ y
  left-over zero    y e = its-value e
    where
    its-value : {a b : Nat} → just a ≡ just b → b ≡ a
    its-value {a} e = sym (cong (from a) e)
      where
      from : Nat → Maybe Nat → Nat
      from d (just x) = x
      from d nothing  = d
  left-over (suc x) (suc y) e = cong suc (left-over x y e)

  beyond : (x a b : Nat) → a ≤ b → x + a ≤ x + b
  beyond zero    a b p = p
  beyond (suc x) a b p = beyond x a b p

  +-0 : (a : Nat) → a + 0 ≡ a
  +-0 zero    = refl
  +-0 (suc a) = cong suc (+-0 a)

  +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

  -- Two terms change places.
  exchange : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
  exchange zero    b c = refl
  exchange (suc a) b c = trans (cong suc (exchange a b c)) (sym (+-suc b (a + c)))

  minus-≤ : (a b : Nat) → a - b ≤ a
  minus-≤ a       zero    = ≤-refl a
  minus-≤ zero    (suc b) = tt
  minus-≤ (suc a) (suc b) = ≤-suc (a - b) a (minus-≤ a b)

  fitting : (a b : Nat) → a ≤ b → Σ Nat λ z → less-or-not a b ≡ just z
  fitting zero    b       p  = b , refl
  fitting (suc a) zero    ()
  fitting (suc a) (suc b) p  = fitting a b p

  isn't-there : {A : Set} {x : A} → nothing ≡ just x → ⊥
  isn't-there ()

module _ {L B : Set} (same? : Discrete L) (tree-of : L → Tree B) where
  open Shelves same? tree-of

  Within : Limits → Shelf → Set
  Within m S = (count S ≤ Limits.most m) × (all-keys-on S ≤ Limits.room m)

  -- Whatever was on the shelf, trimming brings it within.
  trim-within : (most room : Nat) (S : Shelf) → Within (limits most room) (trim most room S)
  trim-within zero       room S       = tt , tt
  trim-within (suc most) room []      = tt , tt
  trim-within (suc most) room (s ∷ S) = by (less-or-not (its-size s) room) refl
    where
    by : (r : Maybe Nat) → less-or-not (its-size s) room ≡ r → Within (limits (suc most) room) (keeping r most room s S)
    by (just left) e = fst (trim-within most left S) ,
      subst (its-size s + all-keys-on (trim most left S) ≤_) (left-over (its-size s) room e) (beyond (its-size s) _ _ (snd (trim-within most left S)))
    by nothing     e = trim-within (suc most) room S

  put-within : (m : Limits) (x : Label) (k : Keys-for x) (S : Shelf) → Within m (put m x k S)
  put-within (limits most room) x k S = trim-within most room (summary x k ∷ S)

  -- Taking one out and putting it in front changes neither number.
  Moved : (x : Label) → Shelf → Maybe (Keys-for x) × Shelf → Set
  Moved x S (just k  , S′) = (count S ≡ suc (count S′)) × (all-keys-on S ≡ its-size (summary x k) + all-keys-on S′)
  Moved x S (nothing , S′) = ⊤

  moved : (x : Label) (S : Shelf) → Moved x S (take-out x S)
  moved x []                = tt
  moved x (summary y k ∷ S) = by (same-label y x)
    where
    further : (r : Maybe (Keys-for x) × Shelf) → Moved x S r → Moved x (summary y k ∷ S) (fst r , summary y k ∷ snd r)
    further (just l  , S′) (e , e′) = cong suc e , trans (cong (its-size (summary y k) +_) e′) (exchange (its-size (summary y k)) (its-size (summary x l)) (all-keys-on S′))
    further (nothing , S′) _        = tt
    by : (d : Dec (y ≡ x)) → Moved x (summary y k ∷ S) (is-it d k S)
    by (yes refl) = refl , refl
    by (no _)     = further (take-out x S) (moved x S)

  in-front : (m : Limits) (x : Label) (S : Shelf) (r : Maybe (Keys-for x) × Shelf) (k : Keys-for x) → Within m S → Moved x S r → fst r ≡ just k → Within m (summary x k ∷ snd r)
  in-front m x S (just l , S′) k (p , q) (e , e′) f = subst (_≤ Limits.most m) e p , subst (_≤ Limits.room m) (trans e′ (cong (_+ all-keys-on S′) (size-of f))) q
    where
    size-of : just l ≡ just k → its-size (summary x l) ≡ its-size (summary x k)
    size-of = cong λ { (just k) → its-size (summary x k) ; nothing → 0 }
  in-front m x S (nothing , S′) k w e f = ⊥-elim (isn't-there f)

  -- What was put there and fits is found by the next look.
  put-found : (most room : Nat) (x : Label) (k : Keys-for x) (S : Shelf) → its-size (summary x k) ≤ room → Σ (Keys-for x) λ k′ → look x (put (limits (suc most) room) x k S) ≡ just k′
  put-found most room x k S p = by (less-or-not (its-size (summary x k)) room) (fitting (its-size (summary x k)) room p)
    where
    found-first : {y : Label} (d : Dec (y ≡ x)) → y ≡ x → (l : Keys-for y) (S : Shelf) → Σ (Keys-for x) λ k′ → fst (is-it d l S) ≡ just k′
    found-first (yes refl) _ l S = l , refl
    found-first (no f)     e l S = ⊥-elim (f e)
    by : (r : Maybe Nat) → (Σ Nat λ z → r ≡ just z) → Σ (Keys-for x) λ k′ → look x (keeping r most room (summary x k) S) ≡ just k′
    by (just left) _       = found-first (same-label x x) refl k (trim most left S)
    by nothing     (_ , e) = ⊥-elim (isn't-there e)

------------------------------------------------------------------------
-- 3. The calls

module _ {L A B C : Set} (same? : Discrete L) (tree-of : L → Tree B) (go : Going A B C) (m : Limits) where
  open Calls same? tree-of go m

  -- What the product gives without any client
  ordinary : Client A B C → Call → Stream C
  ordinary W (call (label l n δ) _ _ _ t) = flat (over W n δ (pair t (tree-of l)))

  Keeps-its-limits : Call → Stream (Event C) → Set
  Keeps-its-limits c s = Kept 0 (Call.places c) (Call.work c) s

  -- The visits that a call may spend on keys for the shelf
  for-keys : Prepare → Nat
  for-keys nothing-kept  = 0
  for-keys (at-once w)   = w
  for-keys (for-later w) = w

  record Fine (W : Client A B C) (c : Call) (r : Reply) : Set where
    constructor fine
    field
      same-results : only (Reply.stream r) ≡ ordinary W c
      own-limits   : Keeps-its-limits c (Reply.stream r)
      key-work     : Reply.prepared r ≤ for-keys (Call.prepare c)

  module _ (W : Client A B C) (g : Gives go W) where

    with-any : (c : Call) (k : Maybe (Keys-for (Call.about c))) → (only (serve-with c k) ≡ ordinary W c) × Keeps-its-limits c (serve-with c k)
    with-any (call (label l n δ) places work _ t) k = carried-right go places work n δ (tree-of l) k t W g , carried-kept go places work n δ (tree-of l) k t

    bought-within : (x : Label) (w : Nat) → snd (bought x w) ≤ w
    bought-within (label l n δ) w = by (find-keys w n δ (tree-of l))
      where
      by : {X : Set} (r : Paid X) → snd (paid-for w r) ≤ w
      by (just (_ , left)) = minus-≤ w left
      by nothing           = ≤-refl w

    add-within : (x : Label) (k : Maybe (Keys-for x)) (S : Shelf) → Within same? tree-of m S → Within same? tree-of m (add x k S)
    add-within x (just k) S w = put-within same? tree-of m x k S
    add-within x nothing  S w = w

    missed-fine : (c : Call) (p : Prepare) → Call.prepare c ≡ p → (S : Shelf) → Within same? tree-of m S → Fine W c (fst (missed c p S)) × Within same? tree-of m (snd (missed c p S))
    missed-fine c nothing-kept  e S w = fine (fst (with-any c nothing)) (snd (with-any c nothing)) tt , w
    missed-fine c (at-once v)   e S w = fine (fst (with-any c (fst b))) (snd (with-any c (fst b))) (subst (λ p → snd b ≤ for-keys p) (sym e) (bought-within (Call.about c) v)) , add-within (Call.about c) (fst b) S w
      where b = bought (Call.about c) v
    missed-fine c (for-later v) e S w = fine (fst (with-any c nothing)) (snd (with-any c nothing)) (subst (λ p → snd b ≤ for-keys p) (sym e) (bought-within (Call.about c) v)) , add-within (Call.about c) (fst b) S w
      where b = bought (Call.about c) v

    one-call-fine : (c : Call) (S : Shelf) → Within same? tree-of m S → Fine W c (fst (one-call c S)) × Within same? tree-of m (snd (one-call c S))
    one-call-fine c S w = by (take-out x S) (moved same? tree-of x S)
      where
      x = Call.about c
      by : (r : Maybe (Keys-for x) × Shelf) → Moved same? tree-of x S r → Fine W c (fst (served c r S)) × Within same? tree-of m (snd (served c r S))
      by (just k  , S′) e = fine (fst (with-any c (just k))) (snd (with-any c (just k))) tt , in-front same? tree-of m x S (just k , S′) k w e refl
      by (nothing , S′) e = missed-fine c (Call.prepare c) refl S w

    -- For every sequence of calls: every reply is fine, and every shelf is within the limits.
    All-fine : List Call → List (Reply × Shelf) → Set
    All-fine []       []             = ⊤
    All-fine (c ∷ cs) ((r , S) ∷ rs) = Fine W c r × Within same? tree-of m S × All-fine cs rs
    All-fine _        _              = ⊥

    session-fine : (cs : List Call) (S : Shelf) → Within same? tree-of m S → All-fine cs (session cs S)
    session-fine []       S w = tt
    session-fine (c ∷ cs) S w = fst h , snd h , session-fine cs (snd (one-call c S)) (snd h)
      where h = one-call-fine c S w

    from-empty : (cs : List Call) → All-fine cs (session cs [])
    from-empty cs = session-fine cs [] (tt , tt)

    -- The results of a call don't depend on what was on the shelf.
    any-shelf : (c : Call) (S S′ : Shelf) → Within same? tree-of m S → Within same? tree-of m S′ → only (Reply.stream (fst (one-call c S))) ≡ only (Reply.stream (fst (one-call c S′)))
    any-shelf c S S′ w w′ = trans (Fine.same-results (fst (one-call-fine c S w))) (sym (Fine.same-results (fst (one-call-fine c S′ w′))))
