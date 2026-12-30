{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36A: which single guard is enough? CA35B's interpreter takes out the first exclusion of a
-- request and wants names for the rest. Here every exclusion is tried. A success is a plan of CA35B, so
-- its theorems hold for it. A refusal has a proof that no exclusion of the request would do.
module CA36A.Select where

open import Agda.Builtin.Nat using (_==_)
open import Kics.Base
open import Kics.Bag
open import CA35B.Depths using (not)
open import CA35B.Language

------------------------------------------------------------------------
-- 1. A request without an exclusion, in all its copies

-- Is it this exclusion?
that : (u v : Nat) (a : Statement) → Dec (a ≡ not-both u v)
that u v (x-equals _)   = no λ ()
that u v (x-differs _)  = no λ ()
that u v (y-equals _)   = no λ ()
that u v (y-differs _)  = no λ ()
that u v (y-less _)     = no λ ()
that u v (y-not-less _) = no λ ()
that u v (not-both m n) with m ≟ u | n ≟ v
... | yes e | yes d = yes (trans (cong (λ m → not-both m n) e) (cong (not-both u) d))
... | no k  | _     = no λ e → k (cong first e)
  where
  first : Statement → Nat
  first (not-both m n) = m
  first _              = 0
... | yes _ | no k  = no λ e → k (cong second e)
  where
  second : Statement → Nat
  second (not-both m n) = n
  second _              = 0

unless : {P : Set} → Dec P → Statement → Request → Request
unless (yes _) a r = r
unless (no _)  a r = a ∷ r

without : (u v : Nat) → Request → Request
without u v []      = []
without u v (a ∷ r) = unless (that u v a) a (without u v r)

private
  absorb : (h m : Bool) → (m && h) ≡ (h && (m && h))
  absorb true  m     = refl
  absorb false true  = refl
  absorb false false = refl

  assoc-and : (a b c : Bool) → ((a && b) && c) ≡ (a && (b && c))
  assoc-and true  b c = refl
  assoc-and false b c = refl

-- The other statements and the guard mean the same as the request, together with one more copy.
put-back : (u v : Nat) (r : Request) (x y : Nat) → (meant (without u v r) x y && holds (not-both u v) x y) ≡ (meant r x y && holds (not-both u v) x y)
put-back u v []      x y = refl
put-back u v (a ∷ r) x y with that u v a
... | no _  = trans (assoc-and (holds a x y) _ _) (trans (cong (holds a x y &&_) (put-back u v r x y)) (sym (assoc-and (holds a x y) _ _)))
... | yes e = trans (put-back u v r x y) (trans (absorb h (meant r x y)) (trans (sym (assoc-and h (meant r x y) h)) (cong (λ a → (holds a x y && meant r x y) && h) (sym e))))
  where h = holds (not-both u v) x y

-- One more copy changes nothing where the exclusion is there.
idle : (a : Statement) (r : Request) → a ∈ r → (x y : Nat) → (meant r x y && holds a x y) ≡ meant r x y
idle a (c ∷ r) (inl e) x y = subst (λ a → ((holds c x y && meant r x y) && holds a x y) ≡ (holds c x y && meant r x y)) e (both (holds c x y) (meant r x y))
  where
  both : (h m : Bool) → ((h && m) && h) ≡ (h && m)
  both true  true  = refl
  both true  false = refl
  both false m     = refl
idle a (c ∷ r) (inr i) x y = trans (assoc-and (holds c x y) _ _) (cong (holds c x y &&_) (idle a r i x y))

guarded : (u v : Nat) (r : Request) → not-both u v ∈ r → (x y : Nat) → (meant (without u v r) x y && holds (not-both u v) x y) ≡ meant r x y
guarded u v r i x y = trans (put-back u v r x y) (idle (not-both u v) r i x y)

------------------------------------------------------------------------
-- 2. All exclusions of a request, one after the other

-- No exclusion of the list `l` leaves something that names can say.
None-of : Request → Request → Nat → Set
None-of l r b = (u v : Nat) → not-both u v ∈ l → No-names (meant (without u v r)) b

record Refusal (r : Request) (b : Nat) : Set where
  constructor refusal
  field
    no-names : No-names (meant r) b
    no-guard : None-of r r b
open Refusal public

data Works {r : Request} {b : Nat} : Plan r b → Set where
  names-work : (n : Named (meant r) b) → Works (by-names n)
  guard-works : (u v : Nat) (l : Request) (n : Named (meant l) b) (h : (x y : Nat) → (meant l x y && holds (not-both u v) x y) ≡ meant r x y) (un : No-names (meant r) b) → Works (by-guard u v l n h un)

Selected : Request → Nat → Set
Selected r b = Σ (Plan r b) Works ⊎ Refusal r b

private
  Tried : Request → Request → Nat → Set
  Tried l r b = Σ (Plan r b) Works ⊎ None-of l r b

  -- A statement that is no exclusion has nothing to try.
  pass : (a : Statement) (l r : Request) (b : Nat) → ((u v : Nat) → a ≡ not-both u v → ⊥) → Tried l r b → Tried (a ∷ l) r b
  pass a l r b h (inl p) = inl p
  pass a l r b h (inr n) = inr λ { u v (inl e) → ⊥-elim (h u v e) ; u v (inr i) → n u v i }

  try : (l r : Request) (b : Nat) → No-names (meant r) b → ((a : Statement) → a ∈ l → a ∈ r) → Tried l r b
  try []                   r b un h = inr λ u v ()
  try (x-equals k ∷ l)     r b un h = pass _ l r b (λ u v ()) (try l r b un λ a i → h a (inr i))
  try (x-differs k ∷ l)    r b un h = pass _ l r b (λ u v ()) (try l r b un λ a i → h a (inr i))
  try (y-equals k ∷ l)     r b un h = pass _ l r b (λ u v ()) (try l r b un λ a i → h a (inr i))
  try (y-differs k ∷ l)    r b un h = pass _ l r b (λ u v ()) (try l r b un λ a i → h a (inr i))
  try (y-less k ∷ l)       r b un h = pass _ l r b (λ u v ()) (try l r b un λ a i → h a (inr i))
  try (y-not-less k ∷ l)   r b un h = pass _ l r b (λ u v ()) (try l r b un λ a i → h a (inr i))
  try (not-both u v ∷ l)   r b un h = by (names? (meant (without u v r)) b)
    where
    by : Named (meant (without u v r)) b ⊎ No-names (meant (without u v r)) b → Tried (not-both u v ∷ l) r b
    by (inl n) = inl (by-guard u v (without u v r) n (guarded u v r (h _ (inl refl))) un , guard-works u v (without u v r) n (guarded u v r (h _ (inl refl))) un)
    by (inr k) = later (try l r b un λ a i → h a (inr i))
      where
      later : Tried l r b → Tried (not-both u v ∷ l) r b
      later (inl p) = inl p
      later (inr n) = inr λ { u′ v′ (inl e) → subst Without e k ; u′ v′ (inr i) → n u′ v′ i }
        where
        Without : Statement → Set
        Without (not-both u v) = No-names (meant (without u v r)) b
        Without _              = ⊤

-- Names first, then the guard that CA35B would take, then the other exclusions in the request's order
from-plan : (r : Request) (b : Nat) → Plan r b → Selected r b
from-plan r b (by-names n)            = inl (by-names n , names-work n)
from-plan r b (by-guard u v l n h un) = inl (by-guard u v l n h un , guard-works u v l n h un)
from-plan r b (no-way un)             = by (try r r b un λ a i → i)
  where
  by : Tried r r b → Selected r b
  by (inl p) = inl p
  by (inr n) = inr (refusal un n)

select : (r : Request) (b : Nat) → Selected r b
select r b = from-plan r b (plan r b)

-- What CA35B answers is answered in the same way.
same-route : (r : Request) (b : Nat) → (w : Works (plan r b)) → select r b ≡ inl (plan r b , w)
same-route r b = go (plan r b)
  where
  go : (p : Plan r b) (w : Works p) → from-plan r b p ≡ inl (p , w)
  go _ (names-work n)           = refl
  go _ (guard-works u v l n h un) = refl

------------------------------------------------------------------------
-- 3. One copy taken out is no better than all of them. So the refusal also covers every way to write
-- the request as one exclusion and the rest.

private
  in-front : (l m : Request) (a : Statement) (x y : Nat) → meant (l ++ (a ∷ m)) x y ≡ (meant (l ++ m) x y && holds a x y)
  in-front []      m a x y = swap (holds a x y) (meant m x y)
    where
    swap : (a b : Bool) → (a && b) ≡ (b && a)
    swap true  true  = refl
    swap true  false = refl
    swap false true  = refl
    swap false false = refl
  in-front (c ∷ l) m a x y = trans (cong (holds c x y &&_) (in-front l m a x y)) (sym (assoc-and (holds c x y) _ _))

  without-more : (u v : Nat) (l m : Request) → without u v (l ++ (not-both u v ∷ m)) ≡ without u v (l ++ m)
  without-more u v [] m with that u v (not-both u v)
  ... | yes _ = refl
  ... | no n  = ⊥-elim (n refl)
  without-more u v (a ∷ l) m with that u v a
  ... | yes _ = without-more u v l m
  ... | no _  = cong (a ∷_) (without-more u v l m)

  -- Without a copy, nothing is taken out. With one, the exclusion is still said.
  here-or-not : (u v : Nat) (r : Request) → (not-both u v ∈ r) ⊎ (without u v r ≡ r)
  here-or-not u v []      = inr refl
  here-or-not u v (a ∷ r) with that u v a
  ... | yes e = inl (inl e)
  ... | no _  = by (here-or-not u v r)
    where
    by : (not-both u v ∈ r) ⊎ (without u v r ≡ r) → (not-both u v ∈ (a ∷ r)) ⊎ (a ∷ without u v r ≡ a ∷ r)
    by (inl i) = inl (inr i)
    by (inr e) = inr (cong (a ∷_) e)

fits-same : (H H′ : Condition) (b : Nat) → ((x y : Nat) → H x y ≡ H′ x y) → No-names H′ b → No-names H b
fits-same H H′ b e un f d h = un f d λ x y x≤ y≤ → trans (h x y x≤ y≤) (e x y)

one-copy : (l m : Request) (u v b : Nat) → Refusal (l ++ (not-both u v ∷ m)) b → No-names (meant (l ++ m)) b
one-copy l m u v b (refusal un none) = by (here-or-not u v (l ++ m))
  where
  is-in : (l : Request) → not-both u v ∈ (l ++ (not-both u v ∷ m))
  is-in []      = inl refl
  is-in (a ∷ l) = inr (is-in l)
  by : (not-both u v ∈ (l ++ m)) ⊎ (without u v (l ++ m) ≡ (l ++ m)) → No-names (meant (l ++ m)) b
  by (inl i) = fits-same _ _ b (λ x y → trans (sym (idle (not-both u v) (l ++ m) i x y)) (sym (in-front l m (not-both u v) x y))) un
  by (inr e) = subst (λ r → No-names (meant r) b) (trans (without-more u v l m) e) (none u v (is-in l))
