{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31Q, what the client costs at most. A hunt passes at most as many choices for each
-- probe as the longest path of its tree has. The two searches together visit at most the
-- nodes of the ordinary search (CA31B). So the number of probes is a limit on what is added.
--
-- This counts what the model's functions do: choices that a hunt passes, and nodes that a
-- search visits. The small searches of a hunt that decides some keys at once aren't in it.
module CA31Q.Bound where

open import Agda.Builtin.Nat using (_<_; _*_)
open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run; find)
open import CA10E.Budgets using (≤-trans)
open import CA11C.Size using (+-mono)
open import CA15E.Assignments using (Assignment)
open import CA15E.Prune using (visits; skipped)
open import CA15E.Sound using (Each; each-++)
open import CA18B.Hints using (items)
open import CA18B.Justified using (Coveredᵀ)
open import CA19F.Program using (Point)
open import CA20F.Support using (support; read)
open import CA20F.Use using (report-on)
open import CA22L.Cost using (Once; price; distinct-once)
open import CA29S.Exact using (Path-for)
open import CA30B.Guard using (alone; alone-covered)
open import CA31B.Visits using (settling; all-nodes; never-more)
open import CA31C.Hunt

private variable
  X Y : Set

private
  max-left : (a b : Nat) → a ≤ max a b
  max-left a b = fst (max-≤ a b (max a b) (≤-refl (max a b)))

  max-right : (a b : Nat) → b ≤ max a b
  max-right a b = snd (max-≤ a b (max a b) (≤-refl (max a b)))

module _ {A : Set} (js : List ID) (once : Once js) (r : Nat) (g : Assignment) where

  private
    P = Part {A = A} js once r g
    below = Part.below

  Low : Nat → P → Set
  Low h o = height (below o) ≤ h

  -- What a probe leaves is no higher than the tree that it was given.
  Leaves : Nat → {n : Nat} → Probe {A = A} js once r g X n → Set
  Leaves h (hit _)           = ⊤
  Leaves h (passed os _ _ _) = Each (Low h) os

  private
    lower : (a b : Nat) → a ≤ b → (os : List P) → Each (Low a) os → Each (Low b) os
    lower a b h []       _       = tt
    lower a b h (o ∷ os) (l , k) = ≤-trans (height (below o)) a b l h , lower a b h os k

    further-leaves : (h h′ : Nat) → h ≤ h′ → (a n : Nat) (i : a ≤ n) (to : X → Y) (from : Y → X) (x : Probe {A = A} js once r g X a) → Leaves h x → Leaves h′ (further {A = A} js once r g a n i to from x)
    further-leaves h h′ l a n i to from (hit _)           k = tt
    further-leaves h h′ l a n i to from (passed os _ _ _) k = lower h h′ l os k

    beside-leaves : (h h′ : Nat) → h ≤ h′ → (o : P) → Low h′ o → (a n : Nat) (i : ways (below o) + a ≤ n) (to : X → Y) (other : There {A = A} js once r g o → Y) (from : Y → There {A = A} js once r g o ⊎ X)
                    (x : Probe {A = A} js once r g X a) → Leaves h x → Leaves h′ (beside {A = A} js once r g o a n i to other from x)
    beside-leaves h h′ l o q a n i to other from (hit _)           k = tt
    beside-leaves h h′ l o q a n i to other from (passed os _ _ _) k = q , lower h h′ l os k

    probe-leaves  : (h : Nat) (δ : Decisions) (T : Tree A) (p : Nat) (k : Coveredᵀ js T) (q : price js δ ≡ p) → height T ≤ h → Leaves h (probe js once r g δ T p k q)
    walk-leaves   : (few : Bool) (h : Nat) (δ : Decisions) (T : Tree A) (m : Nat) (k : Coveredᵀ js T) (q : price js δ ≡ suc m) → height T ≤ h → Leaves h (walk js once r g few δ T m k q)
    chosen-leaves : (c : Maybe Bool) (h : Nat) (δ : Decisions) (i : ID) (l r′ : Tree A) (m : Nat) (o : decided i δ ≡ c) (k : Coveredᵀ js (choice i l r′)) (q : price js δ ≡ suc m)
                  → height (choice i l r′) ≤ h → Leaves h (chosen js once r g c δ i l r′ m o k q)
    guided-leaves : (b : Bool) (h : Nat) (δ : Decisions) (i : ID) (l r′ : Tree A) (m : Nat) (o : decided i δ ≡ nothing) (k : Coveredᵀ js (choice i l r′)) (q : price js δ ≡ suc m)
                  → height (choice i l r′) ≤ h → Leaves h (guided js once r g b δ i l r′ m o k q)

    settled-leaves : (h n : Nat) (i : 1 ≤ n) (d : X ⊎ (X → ⊥)) → Leaves h (settled {A = A} js once r g n i d)
    settled-leaves h n i (inl _) = tt
    settled-leaves h n i (inr _) = tt

    -- Each side is lower than the choice.
    left-low : (a b h : Nat) → suc (max a b) ≤ h → a ≤ h
    left-low a b (suc h) l = ≤-suc a h (≤-trans a (max a b) h (max-left a b) l)
    right-low : (a b h : Nat) → suc (max a b) ≤ h → b ≤ h
    right-low a b (suc h) l = ≤-suc b h (≤-trans b (max a b) h (max-right a b) l)

    probe-leaves h δ T zero    k q l = tt
    probe-leaves h δ T (suc m) k q l = walk-leaves (m < r) h δ T m k q l
    walk-leaves true  h δ T               m k q l = settled-leaves h (ways T) (one-way T) (at-once {A = A} js once r g δ T m k q)
    walk-leaves false h δ (ret v)         m k q l = settled-leaves h 1 tt (at-once {A = A} js once r g δ (ret v) m k q)
    walk-leaves false h δ fail            m k q l = settled-leaves h 1 tt (at-once {A = A} js once r g δ fail m k q)
    walk-leaves false h δ (choice i l′ r′) m k q l = chosen-leaves (decided i δ) h δ i l′ r′ m refl k q l
    chosen-leaves (just false) h δ i l′ r′ m o (_ , kl , _) q l = further-leaves h h (≤-refl h) _ _ _ _ _ (probe js once r g δ l′ (suc m) kl q) (probe-leaves h δ l′ (suc m) kl q (left-low (height l′) (height r′) h l))
    chosen-leaves (just true)  h δ i l′ r′ m o (_ , _ , kr) q l = further-leaves h h (≤-refl h) _ _ _ _ _ (probe js once r g δ r′ (suc m) kr q) (probe-leaves h δ r′ (suc m) kr q (right-low (height l′) (height r′) h l))
    chosen-leaves nothing      h δ i l′ r′ m o k q l = guided-leaves (g i) h δ i l′ r′ m o k q l
    guided-leaves false h δ i l′ r′ m o (_ , kl , _) q l = beside-leaves h h (≤-refl h) _ (right-low (height l′) (height r′) h l) _ _ _ _ _ _ (probe js once r g ((i , false) ∷ δ) l′ m kl _)
      (probe-leaves h ((i , false) ∷ δ) l′ m kl _ (left-low (height l′) (height r′) h l))
    guided-leaves true  h δ i l′ r′ m o (_ , _ , kr) q l = beside-leaves h h (≤-refl h) _ (left-low (height l′) (height r′) h l) _ _ _ _ _ _ (probe js once r g ((i , true) ∷ δ) r′ m kr _)
      (probe-leaves h ((i , true) ∷ δ) r′ m kr _ (right-low (height l′) (height r′) h l))

  ------------------------------------------------------------------------
  -- The choices that one probe passes. This goes the way of `probe`.

  passes     : Decisions → Tree A → Nat → Nat
  passes-if  : Bool → Decisions → Tree A → Nat → Nat
  passes-by  : Maybe Bool → Decisions → ID → Tree A → Tree A → Nat → Nat
  passes-to  : Bool → Decisions → ID → Tree A → Tree A → Nat → Nat
  passes δ T zero    = 0
  passes δ T (suc m) = passes-if (m < r) δ T m
  passes-if true  δ T               m = 0
  passes-if false δ (ret _)         m = 0
  passes-if false δ fail            m = 0
  passes-if false δ (choice i l r′) m = suc (passes-by (decided i δ) δ i l r′ m)
  passes-by (just false) δ i l r′ m = passes δ l (suc m)
  passes-by (just true)  δ i l r′ m = passes δ r′ (suc m)
  passes-by nothing      δ i l r′ m = passes-to (g i) δ i l r′ m
  passes-to false δ i l r′ m = passes ((i , false) ∷ δ) l m
  passes-to true  δ i l r′ m = passes ((i , true) ∷ δ) r′ m

  passes-low : (δ : Decisions) (T : Tree A) (p : Nat) → passes δ T p ≤ height T
  if-low     : (few : Bool) (δ : Decisions) (T : Tree A) (m : Nat) → passes-if few δ T m ≤ height T
  by-low     : (c : Maybe Bool) (δ : Decisions) (i : ID) (l r′ : Tree A) (m : Nat) → passes-by c δ i l r′ m ≤ max (height l) (height r′)
  to-low     : (b : Bool) (δ : Decisions) (i : ID) (l r′ : Tree A) (m : Nat) → passes-to b δ i l r′ m ≤ max (height l) (height r′)
  passes-low δ T zero    = tt
  passes-low δ T (suc m) = if-low (m < r) δ T m
  if-low true  δ T               m = tt
  if-low false δ (ret _)         m = tt
  if-low false δ fail            m = tt
  if-low false δ (choice i l r′) m = by-low (decided i δ) δ i l r′ m
  by-low (just false) δ i l r′ m = ≤-trans (passes δ l (suc m)) (height l) _ (passes-low δ l (suc m)) (max-left (height l) (height r′))
  by-low (just true)  δ i l r′ m = ≤-trans (passes δ r′ (suc m)) (height r′) _ (passes-low δ r′ (suc m)) (max-right (height l) (height r′))
  by-low nothing      δ i l r′ m = to-low (g i) δ i l r′ m
  to-low false δ i l r′ m = ≤-trans (passes ((i , false) ∷ δ) l m) (height l) _ (passes-low ((i , false) ∷ δ) l m) (max-left (height l) (height r′))
  to-low true  δ i l r′ m = ≤-trans (passes ((i , true) ∷ δ) r′ m) (height r′) _ (passes-low ((i , true) ∷ δ) r′ m) (max-right (height l) (height r′))

  -- And those of a whole hunt
  hunt-passes : Nat → List P → Nat
  then-passes : {n : Nat} → Nat → List P → Probe {A = A} js once r g X n → Nat
  hunt-passes n       []                        = 0
  hunt-passes zero    (_ ∷ _)                   = 0
  hunt-passes (suc n) (part δ T p k q ∷ os) = passes δ T p + then-passes n os (probe js once r g δ T p k q)
  then-passes n os (hit _)             = 0
  then-passes n os (passed left _ _ _) = hunt-passes n (os ++ left)

  -- At most the longest path, once for each probe
  hunt-low : (n h : Nat) (os : List P) → Each (Low h) os → hunt-passes n os ≤ n * h
  hunt-low n       h []       _ = tt
  hunt-low zero    h (_ ∷ _)  _ = tt
  hunt-low (suc n) h (part δ T p k q ∷ os) (l , ls) =
    +-mono (passes δ T p) h (then-passes n os (probe js once r g δ T p k q)) (n * h) (≤-trans (passes δ T p) (height T) h (passes-low δ T p) l)
      (by (probe js once r g δ T p k q) (probe-leaves h δ T p k q l))
    where
    by : (x : Probe {A = A} js once r g (Path-for δ T js) (ways T)) → Leaves h x → then-passes n os x ≤ n * h
    by (hit _)             _ = tt
    by (passed left _ _ _) k = hunt-low n h (os ++ left) (each-++ os ls k)

------------------------------------------------------------------------
-- The client: what the report visits, what the hunt passes, and what is settled. If a part
-- isn't needed, it is less.

module _ (k m n r : Nat) (g : Assignment) (t : Nat) (P : Point) where

  private
    ks = support P
    R = report-on k m t P

  looked : Nat
  looked = hunt-passes {A = ⊤} ks (distinct-once (read (Point.numbers P) (items (Point.sum P)))) r g n (part [] (alone t P) (price ks []) (alone-covered t P) refl ∷ [])

  at-most-added : (visits R + settling (skipped R)) + looked ≤ all-nodes k m t P + n * height (alone t P)
  at-most-added = +-mono (visits R + settling (skipped R)) (all-nodes k m t P) looked (n * height (alone t P)) (never-more k m t P)
    (hunt-low {A = ⊤} ks _ r g n (height (alone t P)) _ (≤-refl (height (alone t P)) , tt))
