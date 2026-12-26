{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20D, how much is saved for later. One family, `d` different keys drawn one after the
-- other, written in two ways: as `d` nested splits with a leaf for every word, and as one block.
-- With fuel `f` below `d` the flat list has 2^d branches for the splits and the ordered account
-- has 2^f items, one for each prefix the search stopped at. The block has one item.
module CA20D.Depth where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst ; each)
open import Kics.Runtime
open import CA14C.Program
open import CA18D.Word using (need ; length ; open-keysC ; open-keys ; open-keys-cong ; shut ; shut-more)
open import CA19B.Plan
open import CA19B.Words using (stopped)
open import CA20D.Account
open import CA20D.InPlace using (each-++)
open import CA20D.Flat using (flat ; under)

private variable
  A : Set

-- The key at a height above the leaves
key : Nat → ID
key zero    = []
key (suc d) = false ∷ key d

keys-down : (d : Nat) → Keys d
keys-down zero    = tt
keys-down (suc d) = key d , keys-down d

nested : (d : Nat) → (Bits d → A) → Plan A
nested zero    g = block 0 tt [] g
nested (suc d) g = split (key d) (nested d λ ρ → g (false , ρ)) (nested d λ ρ → g (true , ρ))

in-one-block : (d : Nat) → (Bits d → A) → Plan A
in-one-block d g = block d (keys-down d) [] g

-- Both have the same tree, so the search can't tell them apart.
sides : {l l′ r r′ : Tree A} (i : ID) → l ≡ l′ → r ≡ r′ → choice i l r ≡ choice i l′ r′
sides i refl refl = refl

same-tree : (d : Nat) (g : Bits d → A) → tree (nested d g) ≡ tree (in-one-block d g)
same-tree zero    g = refl
same-tree (suc d) g = sides (key d) (same-tree d _) (same-tree d _)

------------------------------------------------------------------------
-- The keys are open all the way down.

double : Nat → Nat
double n = n + n

two-to : Nat → Nat
two-to zero    = 1
two-to (suc n) = double (two-to n)

-- All keys up to the height `d` are open.
Open-below : Nat → Decisions → Set
Open-below zero    δ = ⊤
Open-below (suc d) δ = (decided (key d) δ ≡ nothing) × Open-below d δ

private
  higher : (d k : Nat) → sameID (key d) (key (suc k + d)) ≡ false
  higher zero    k = refl
  higher (suc d) k = trans (cong (λ n → sameID (key d) (key n)) (shift k d)) (higher d k)
    where
    shift : (k d : Nat) → k + suc d ≡ suc (k + d)
    shift zero    d = refl
    shift (suc k) d = cong suc (shift k d)

  past : (i j : ID) (b : Bool) (δ : Decisions) → sameID i j ≡ false → decided i δ ≡ nothing → decided i ((j , b) ∷ δ) ≡ nothing
  past i j b δ e u with sameID i j
  past i j b δ e  u | false = u
  past i j b δ () u | true

  still : (d k : Nat) (b : Bool) (δ : Decisions) → Open-below d δ → Open-below d ((key (k + d) , b) ∷ δ)
  still zero    k b δ o       = tt
  still (suc d) k b δ (u , o) = past (key d) (key (k + suc d)) b δ (trans (cong (λ n → sameID (key d) (key n)) (shift k d)) (higher d k)) u
    , subst (λ n → Open-below d ((key n , b) ∷ δ)) (sym (shift k d)) (still d (suc k) b δ o)
    where
    shift : (k d : Nat) → k + suc d ≡ suc (k + d)
    shift zero    d = refl
    shift (suc k) d = cong suc (shift k d)

below : (d : Nat) (b : Bool) (δ : Decisions) → Open-below (suc d) δ → Open-below d ((key d , b) ∷ δ)
below d b δ (_ , o) = still d zero b δ o

all-open : (d : Nat) → Open-below d []
all-open zero    = tt
all-open (suc d) = refl , all-open d

------------------------------------------------------------------------
-- The counts

length-++ : (xs ys : List A) → length (xs ++ ys) ≡ length xs + length ys
length-++ []       ys = refl
length-++ (x ∷ xs) ys = cong suc (length-++ xs ys)

private
  two-of : {k l m : Nat} → k ≡ m → l ≡ m → k + l ≡ double m
  two-of refl refl = refl

-- 2^f items for fuel `f`, whatever stands above: `k` levels more than the fuel pays for
held-items : (f k : Nat) (g : Bits (f + suc k) → A) (δ : Decisions) (π : Route) → Open-below (f + suc k) δ
           → length (waiting (account f δ π (nested (f + suc k) g))) ≡ two-to f
held-items zero    k g δ π (u , o) = cong (λ m → length (waiting (accountC m zero δ π (key k) (nested k λ ρ → g (false , ρ)) (nested k λ ρ → g (true , ρ))))) u
held-items {A} (suc f) k g δ π (u , o) = trans (cong (λ m → length (waiting (accountC m (suc f) δ π (key d) l r))) u)
  (trans (cong length (each-++ (account f ((key d , false) ∷ δ) (π ▹ (key d , false)) l) _ waiting-in))
  (trans (length-++ (waiting (account f ((key d , false) ∷ δ) (π ▹ (key d , false)) l)) _)
  (two-of (held-items f k _ _ _ (below d false δ (u , o))) (held-items f k _ _ _ (below d true δ (u , o))))))
  where
  d = f + suc k
  l r : Plan A
  l = nested d λ ρ → g (false , ρ)
  r = nested d λ ρ → g (true , ρ)

-- Every one of the 2^d leaves is in the flat list, if the fuel doesn't reach them.
module _ {A : Set} where
  open import CA19B.Exact using (is-just)
  open import CA20D.Flat using (can ; short ; same-test ; select-ext ; select-++ ; stops-at)

  private
    side-count : (s t : Branch A → Bool) (i : ID) (b : Bool) → ((β : Branch A) → s (via i b β) ≡ t β) → (βs : List (Branch A))
               → length (select s (map (via i b) βs)) ≡ length (select t βs)
    side-count s t i b e []       = refl
    side-count s t i b e (β ∷ βs) = trans (cong (λ c → length (keep-if c (via i b β) (select s (map (via i b) βs)))) (e β)) (go (t β))
      where
      go : (c : Bool) → length (keep-if c (via i b β) (select s (map (via i b) βs))) ≡ length (keep-if c β (select t βs))
      go true  = cong suc (side-count s t i b e βs)
      go false = side-count s t i b e βs

    both-counts : (s : Branch A → Bool) (i : ID) (p q : Plan A) → length (select s (branches (split i p q)))
                ≡ length (select s (map (via i false) (branches p))) + length (select s (map (via i true) (branches q)))
    both-counts s i p q = trans (cong length (select-++ s (map (via i false) (branches p)) _)) (length-++ (select s (map (via i false) (branches p))) _)

    enterable : (e : Entry) → is-just (one-more e) ≡ is-just e
    enterable nothing  = refl
    enterable (just _) = refl

    unit : (e : Entry) (f : Nat) (β : Branch A) → stops-at (one-more e) (suc f) (width β) (keys β) ≡ stops-at e f (width β) (keys β)
    unit nothing  f β = refl
    unit (just _) f β = refl

    no-unit : (e : Entry) (β : Branch A) → stops-at (one-more e) zero (width β) (keys β) ≡ is-just e
    no-unit nothing  β = refl
    no-unit (just _) β = refl

  leaves : (d : Nat) (g : Bits d → A) (δ : Decisions) → Open-below d δ → length (select (can δ) (branches (nested d g))) ≡ two-to d
  leaves zero    g δ o       = refl
  leaves (suc d) g δ (u , o) = trans (both-counts (can δ) (key d) (nested d λ ρ → g (false , ρ)) (nested d λ ρ → g (true , ρ))) (two-of (one-side false _) (one-side true _))
    where
    one-side : (b : Bool) (h : Bits d → A) → length (select (can δ) (map (via (key d) b) (branches (nested d h)))) ≡ two-to d
    one-side b h = trans (side-count (can δ) (can ((key d , b) ∷ δ)) (key d) b
      (λ β → trans (cong (λ m → is-just (enterC m δ (key d) b (route β))) u) (enterable (enter ((key d , b) ∷ δ) (route β)))) (branches (nested d h)))
      (leaves d h ((key d , b) ∷ δ) (below d b δ (u , o)))

  flat-branches : (f k : Nat) (g : Bits (f + suc k) → A) (δ : Decisions) → Open-below (f + suc k) δ → length (stopped f δ (nested (f + suc k) g)) ≡ two-to (f + suc k)
  flat-branches f k g δ o = trans (cong length (select-ext _ _ (same-test f δ) (branches (nested (f + suc k) g)))) (go f k g δ o)
    where
    seen : {i : ID} (δ : Decisions) → decided i δ ≡ nothing → (f : Nat) (b : Bool) (β : Branch A) → short f δ (via i b β) ≡ stops-at (one-more (enter ((i , b) ∷ δ) (route β))) f (width β) (keys β)
    seen {i} δ u f b β = cong (λ m → stops-at (enterC m δ i b (route β)) f (width β) (keys β)) u
    go : (f k : Nat) (g : Bits (f + suc k) → A) (δ : Decisions) → Open-below (f + suc k) δ → length (select (short f δ) (branches (nested (f + suc k) g))) ≡ two-to (f + suc k)
    go zero k g δ (u , o) = trans (both-counts (short zero δ) (key k) (nested k λ ρ → g (false , ρ)) (nested k λ ρ → g (true , ρ))) (two-of (one-side false _) (one-side true _))
      where
      one-side : (b : Bool) (h : Bits k → A) → length (select (short zero δ) (map (via (key k) b) (branches (nested k h)))) ≡ two-to k
      one-side b h = trans (side-count (short zero δ) (can ((key k , b) ∷ δ)) (key k) b
        (λ β → trans (seen δ u zero b β) (no-unit (enter ((key k , b) ∷ δ) (route β)) β)) (branches (nested k h)))
        (leaves k h ((key k , b) ∷ δ) (below k b δ (u , o)))
    go (suc f) k g δ (u , o) = trans (both-counts (short (suc f) δ) (key d) (nested d λ ρ → g (false , ρ)) (nested d λ ρ → g (true , ρ))) (two-of (one-side false _) (one-side true _))
      where
      d = f + suc k
      one-side : (b : Bool) (h : Bits d → A) → length (select (short (suc f) δ) (map (via (key d) b) (branches (nested d h)))) ≡ two-to d
      one-side b h = trans (side-count (short (suc f) δ) (short f ((key d , b) ∷ δ)) (key d) b
        (λ β → trans (seen δ u (suc f) b β) (unit (enter ((key d , b) ∷ δ) (route β)) f β)) (branches (nested d h)))
        (go f k h ((key d , b) ∷ δ) (below d b δ (u , o)))

-- A block is one item at most, whatever its width, keys and guards are.
one-item : (n : Nat) (ks : Keys n) (gs : Guards n) (g : Bits n → A) (f : Nat) (δ : Decisions) (π : Route)
         → length (account f δ π (block n ks gs g)) ≡ 1
one-item n ks gs g f δ π = go (left-to-pay (need n δ ks) f)
  where
  go : (m : Maybe Nat) → length (settle m δ π n ks gs g) ≡ 1
  go nothing  = refl
  go (just _) = refl

-- The counts for a run from the start
counts : (f k : Nat) (g : Bits (f + suc k) → A) → let d = f + suc k in
         (length (stopped f [] (nested d g)) ≡ two-to d) × (length (waiting (account f [] [] (nested d g))) ≡ two-to f)
counts f k g = flat-branches f k g [] (all-open (f + suc k)) , held-items f k g [] [] (all-open (f + suc k))
