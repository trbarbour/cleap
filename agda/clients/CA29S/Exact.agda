{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29S, the converse: nothing much weaker than the witness will do. If a search is
-- cut although it has fuel for all listed keys but one, then one path asks for all of them,
-- and the proof gives it. So if no path does, that search ends, and to call it "cut" would
-- be wrong. The tree may have no other keys than the listed ones.
module CA29S.Exact where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (ID; Decisions; decided; sameID; Tree; ret; choice; fail; search; searchC; status; Status; cut; exhausted; both; Outcome; outcome; join; Exhausted; _≤_)
open import Kics.Types
open import CA15E.Assignments using (Assignment; Agrees; same-key; agrees-newest; agrees-less)
open import CA15E.Prune using (erase)
open import CA18B.Hints using (items; items-tree; unknown-of)
open import CA18B.Justified using (Known-key; Coveredᵀ; erased; unknown-right)
open import CA19F.Program using (Point)
open import CA20F.Support using (support; read)
open import CA22L.Cost using (Once; price; price-listed; distinct-once)
open import CA27B.Numbers using (go-on; go-on-agrees)
open import CA27B.Path using (Open; Asks; AsksC; Asks-all; paid)
open import CA27B.Right using (guard-at)
open import CA29S.Meet

private variable
  A : Set

------------------------------------------------------------------------
-- 1. Any tree

private
  no-just : {b : Bool} → _≡_ {A = Maybe Bool} (just b) nothing → ⊥
  no-just ()

  cut-side : (o p : Outcome A) → status (join o p) ≡ cut → (status o ≡ cut) ⊎ (status p ≡ cut)
  cut-side (outcome _ exhausted) p h = inr h
  cut-side (outcome _ cut)       p h = inl refl

  -- Another key stays as it was.
  still-open : (i j : ID) (b : Bool) (δ : Decisions) → sameID j i ≡ false → Open δ j → Open ((i , b) ∷ δ) j
  still-open i j b δ d o with sameID j i
  still-open i j b δ d  o | false = o
  still-open i j b δ () o | true

-- A path that agrees with the decisions and asks for all that is open
Path-for : Decisions → Tree A → List ID → Set
Path-for δ T js = Σ Assignment λ e → Agrees δ e × Asks-all e δ T js

module _ (js : List ID) (once : Once js) where

  cut-path  : (m : Nat) (δ : Decisions) (T : Tree A) → Coveredᵀ js T → price js δ ≤ suc m → status (search m δ T) ≡ cut → Path-for δ T js
  cut-pathC : (c : Maybe Bool) (m : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → decided i δ ≡ c → Coveredᵀ js (choice i l r)
            → price js δ ≤ suc m → status (searchC c m δ i l r) ≡ cut → Path-for δ (choice i l r) js
  cut-path m δ (ret _)        k h ()
  cut-path m δ fail           k h ()
  cut-path m δ (choice i l r) k h x = cut-pathC (decided i δ) m δ i l r refl k h x
  cut-pathC (just false) m δ i l r o (_ , kl , _) h x = let e , a , q = cut-path m δ l kl h x in
    e , a , λ j k n → inr (subst (λ b → AsksC b e l r j) (sym (a i false o)) (q j k n))
  cut-pathC (just true)  m δ i l r o (_ , _ , kr) h x = let e , a , q = cut-path m δ r kr h x in
    e , a , λ j k n → inr (subst (λ b → AsksC b e l r j) (sym (a i true o)) (q j k n))
  -- The last unit of fuel is missing, and `i` is the only key that is open.
  cut-pathC nothing zero δ i l r o (ki , _) h x = go-on δ , go-on-agrees δ , λ j k n → inl (only j k n)
    where
    after = (i , false) ∷ δ
    none : price js after ≡ zero
    none = by (price js after) (subst (_≤ 1) (price-listed i false δ js once o ki) h)
      where
      by : (p : Nat) → suc p ≤ 1 → p ≡ zero
      by zero    _ = refl
      by (suc _) ()
    only : (j : ID) → Known-key js j → Open δ j → i ≡ j
    only j k n = by (sameID j i) refl
      where
      by : (c : Bool) → sameID j i ≡ c → i ≡ j
      by true  q = sym (same-key j i q)
      by false q = ⊥-elim (absurd (trans (sym none) (price-listed j false after js once (still-open i j false δ q n) k)))
        where
        absurd : {p : Nat} → zero ≡ suc p → ⊥
        absurd ()
  cut-pathC {A = A} nothing (suc m) δ i l r o (ki , kl , kr) h x = by (cut-side (search m ((i , false) ∷ δ) l) (search m ((i , true) ∷ δ) r) x)
    where
    less : (b : Bool) → price js ((i , b) ∷ δ) ≤ suc m
    less b = subst (_≤ suc (suc m)) (price-listed i b δ js once o ki) h
    -- The path through one side asks for `i` and for what the side asks for.
    back : (b : Bool) (T : Tree A) → ((e : Assignment) (j : ID) → Asks e T j → AsksC b e l r j) → Path-for ((i , b) ∷ δ) T js → Path-for δ (choice i l r) js
    back b T to (e , a , q) = e , agrees-less i b δ e o a , λ j k n → on j k n (sameID j i) refl
      where
      on : (j : ID) → Known-key js j → Open δ j → (c : Bool) → sameID j i ≡ c → Asks e (choice i l r) j
      on j k n true  s = inl (sym (same-key j i s))
      on j k n false s = inr (subst (λ b → AsksC b e l r j) (sym (agrees-newest i b δ e a)) (to e j (q j k (still-open i j b δ s n))))
    by : (status (search m ((i , false) ∷ δ) l) ≡ cut) ⊎ (status (search m ((i , true) ∷ δ) r) ≡ cut) → Path-for δ (choice i l r) js
    by (inl y) = back false l (λ _ _ q → q) (cut-path m ((i , false) ∷ δ) l kl (less false) y)
    by (inr y) = back true  r (λ _ _ q → q) (cut-path m ((i , true) ∷ δ) r kr (less true) y)

  -- With fuel for all open keys but one, a search is cut exactly if there is such a path.
  path-cuts : (m : Nat) (δ : Decisions) (T : Tree A) → price js δ ≡ suc m → Path-for δ T js → status (search m δ T) ≡ cut
  path-cuts m δ T p (e , a , q) = by (status (search m δ T)) refl
    where
    too-much : (m : Nat) → suc m ≤ m → ⊥
    too-much (suc m) h = too-much m h
    by : (s : Status) → status (search m δ T) ≡ s → s ≡ cut
    by cut       _ = refl
    by exhausted x = ⊥-elim (too-much m (subst (_≤ m) p (paid js once e m δ T a q (subst Exhausted (sym x) tt))))

-- Has a tree no other keys? This walks the whole tree, so it is for small ones.
all-listed : (js : List ID) (T : Tree A) → Maybe (Coveredᵀ js T)
all-listed js (ret _)        = just tt
all-listed js fail           = just tt
all-listed js (choice i l r) = by (unknown-of js i) refl (all-listed js l) (all-listed js r)
  where
  by : (x : Maybe _) → unknown-of js i ≡ x → Maybe (Coveredᵀ js l) → Maybe (Coveredᵀ js r) → Maybe (Coveredᵀ js (choice i l r))
  by (just x) q (just a) (just b) = just ((x , unknown-right js i x q) , a , b)
  by _        _ _        _        = nothing

------------------------------------------------------------------------
-- 2. The guard. What the path asks for is met in the sum, or it is a key that the answer
-- repeats behind the guard.

guard-path : (t : Nat) (P : Point) (m : Nat) (δ : Decisions) → Coveredᵀ (support P) (guard-at t P) → price (support P) δ ≤ suc m → status (search m δ (guard-at t P)) ≡ cut
           → Σ Assignment λ e → Agrees δ e × ((i : ID) → Known-key (support P) i → Open δ i → Meets e (Point.numbers P) (items (Point.sum P)) i ⊎ Asks e (observePair (Point.after P)) i)
guard-path t P m δ k h x = let e , a , q = cut-path (support P) (distinct-once (read γ us)) m δ (guard-at t P) k h x in
  e , a , λ i k n → asks-meets e γ [] T i us (just t) (subst (λ T → Asks e T i) (sym (erased (Point.sum P) (Point.supply P) t γ (Point.after P) [])) (q i k n))
  where
  γ = Point.numbers P
  us = items (Point.sum P)
  T = observePair (Point.after P)
