{-# OPTIONS --safe --cubical-compatible #-}

module CA39C.Order where

open import Kics.Base
open import Kics.Bag using (trans; cong)
open import CA35B.Language using (Condition)
open import CA37A.Table using (table; Table)
open import CA37A.Select using (mark)
open import CA37Q.Wide using (first-up; or-later)
open import CA38B.Choose using (later)
open import CA38B.Fast using (Two; quick-two; first-at; seconds; second-at)

-- Collect all successes, preserving the original names (including order).
as-list : Maybe Two → List Two
as-list nothing = []
as-list (just p) = p ∷ []

first : List Two → Maybe Two
first [] = nothing
first (p ∷ ps) = just p

ascending : Nat → (Nat → List Two) → List Two
ascending zero f = f 0
ascending (suc m) f = f 0 ++ ascending m (λ i → f (suc i))

least : (m : Nat) (f : Nat → List Two) (k : Nat → Maybe Two) →
  ((i : Nat) → first (f i) ≡ k i) → first (ascending m f) ≡ first-up m k
least zero f k e = e 0
least (suc m) f k e = trans (go (f 0)) (cong (or-later m next) (e 0))
  where
  next = λ i → k (suc i)
  more = λ i → f (suc i)
  go : (xs : List Two) → first (xs ++ ascending m more) ≡ or-later m next (first xs)
  go [] = least m more next (λ i → e (suc i))
  go (_ ∷ _) = refl

head-of : (p : Maybe Two) → first (as-list p) ≡ p
head-of nothing = refl
head-of (just _) = refl

module _ (H : Condition) (b : Nat) where
  private T = table H b

  -- For fixed u,v the second point is next in increasing x, then y.
  attempt : Table → Nat → Nat → Nat → Nat → Maybe Two
  attempt A u v x y = second-at b A u v x y (later u v x y) (H x y)

  following : Table → Nat → Nat → List Two
  following A u v = ascending b λ x → ascending x λ y → as-list (attempt A u v x y)

  first-following : (A : Table) (u v : Nat) → first (following A u v) ≡ seconds H b A u v
  first-following A u v = least b
    (λ x → ascending x λ y → as-list (k x y)) (λ x → first-up x (k x))
    (λ x → least x (λ y → as-list (k x y)) (k x) (λ y → head-of (k x y)))
    where k = attempt A u v

  row : Nat → Nat → Bool → List Two
  row u v true = []
  row u v false = following (mark u v T) u v

  row-is : (u v : Nat) (w : Bool) → first (row u v w) ≡ first-at H b T u v w
  row-is u v true = refl
  row-is u v false = first-following (mark u v T) u v

  routes : List Two
  routes = ascending b λ u → ascending u λ v → row u v (H u v)

  first-route : first routes ≡ quick-two H b
  first-route = least b (λ u → ascending u (r u)) (λ u → first-up u (k u))
    (λ u → least u (r u) (k u) (λ v → row-is u v (H u v)))
    where
    r = λ u v → row u v (H u v)
    k = λ u v → first-at H b T u v (H u v)
