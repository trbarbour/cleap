{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37L, what one more empty pair can do to the regions.
--
-- * A region without both members of the pair is a region as before, with the same members.
-- * The region that has both keeps together or falls into two parts, and no more: each of its members is still connected with one of the two.
-- * It keeps together exactly if there is another way from one of the two to the other.
-- * Regions never join.

module CA37L.NewZero where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; subst)
open import CA13H.Language using (Var)
open import CA30R.Ledger using (Ledger)
open import CA34H.Cliques using (apart)
open import CA36D.Regions using (regions)
open import CA36D.Split using (its-region)
open import CA37L.Answers using (New ; still ; only-two)
open import CA37L.Paths

private variable
  n : Nat

private
  differ : {A : Set} → true ≡ false → A
  differ ()

-- The same members, in whatever order
Same-members : List (Var n) → List (Var n) → Set
Same-members {n} g h = (x : Var n) → (x ∈ g → x ∈ h) × (x ∈ h → x ∈ g)

module _ {t u : Ledger n} {a b : Var n} (N : New t u a b) where

  private
    These : Var n → Var n → Set
    These x y = ((x ≡ a) × (y ≡ b)) ⊎ ((x ≡ b) × (y ≡ a))

    -- A link is there as before, or it was that of the two.
    survives : {x y : Var n} → Link t x y → Link u x y ⊎ These x y
    survives {x} {y} (linked p q) = by (apart u x y) (apart u y x) refl refl
      where
      by : (c d : Bool) → apart u x y ≡ c → apart u y x ≡ d → Link u x y ⊎ These x y
      by false false e f = inl (linked e f)
      by true  _     e _ = on (only-two N x y e)
        where
        on : _ → Link u x y ⊎ These x y
        on (inl h) = differ (trans (sym h) p)
        on (inr h) = inr h
      by false true  _ f = on (only-two N y x f)
        where
        on : _ → Link u x y ⊎ These x y
        on (inl h)             = differ (trans (sym h) q)
        on (inr (inl (k , l))) = inr (inr (l , k))
        on (inr (inr (k , l))) = inr (inl (l , k))

    link-before : {x y : Var n} → Link u x y → Link t x y
    link-before {x} {y} (linked p q) = linked (was x y p) (was y x q)
      where
      was : (x y : Var n) → apart u x y ≡ false → apart t x y ≡ false
      was x y e = by (apart t x y) refl
        where
        by : (c : Bool) → apart t x y ≡ c → c ≡ false
        by false _ = refl
        by true  f = differ (trans (sym (still N x y f)) e)

  -- What is connected now was so before.
  path-before : {x y : Var n} → Path u x y → Path t x y
  path-before here       = here
  path-before (p over l) = path-before p over link-before l

  -- Each member that was connected with one of the two is still connected with one of them.
  one-of-two : {x : Var n} → Path t a x → Path u a x ⊎ Path u b x
  one-of-two here       = inl here
  one-of-two (p over l) = by (one-of-two p) (survives l)
    where
    by : _ → _ → _
    by (inl q) (inl m)             = inl (q over m)
    by (inr q) (inl m)             = inr (q over m)
    by _       (inr (inl (_ , e))) = inr (subst (Path u b) (sym e) here)
    by _       (inr (inr (_ , e))) = inl (subst (Path u a) (sym e) here)

  -- With another way between the two, all stays connected.
  still-one : Path u a b → {x y : Var n} → Path t a x → Path t a y → Path u x y
  still-one w p q = back (from (one-of-two p)) then from (one-of-two q)
    where
    from : {z : Var n} → Path u a z ⊎ Path u b z → Path u a z
    from (inl r) = r
    from (inr r) = w then r

  -- What wasn't connected with the two is as it was.
  as-before : {x y : Var n} → (Path t a x → ⊥) → (Path t b x → ⊥) → Path t x y → Path u x y
  as-before f g here       = here
  as-before f g (p over l) = by (survives l)
    where
    by : _ → _
    by (inl m)             = as-before f g p over m
    by (inr (inl (e , _))) = ⊥-elim (f (back (subst (Path t _) e p)))
    by (inr (inr (e , _))) = ⊥-elim (g (back (subst (Path t _) e p)))

  ----------------------------------------------------------------------
  -- The same for the regions of ledgers that say the same in both cells

  module _ (V : Both-ways t) (W : Both-ways u) where

    -- Each region lies in one of those before.
    inside-one : (h : List (Var n)) → h ∈ regions u → (x : Var n) → x ∈ h → Σ (List (Var n)) λ g → (g ∈ regions t) × ((y : Var n) → y ∈ h → y ∈ g)
    inside-one h i x j = let g , k , l = its-region t x in g , k , λ y m → path-stays t g k l (path-before (connected u W h i x y j m))

    untouched : (g : List (Var n)) → g ∈ regions t → (a ∈ g → b ∈ g → ⊥) → (x : Var n) → x ∈ g → Σ (List (Var n)) λ h → (h ∈ regions u) × Same-members g h
    untouched g i no x j = let h , k , l = its-region u x in h , k , λ y →
      (λ m → path-stays u h k l (kept (connected t V g i x y j m))) , λ m → path-stays t g i j (path-before (connected u W h k x y l m))
      where
      -- One of the two is outside. So the link that is gone wasn't in this region.
      kept : {y : Var n} → Path t x y → Path u x y
      kept here               = here
      kept (_over_ {b = z} p l) = by (survives l)
        where
        by : _ → _
        by (inl m)             = kept p over m
        by (inr (inl (e , f))) = ⊥-elim (no (subst (_∈ g) e (path-stays t g i j p)) (subst (_∈ g) f (path-stays t g i j (p over l))))
        by (inr (inr (e , f))) = ⊥-elim (no (subst (_∈ g) f (path-stays t g i j (p over l))) (subst (_∈ g) e (path-stays t g i j p)))

    -- The region of the two: each of its members is now in the region of a or in that of b.
    at-most-two : (g : List (Var n)) → g ∈ regions t → a ∈ g → (x : Var n) → x ∈ g → Together u W a x ⊎ Together u W b x
    at-most-two g i j x k = by (one-of-two (connected t V g i a x j k))
      where
      by : _ → _
      by (inl p) = inl (path-together u W p)
      by (inr p) = inr (path-together u W p)

    -- It keeps together exactly if the two do.
    keeps-together : (g : List (Var n)) → g ∈ regions t → a ∈ g → Together u W a b → (x y : Var n) → x ∈ g → y ∈ g → Together u W x y
    keeps-together g i j w x y k l = path-together u W (still-one (together-path u W w) (connected t V g i a x j k) (connected t V g i a y j l))
