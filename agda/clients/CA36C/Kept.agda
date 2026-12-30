{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36C: what answers leave of one draw. Its numbers are at most its bound, answers beyond the
-- questions don't matter, and a "no" at v's own depth takes out v and nothing else.
module CA36C.Kept where

open import Agda.Builtin.Nat using (_-_; _==_)
open import Kics.Base
open import Kics.Bag
open import Kics.Runtime using (_≤_)
open import CA33B.Draws using (Draw; fixed; ask)
open import CA33Q.Names using (left-of)
open import CA35B.Depths using (not)
open import CA35C.Asked using (Offers)

------------------------------------------------------------------------
-- 1. A draw without a value

with-first : Nat → Maybe Draw → Maybe Draw
with-first u nothing  = just (fixed u)
with-first u (just d) = just (ask u d)

keep-first : Bool → Nat → Maybe Draw → Maybe Draw
keep-first true  u r = with-first u r
keep-first false u r = r

-- `nothing` if the draw offers no other value
drop : Nat → Draw → Maybe Draw
drop v (fixed u) = keep-first (not (u == v)) u nothing
drop v (ask u d) = keep-first (not (u == v)) u (drop v d)

------------------------------------------------------------------------
-- 2. Bounds

≤-self : (n : Nat) → n ≤ n
≤-self zero    = tt
≤-self (suc n) = ≤-self n

≤-trans : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
≤-trans zero    b       c       p q = tt
≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q
≤-trans (suc a) (suc b) zero    p q = ⊥-elim q
≤-trans (suc a) zero    c       p q = ⊥-elim p

≤-suc : (a n : Nat) → a ≤ n → a ≤ suc n
≤-suc a n h = ≤-trans a n (suc n) h (up n)
  where
  up : (n : Nat) → n ≤ suc n
  up zero    = tt
  up (suc n) = up n

offered : (f : Nat → Maybe Bool) (m n : Nat) → m ≤ n → Offers (_≤ n) (left-of f m)
offered f zero    n h = tt
offered f (suc m) n h with f (suc m) | offered f m n (≤-trans m (suc m) n (≤-suc m m (≤-self m)) h)
... | just false | r = h
... | just true  | r = r
... | nothing    | r = h , r

-- Answers that agree on the numbers that are asked about
left≡ : (f g : Nat → Maybe Bool) (m : Nat) → ((v : Nat) → suc v ≤ m → f (suc v) ≡ g (suc v)) → left-of f m ≡ left-of g m
left≡ f g zero    h = refl
left≡ f g (suc m) h with f (suc m) | g (suc m) | h m (≤-self m)
... | just false | _ | refl = refl
... | just true  | _ | refl = left≡ f g m λ v v< → h v (≤-trans v (suc v) m (≤-suc v v (≤-self v)) v<)
... | nothing    | _ | refl = cong (ask (suc m)) (left≡ f g m λ v v< → h v (≤-trans v (suc v) m (≤-suc v v (≤-self v)) v<))

below-it : (m v : Nat) → suc v ≤ m → suc (m - suc v) ≤ m
below-it (suc m) zero    h = ≤-self m
below-it (suc (suc m)) (suc v) h = ≤-suc (suc (suc m - suc v)) (suc m) (below-it (suc m) v h)
below-it (suc zero) (suc v) h = ⊥-elim h

too-far : (k n : Nat) → suc n ≤ k → n ≡ k → ⊥
too-far (suc k) zero    h ()
too-far (suc k) (suc n) h e = too-far k n h (cong (λ { zero → n ; (suc n) → n }) e)


-- Up to m, a depth belongs to one value.
one-depth : (m u v : Nat) → u ≤ m → v ≤ m → (m - u) ≡ (m - v) → u ≡ v
one-depth m       zero    zero    _ _ _ = refl
one-depth zero    (suc u) v       h _ _ = ⊥-elim h
one-depth zero    zero    (suc v) _ h _ = ⊥-elim h
one-depth (suc m) (suc u) (suc v) h k e = cong suc (one-depth m u v h k e)
one-depth (suc m) zero    (suc v) _ _ e = ⊥-elim (too-far (suc m) (m - v) (less m v) (sym e))
  where
  less : (m v : Nat) → (m - v) ≤ m
  less m       zero    = ≤-self m
  less zero    (suc v) = tt
  less (suc m) (suc v) = ≤-suc (m - v) m (less m v)
one-depth (suc m) (suc u) zero    h k e = sym (one-depth (suc m) zero (suc u) k h (sym e))

private
  step : Nat → (Nat → Maybe Bool) → Maybe Bool → Draw
  step m h (just false) = fixed (suc m)
  step m h (just true)  = left-of h m
  step m h nothing      = ask (suc m) (left-of h m)

  is-step : (h : Nat → Maybe Bool) (m : Nat) → left-of h (suc m) ≡ step m h (h (suc m))
  is-step h m with h (suc m)
  ... | just false = refl
  ... | just true  = refl
  ... | nothing    = refl

  with-steps : (v m : Nat) (f g : Nat → Maybe Bool) → drop v (step m f (f (suc m))) ≡ just (step m g (g (suc m))) → drop v (left-of f (suc m)) ≡ just (left-of g (suc m))
  with-steps v m f g e = trans (cong (drop v) (is-step f m)) (trans e (cong just (sym (is-step g m))))

  not-same : (u v : Nat) → suc v ≤ u → (u == v) ≡ false
  not-same (suc u) zero    h = refl
  not-same (suc u) (suc v) h = not-same u v h

  not-same′ : (u v : Nat) → suc u ≤ v → (u == v) ≡ false
  not-same′ zero    (suc v) h = refl
  not-same′ (suc u) (suc v) h = not-same′ u v h

  itself : (v : Nat) → (v == v) ≡ true
  itself zero    = refl
  itself (suc v) = itself v

-- A draw below v has no v.
drop-above : (v n : Nat) → suc n ≤ v → (d : Draw) → Offers (_≤ n) d → drop v d ≡ just d
drop-above v n h (fixed u) p       = cong (λ b → keep-first (not b) u nothing) (not-same′ u v (≤-trans (suc u) (suc n) v p h))
drop-above v n h (ask u d) (p , r) = trans (cong (λ b → keep-first (not b) u (drop v d)) (not-same′ u v (≤-trans (suc u) (suc n) v p h)))
  (cong (with-first u) (drop-above v n h d r))

-- `g` says no at v and agrees with `f` elsewhere, and `f` doesn't say yes at v.
no-says : (f g : Nat → Maybe Bool) (v m : Nat) → 1 ≤ v → v ≤ m → g v ≡ just true → (f v ≡ just false → ⊥)
        → ((u : Nat) → suc u ≤ m → (suc u ≡ v → ⊥) → f (suc u) ≡ g (suc u)) → drop v (left-of f m) ≡ just (left-of g m)
no-says f g (suc v) zero    _ h _  _ _     = ⊥-elim h
no-says f g v       (suc m) p h gv n alike with suc m ≟ v
... | yes refl = with-steps (suc m) m f g (by (f (suc m)) (g (suc m)) n gv)
  where
  -- The numbers below v are left alone.
  rest : left-of f m ≡ left-of g m
  rest = left≡ f g m λ u u< → alike u (≤-trans u (suc u) m (≤-suc u u (≤-self u)) u<) λ e → too-far (suc m) (suc u) u< e
  gone : drop (suc m) (left-of f m) ≡ just (left-of g m)
  gone = trans (drop-above (suc m) m (≤-self m) (left-of f m) (offered f m m (≤-self m))) (cong just rest)
  by : (a b : Maybe Bool) → (a ≡ just false → ⊥) → b ≡ just true → drop (suc m) (step m f a) ≡ just (step m g b)
  by (just false) _ n _    = ⊥-elim (n refl)
  by (just true)  _ _ refl = gone
  by nothing      _ _ refl = trans (cong (λ b → keep-first (not b) (suc m) (drop (suc m) (left-of f m))) (itself m)) gone
... | no d = with-steps v m f g (by (f (suc m)) (g (suc m)) (alike m (≤-self m) d))
  where
  below : (u v : Nat) → v ≤ suc u → (suc u ≡ v → ⊥) → v ≤ u
  below u       zero          h d = tt
  below zero    (suc zero)    h d = ⊥-elim (d refl)
  below zero    (suc (suc v)) h d = h
  below (suc u) (suc v)       h d = below u v h λ e → d (cong suc e)
  rest : drop v (left-of f m) ≡ just (left-of g m)
  rest = no-says f g v m p (below m v h d) gv n λ u u< → alike u (≤-trans u (suc u) m (≤-suc u u (≤-self u)) u<)
  there : (suc m == v) ≡ false
  there = not-same (suc m) v (below m v h d)
  by : (a b : Maybe Bool) → a ≡ b → drop v (step m f a) ≡ just (step m g b)
  by (just false) _ refl = cong (λ b → keep-first (not b) (suc m) nothing) there
  by (just true)  _ refl = rest
  by nothing      _ refl = trans (cong (λ b → keep-first (not b) (suc m) (drop v (left-of f m))) there) (cong (with-first (suc m)) rest)
