{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38C: one draw. If new answers take a shape out of it in some branches, then at most one answer does the same there. For one number that is
-- CA37C's theorem. For the numbers under a bound the one answer is "yes" at the depth where the new answers say their first yes.
module CA38C.OneDraw where

open import Agda.Builtin.Nat using (_==_; _<_)
open import Kics.Base
open import Kics.Bag hiding (one; keep)
open import Kics.Runtime using (_≤_)
open import CA11H.Direct using (when)
open import CA31A.Stock using (Answer) renaming (yes to says-yes; no to says-no)
open import CA33B.Draws using (Draw; fixed; ask)
open import CA35B.Depths using (not; later)
open import CA35B.Rows using (nums; sift)
open import CA35C.Asked using (Offers)
open import CA36C.Kept using (drop)
open import CA36C.Presets using (values; drop-values)
open import CA37C.Depths
open import CA38C.Shapes
open import CA38C.Stage

-- `d′` has the numbers of `d` without the shape, in their order.
Taken : Shape → Draw → Draw → Set
Taken S d d′ = nums d′ ≡ sift (λ u → not (hit S u)) (nums d)

with-one : Maybe (Nat × Answer) → By-depth → By-depth
with-one nothing        f = f
with-one (just (k , a)) f = put k a f

private
  absurd : {A : Set} → true ≡ false → A
  absurd ()

  ∷-tail : {x y : Nat} {xs ys : List Nat} → (x ∷ xs) ≡ (y ∷ ys) → xs ≡ ys
  ∷-tail e = cong (λ { [] → [] ; (_ ∷ xs) → xs }) e

  ∷-head : {x y : Nat} {xs ys : List Nat} → (x ∷ xs) ≡ (y ∷ ys) → x ≡ y
  ∷-head {x} e = cong (λ { [] → x ; (x ∷ _) → x }) e

  some-nums : (d : Draw) → nums d ≡ [] → ⊥
  some-nums (fixed _) ()
  some-nums (ask _ _) ()

-- The numbers determine the draw.
same-draws : (d e : Draw) → nums d ≡ nums e → d ≡ e
same-draws (fixed u) (fixed v) h = cong fixed (∷-head h)
same-draws (fixed u) (ask v e) h = ⊥-elim (some-nums e (sym (∷-tail h)))
same-draws (ask u d) (fixed v) h = ⊥-elim (some-nums d (∷-tail h))
same-draws (ask u d) (ask v e) h = trans (cong (λ u → ask u d) (∷-head h)) (cong (ask v) (same-draws d e (∷-tail h)))

private
  of-values : (r : Maybe Draw) (d : Draw) → values r ≡ nums d → r ≡ just d
  of-values nothing  d h = ⊥-elim (some-nums d (sym h))
  of-values (just e) d h = cong just (same-draws e d h)

  as-drop : (v : Nat) (d d′ : Draw) → Taken (one v) d d′ → drop v d ≡ just d′
  as-drop v d d′ h = of-values (drop v d) d′ (trans (drop-values v d) (sym h))

  just≡ : {d e : Draw} → _≡_ {A = Maybe Draw} (just d) (just e) → d ≡ e
  just≡ {d} e = cong (λ { nothing → d ; (just e) → e }) e

  same? : (d e : Draw) → (d ≡ e) ⊎ (d ≡ e → ⊥)
  same? (fixed u) (fixed v) = by (u ≟ v)
    where
    by : Dec (u ≡ v) → (fixed u ≡ fixed v) ⊎ (fixed u ≡ fixed v → ⊥)
    by (yes e) = inl (cong fixed e)
    by (no n)  = inr λ e → n (cong (λ { (fixed u) → u ; (ask u _) → u }) e)
  same? (fixed u) (ask v e) = inr λ ()
  same? (ask u d) (fixed v) = inr λ ()
  same? (ask u d) (ask v e) = by (u ≟ v) (same? d e)
    where
    by : Dec (u ≡ v) → (d ≡ e) ⊎ (d ≡ e → ⊥) → (ask u d ≡ ask v e) ⊎ (ask u d ≡ ask v e → ⊥)
    by (yes p) (inl q) = inl (trans (cong (λ u → ask u d) p) (cong (ask v) q))
    by (no n)  _       = inr λ e → n (cong (λ { (fixed u) → u ; (ask u _) → u }) e)
    by (yes _) (inr n) = inr λ e → n (cong (λ { (fixed u) → fixed u ; (ask _ d) → d }) e)

module _ (f g : By-depth) where

  Right : Maybe (Nat × Answer) → Nat → Set
  Right p m = leaves (with-one p f) m ≡ leaves g m

  Good-at : Shape → Nat → Set
  Good-at S m = Taken S (leaves f m) (leaves g m)

  private
    dropped : (v m : Nat) → Good-at (one v) m → Good f g v m
    dropped v m q = as-drop v (leaves f m) (leaves g m) q

------------------------------------------------------------------------
-- 1. One number

  one-number : (v : Nat) (ms : List Nat) → Every (Good-at (one v)) ms → Σ (Maybe (Nat × Answer)) λ p → Every (Right p) ms
  one-number v ms h = by (changed ms h)
    where
    -- Either nothing changes, or there is a branch where something does.
    changed : (ms : List Nat) → Every (Good-at (one v)) ms → Every (Right nothing) ms ⊎ Σ Nat λ m → Good-at (one v) m × (leaves f m ≡ leaves g m → ⊥)
    changed []       _       = inl tt
    changed (m ∷ ms) (q , r) = on (same? (leaves f m) (leaves g m)) (changed ms r)
      where
      on : _ → _ → _
      on (inr n) _       = inr (m , q , n)
      on (inl e) (inl k) = inl (e , k)
      on (inl _) (inr s) = inr s
    by : Every (Right nothing) ms ⊎ (Σ Nat λ m → Good-at (one v) m × (leaves f m ≡ leaves g m → ⊥)) → Σ (Maybe (Nat × Answer)) λ p → Every (Right p) ms
    by (inl k)           = nothing , k
    by (inr (m , q , n)) = use (single f g v m (λ e → n (just≡ (trans (sym e) (dropped v m q)))) (dropped v m q))
      where
      use : Single-for f g v → _
      use (p , s) = just p , every (λ m q → sym (just≡ (trans (sym (dropped v m q)) (s m (dropped v m q))))) ms h

------------------------------------------------------------------------
-- 2. All numbers under a bound

private
  -- What a top that isn't v keeps or loses
  keeps-all : (i k : Nat) (d : Draw) → Offers (_≤ i) d → (suc i < k) ≡ true → sift (λ u → not (u < k)) (nums d) ≡ []
  keeps-all i k (fixed u) h       e = cong (λ c → when (not c) (u ∷ []) ++ []) (lower u i k h e)
    where
    lower : (u i k : Nat) → u ≤ i → (suc i < k) ≡ true → (u < k) ≡ true
    lower u       i       zero    h ()
    lower zero    i       (suc k) h e = refl
    lower (suc u) zero    (suc k) h e = ⊥-elim h
    lower (suc u) (suc i) (suc k) h e = lower u i k h e
  keeps-all i k (ask u d) (h , r) e = trans (cong (_++ sift (λ u → not (u < k)) (nums d)) (cong-when (keeps-all i k (fixed u) h e))) (keeps-all i k d r e)
    where
    cong-when : (when (not (u < k)) (u ∷ []) ++ []) ≡ [] → when (not (u < k)) (u ∷ []) ≡ []
    cong-when = by (not (u < k))
      where
      by : (c : Bool) → (when c (u ∷ []) ++ []) ≡ [] → when c (u ∷ []) ≡ []
      by true  ()
      by false _ = refl

  sifted-low : (i : Nat) (p : Nat → Bool) (xs : List Nat) → Every (_≤ i) xs → Every (_≤ i) (sift p xs)
  sifted-low i p []       _       = tt
  sifted-low i p (x ∷ xs) (h , r) = every-++ (when (p x) (x ∷ [])) (by (p x)) (sifted-low i p xs r)
    where
    by : (c : Bool) → Every (_≤ i) (when c (x ∷ []))
    by true  = h , tt
    by false = tt

  high : (n : Nat) → suc n ≤ n → ⊥
  high (suc n) h = high n h

  low-nums : (f : By-depth) (i : Nat) → Every (_≤ i) (nums (leaves f i))
  low-nums f i = offered-all (leaves f i) (low f i)

-- The depth of g's first yes before m, if it has one
first-step : Maybe Bool → Maybe Nat → Maybe Nat
first-step (just false) _        = just 0
first-step _            (just e) = just (suc e)
first-step _            nothing  = nothing

first-yes : By-depth → Nat → Maybe Nat
first-yes g zero    = nothing
first-yes g (suc m) = first-step (g 0) (first-yes (later g) m)

-- `e` is the depth of g's first yes.
Is-first : By-depth → Nat → Set
Is-first g zero    = g 0 ≡ just false
Is-first g (suc e) = (g 0 ≡ just false → ⊥) × Is-first (later g) e

private
  Found : By-depth → Maybe Nat → Nat → Set
  Found g (just e) m = Is-first g e
  Found g nothing  m = Every (λ u → suc zero ≤ u) (nums (leaves g m)) → ⊥       -- then g offers 0

  first-found : (g : By-depth) (m : Nat) → Found g (first-yes g m) m
  first-found g zero    = λ { (() , _) }
  first-found g (suc m) = by (g 0) refl (first-yes (later g) m) (first-found (later g) m)
    where
    Positive : Draw → Set
    Positive d = Every (λ u → suc zero ≤ u) (nums d)
    by : (c : Maybe Bool) → g 0 ≡ c → (r : Maybe Nat) → Found (later g) r m → Found g (first-step c r) (suc m)
    by (just false) q _        _ = q
    by (just true)  q (just e) h = (λ q′ → bad (trans (sym q) q′)) , h
      where
      bad : _≡_ {A = Maybe Bool} (just true) (just false) → ⊥
      bad ()
    by nothing      q (just e) h = (λ q′ → bad (trans (sym q) q′)) , h
      where
      bad : _≡_ {A = Maybe Bool} nothing (just false) → ⊥
      bad ()
    by (just true)  q nothing  h = λ r → h (subst (λ c → Positive (at-top c m (leaves (later g) m))) q r)
    by nothing      q nothing  h = λ r → h (snd (subst (λ c → Positive (at-top c m (leaves (later g) m))) q r))

-- Where g takes away exactly the numbers under k, and so 0, it leaves what f and a yes at that depth leave.
under-one : (f g : By-depth) (k e m : Nat) → Is-first g e → Good-at f g (under (suc k)) m → Right f g (just (e , says-yes)) m
under-one f g k e zero q h = ⊥-elim (bad h)
  where
  bad : (0 ∷ []) ≡ [] → ⊥
  bad ()
under-one f g k zero    (suc i) q h = sym (cong (λ c → at-top c i (leaves (later g) i)) q)
under-one f g k (suc e) (suc i) (n , q) h = by (f 0) refl (g 0) refl
  where
  F G : Draw
  F = leaves (later f) i
  G = leaves (later g) i
  keep : Nat → Bool
  keep u = not (u < suc k)
  Goal : Maybe Bool → Maybe Bool → Set
  Goal a c = at-top a i (leaves (put e says-yes (later f)) i) ≡ at-top c i G
  below : nums G ≡ sift keep (nums F) → leaves (put e says-yes (later f)) i ≡ G
  below = under-one (later f) (later g) k e i q
  too-high : {xs : List Nat} → (suc i ∷ xs) ≡ sift keep (nums F) → ⊥
  too-high p = high i (fst (subst (Every (_≤ i)) (sym p) (sifted-low i keep (nums F) (low-nums (later f) i))))

  at : (a c : Maybe Bool) → f 0 ≡ a → g 0 ≡ c → nums (at-top c i G) ≡ sift keep (nums (at-top a i F))
  at a c e d = trans (cong (λ c → nums (at-top c i G)) (sym d)) (trans h (cong (λ a → sift keep (nums (at-top a i F))) e))

  cases : (a c : Maybe Bool) → (c ≡ just false → ⊥) → nums (at-top c i G) ≡ sift keep (nums (at-top a i F)) → Goal a c
  cases a            (just false) n p = ⊥-elim (n refl)
  cases (just false) (just true)  n p = ⊥-elim (by (keep (suc i)) p)
    where
    by : (b : Bool) → nums G ≡ (when b (suc i ∷ []) ++ []) → ⊥
    by true  p = high i (fst (subst (Every (_≤ i)) p (low-nums (later g) i)))
    by false p = some-nums G p
  cases (just false) nothing      n p = ⊥-elim (by (keep (suc i)) p)
    where
    by : (b : Bool) → (suc i ∷ nums G) ≡ (when b (suc i ∷ []) ++ []) → ⊥
    by true  p = some-nums G (∷-tail p)
    by false ()
  cases (just true)  (just true)  n p = below p
  cases (just true)  nothing      n p = ⊥-elim (too-high p)
  cases nothing      (just true)  n p = ⊥-elim (by (suc i < suc k) refl p)
    where
    by : (b : Bool) → (suc i < suc k) ≡ b → nums G ≡ (when (not b) (suc i ∷ []) ++ sift keep (nums F)) → ⊥
    by true  e p = some-nums G (trans p (keeps-all i (suc k) F (low (later f) i) e))
    by false e p = high i (fst (subst (Every (_≤ i)) p (low-nums (later g) i)))
  cases nothing      nothing      n p = by (keep (suc i)) p
    where
    by : (b : Bool) → (suc i ∷ nums G) ≡ (when b (suc i ∷ []) ++ sift keep (nums F)) → Goal nothing nothing
    by true  p = cong (ask (suc i)) (below (∷-tail p))
    by false p = ⊥-elim (too-high p)

  by : (a : Maybe Bool) → f 0 ≡ a → (c : Maybe Bool) → g 0 ≡ c → leaves (put (suc e) says-yes f) (suc i) ≡ leaves g (suc i)
  by a p c d = trans (cong (λ a → at-top a i (leaves (put e says-yes (later f)) i)) p)
    (trans (cases a c (λ x → n (trans d x)) (at a c p d)) (sym (cong (λ c → at-top c i G) d)))

private
  -- Nothing goes.
  all-kept : (xs : List Nat) → sift (λ u → true) xs ≡ xs
  all-kept []       = refl
  all-kept (x ∷ xs) = cong (x ∷_) (all-kept xs)

  positive : (k : Nat) (xs : List Nat) → Every (λ u → suc zero ≤ u) (sift (λ u → not (u < suc k)) xs)
  positive k []           = tt
  positive k (zero ∷ xs)  = positive k xs
  positive k (suc x ∷ xs) = every-++ (when (not (suc x < suc k)) (suc x ∷ [])) (by (not (suc x < suc k))) (positive k xs)
    where
    by : (c : Bool) → Every (λ u → suc zero ≤ u) (when c (suc x ∷ []))
    by true  = tt , tt
    by false = tt

-- At most one answer, whatever the shape, and none if nothing has to go
one-answer : (f g : By-depth) (S : Shape) (ms : List Nat) → Every (Good-at f g S) ms → Σ (Maybe (Nat × Answer)) λ p → Every (Right f g p) ms
one-answer f g (one v)         ms       h = one-number f g v ms h
one-answer f g (under zero)    ms       h = nothing , every (λ m q → same-draws _ _ (sym (trans q (all-kept (nums (leaves f m)))))) ms h
one-answer f g (under (suc k)) []       h = nothing , tt
one-answer f g (under (suc k)) (m ∷ ms) h = by (first-yes g m) (first-found g m)
  where
  by : (r : Maybe Nat) → Found g r m → Σ (Maybe (Nat × Answer)) λ p → Every (Right f g p) (m ∷ ms)
  by (just e) q = just (e , says-yes) , every (λ m → under-one f g k e m q) (m ∷ ms) h
  by nothing  n = ⊥-elim (n (subst (Every (λ u → suc zero ≤ u)) (sym (fst h)) (positive k (nums (leaves f m)))))

none-needed : (f g : By-depth) (S : Shape) (ms : List Nat) (h : Every (Good-at f g S) ms) → S ≡ under 0 → fst (one-answer f g S ms h) ≡ nothing
none-needed f g S ms h refl = refl

-- If nothing goes, the draw stays as it is.
untouched : (d d′ : Draw) → Taken (under 0) d d′ → d ≡ d′
untouched d d′ q = same-draws d d′ (sym (trans q (all-kept (nums d))))
