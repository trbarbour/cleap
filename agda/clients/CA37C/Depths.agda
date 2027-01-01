{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37C: answers by depth, and what they leave of a draw, by recursion on its bound. Take any new
-- answers `g` that say "it isn't v" in a branch where v is offered. Then ONE answer in place of an old one
-- says it there, and in every other branch where `g` says it.
module CA37C.Depths where

open import Agda.Builtin.Nat using (_-_; _==_)
open import Kics.Base
open import Kics.Bag
open import Kics.Runtime using (_≤_)
open import CA31A.Stock using (Answer) renaming (yes to says-yes; no to says-no)
open import CA33B.Draws using (Draw; fixed; ask)
open import CA33Q.Names using (as-bool; left-of)
open import CA35B.Depths using (not; later)
open import CA35C.Asked using (Offers)
open import CA36C.Kept

By-depth : Set
By-depth = Nat → Maybe Bool

-- What is left at the top of a draw up to suc m, with `r` below it
at-top : Maybe Bool → Nat → Draw → Draw
at-top (just false) m r = fixed (suc m)
at-top (just true)  m r = r
at-top nothing      m r = ask (suc m) r

leaves : By-depth → Nat → Draw
leaves f zero    = fixed 0
leaves f (suc m) = at-top (f 0) m (leaves (later f) m)

-- It's CA33Q's, with the depth in place of the number.
leaves-is : (f : By-depth) (m : Nat) → left-of (λ v → f (m - v)) m ≡ leaves f m
leaves-is f zero    = refl
leaves-is f (suc m) = trans (top (λ v → f (suc m - v)) (cong f (none m))) (cong (at-top (f 0) m)
  (trans (left≡ _ _ m λ v v< → cong f (one-more m (suc v) v<)) (leaves-is (later f) m)))
  where
  none : (m : Nat) → (m - m) ≡ 0
  none zero    = refl
  none (suc m) = none m
  one-more : (m v : Nat) → v ≤ m → (suc m - v) ≡ suc (m - v)
  one-more m       zero    p = refl
  one-more (suc m) (suc v) p = one-more m v p
  top : (h : Nat → Maybe Bool) {a : Maybe Bool} → h (suc m) ≡ a → left-of h (suc m) ≡ at-top a m (left-of h m)
  top h e with h (suc m)
  top h refl | just false = refl
  top h refl | just true  = refl
  top h refl | nothing    = refl

-- One answer in place of the old one
put : Nat → Answer → By-depth → By-depth
put zero    a f zero    = just (as-bool a)
put zero    a f (suc j) = f (suc j)
put (suc k) a f zero    = f 0
put (suc k) a f (suc j) = put k a (later f) j

leaves≡ : (f g : By-depth) (m : Nat) → ((j : Nat) → f j ≡ g j) → leaves f m ≡ leaves g m
leaves≡ f g zero    h = refl
leaves≡ f g (suc m) h = trans (cong (λ a → at-top a m (leaves (later f) m)) (h 0)) (cong (at-top (g 0) m) (leaves≡ (later f) (later g) m λ j → h (suc j)))

------------------------------------------------------------------------
-- Numbers

private
  low : (f : By-depth) (m : Nat) → Offers (_≤ m) (leaves f m)
  low f m = subst (Offers (_≤ m)) (leaves-is f m) (offered _ m m (≤-self m))

  just≡ : {d e : Draw} → _≡_ {A = Maybe Draw} (just d) (just e) → d ≡ e
  just≡ {d} e = cong (λ { nothing → d ; (just e) → e }) e

  low-first : (n u : Nat) (r : Maybe Draw) {e : Draw} → u ≤ n → ({e : Draw} → r ≡ just e → Offers (_≤ n) e) → with-first u r ≡ just e → Offers (_≤ n) e
  low-first n u nothing  h k q = subst (Offers (_≤ n)) (just≡ q) h
  low-first n u (just d) h k q = subst (Offers (_≤ n)) (just≡ q) (h , k refl)

  low-drop : (n v : Nat) (d : Draw) {e : Draw} → Offers (_≤ n) d → drop v d ≡ just e → Offers (_≤ n) e
  low-drop n v (fixed u) h q = by (not (u == v)) q
    where
    by : (b : Bool) → keep-first b u nothing ≡ just _ → _
    by true  q = low-first n u nothing h (λ ()) q
    by false ()
  low-drop n v (ask u d) (h , k) q = by (not (u == v)) q
    where
    by : (b : Bool) → keep-first b u (drop v d) ≡ just _ → _
    by true  q = low-first n u (drop v d) h (low-drop n v d k) q
    by false q = low-drop n v d k q

  high : (n : Nat) → suc n ≤ n → ⊥
  high (suc n) h = high n h

  same : {m n : Nat} → (m == n) ≡ true → m ≡ n
  same {zero}  {zero}  e = refl
  same {suc m} {suc n} e = cong suc (same e)
  same {zero}  {suc n} ()
  same {suc m} {zero}  ()

  above : (m : Nat) (d : Draw) → Offers (_≤ m) d → drop (suc m) d ≡ just d
  above m d h = drop-above (suc m) m (≤-self m) d h

------------------------------------------------------------------------
-- The lemma

Good : By-depth → By-depth → Nat → Nat → Set
Good f g v m = drop v (leaves f m) ≡ just (leaves g m)

-- One answer that is as good as `g` in every branch
Single-for : By-depth → By-depth → Nat → Set
Single-for f g v = Σ (Nat × Answer) λ { (k , a) → (m : Nat) → Good f g v m → Good f (put k a f) v m }

private
  -- What is left below the top, for the three cases of the old answer there
  module Step (f g : By-depth) (v : Nat) where
    F G : Nat → Draw
    F = leaves (later f)
    G = leaves (later g)

    Good′ : Maybe Bool → Maybe Bool → Nat → Set
    Good′ a c m = drop v (at-top a m (F m)) ≡ just (at-top c m (G m))

    -- Where the top was open: is it v?
    open-top : (m : Nat) → Maybe Draw
    open-top m = keep-first (not (suc m == v)) (suc m) (drop v (F m))

    -- "No" at the top
    out : (c : Maybe Bool) → c ≡ just true → (m : Nat) → Good′ nothing c m → Good′ nothing (just true) m → drop v (at-top nothing m (F m)) ≡ just (F m)
    out c _ m _ q = by (suc m == v) refl
      where
      by : (b : Bool) → (suc m == v) ≡ b → keep-first (not (suc m == v)) (suc m) (drop v (F m)) ≡ just (F m)
      by true  e = trans (cong (λ b → keep-first (not b) (suc m) (drop v (F m))) e) (subst (λ v → drop v (F m) ≡ just (F m)) (same e) (above m (F m) (low (later f) m)))
      by false e = ⊥-elim (first-stays (drop v (F m)) (trans (sym (cong (λ b → keep-first (not b) (suc m) (drop v (F m))) e)) q))
        where
        first-stays : (r : Maybe Draw) → with-first (suc m) r ≡ just (G m) → ⊥
        first-stays nothing  q = high m (subst (Offers (_≤ m)) (sym (just≡ q)) (low (later g) m))
        first-stays (just d) q = high m (fst (subst (Offers (_≤ m)) (sym (just≡ q)) (low (later g) m)))

    -- The top stays open, and the rest is below.
    below : (m : Nat) → Good′ nothing nothing m → drop v (F m) ≡ just (G m)
    below m q = by (suc m == v) q
      where
      by : (b : Bool) → keep-first (not b) (suc m) (drop v (F m)) ≡ just (ask (suc m) (G m)) → drop v (F m) ≡ just (G m)
      by true  q = ⊥-elim (high m (fst (low-drop m v (F m) (low (later f) m) q)))
      by false q = rest (drop v (F m)) q
        where
        rest : (r : Maybe Draw) → with-first (suc m) r ≡ just (ask (suc m) (G m)) → r ≡ just (G m)
        rest nothing  q = ⊥-elim (short (just≡ q))
          where
          short : fixed (suc m) ≡ ask (suc m) (G m) → ⊥
          short ()
        rest (just d) q = cong (λ { (ask _ d) → just d ; (fixed _) → nothing }) (just≡ q)

    -- And back, where the top isn't v
    under : (m : Nat) (d : Draw) → Good′ nothing nothing m → drop v (F m) ≡ just d → drop v (at-top nothing m (F m)) ≡ just (ask (suc m) d)
    under m d q e = trans q (cong (λ d → just (ask (suc m) d)) (just≡ (trans (sym (below m q)) e)))

    -- If the top was "no", nothing is above the rest.
    through : (c : Maybe Bool) (m : Nat) → Good′ (just true) c m → c ≡ just true
    through (just true)  m q = refl
    through (just false) m q = ⊥-elim (high m (low-drop m v (F m) (low (later f) m) q))
    through nothing      m q = ⊥-elim (high m (fst (low-drop m v (F m) (low (later f) m) q)))

single : (f g : By-depth) (v m : Nat) → (drop v (leaves f m) ≡ just (leaves f m) → ⊥) → Good f g v m → Single-for f g v
single f g v zero    n q = ⊥-elim (n q)
single f g v (suc m) n q = by (f 0) refl (g 0) refl n q
  where
  open Step f g v
  f₀ : {a : Maybe Bool} → f 0 ≡ a → (i : Nat) → leaves f (suc i) ≡ at-top a i (F i)
  f₀ e i = cong (λ a → at-top a i (F i)) e
  g₀ : {c : Maybe Bool} → g 0 ≡ c → (i : Nat) → leaves g (suc i) ≡ at-top c i (G i)
  g₀ d i = cong (λ c → at-top c i (G i)) d
  good′ : {a c : Maybe Bool} → f 0 ≡ a → g 0 ≡ c → (i : Nat) → Good f g v (suc i) → Good′ a c i
  good′ e d i q = trans (cong (drop v) (sym (f₀ e i))) (trans q (cong just (g₀ d i)))

  -- An answer for what is below the top, moved down by one
  moved : {a : Maybe Bool} → f 0 ≡ a → ((i : Nat) (d : Draw) → Good f g v (suc i) → drop v (F i) ≡ just d → drop v (at-top a i (F i)) ≡ just (at-top a i d))
        → ((i : Nat) → Good f g v (suc i) → drop v (F i) ≡ just (G i)) → Single-for (later f) (later g) v → Single-for f g v
  moved e up down ((k , a) , h) = (suc k , a) , λ
    { zero    q → q
    ; (suc i) q → trans (cong (drop v) (f₀ e i)) (trans (up i _ q (h i (down i q))) (cong just (sym (cong (λ c → at-top c i (leaves (put k a (later f)) i)) e)))) }

  by : (a : Maybe Bool) → f 0 ≡ a → (c : Maybe Bool) → g 0 ≡ c → (drop v (leaves f (suc m)) ≡ just (leaves f (suc m)) → ⊥) → Good f g v (suc m) → Single-for f g v
  by (just false) e c d n q = ⊥-elim (gone (not (suc m == v)) (good′ e d m q) λ p → n (trans (cong (drop v) (f₀ e m)) (trans p (cong just (sym (f₀ e m))))))
    where
    gone : (b : Bool) → keep-first b (suc m) nothing ≡ just (at-top c m (G m)) → (keep-first b (suc m) nothing ≡ just (fixed (suc m)) → ⊥) → ⊥
    gone true  _ n = n refl
    gone false () n
  by (just true) e c d n q = moved e (λ i d _ p → p) (λ i q → good′ e (trans d (through c m (good′ e d m q₀))) i q)
      (single (later f) (later g) v m (λ p → n (trans (cong (drop v) (f₀ e m)) (trans p (cong just (sym (f₀ e m)))))) (good′ e (trans d (through c m (good′ e d m q))) m q))
    where q₀ = q
  by nothing e (just true) d n q = (0 , says-no) , λ
    { zero    q → q
    ; (suc i) q → trans (cong (drop v) (f₀ e i)) (out (just true) refl i (good′ e d i q) (good′ e d i q)) }
  by nothing e (just false) d n q = (0 , says-yes) , λ
    { zero    q → q
    ; (suc i) q → trans q (cong just (g₀ d i)) }
  by nothing e nothing d n q = moved e (λ i d′ q p → under i d′ (good′ e d i q) p) (λ i q → below i (good′ e d i q))
      (single (later f) (later g) v m (λ p → n (trans (cong (drop v) (f₀ e m)) (trans (under m _ (good′ e d m q) p) (cong just (sym (f₀ e m)))))) (below m (good′ e d m q)))
