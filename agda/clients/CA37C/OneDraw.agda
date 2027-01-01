{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37C: new answers to ONE draw, however many. If together they take v out of the draw in every
-- branch that is left, then one of them could do it alone, or a single other answer. So a second answer to
-- the same draw is never needed, whether it agrees with the first one or not.
module CA37C.OneDraw where

open import Agda.Builtin.Nat using (_-_)
open import Kics.Base
open import Kics.Bag
open import CA31A.Stock using (Answer) renaming (yes to says-yes; no to says-no)
open import CA33B.Draws using (Draw; fixed; ask)
open import CA33Q.Names using (as-bool)
open import CA35C.Asked
open import CA36C.Kept
open import CA36C.Presets
open import CA37C.Depths

-- The answers q go in front of the old ones, where they count first. The first of two answers to the same
-- question counts.
Together : Answers → Which → Nat → Answers → Nat → Set
Together l w v q b = In-all (λ m → drop v (left-by l w m) ≡ just (left-by (q ++ l) w m)) l b w

left-is : (l : Answers) (w : Which) (m : Nat) → left-by l w m ≡ leaves (answer-to l w) m
left-is l w m = leaves-is (answer-to l w) m

-- One new answer is one change by depth.
is-put : (l : Answers) (w : Which) (k : Nat) (a : Answer) (j : Nat) → answer-to (((w , k) , a) ∷ l) w j ≡ put k a (answer-to l w) j
is-put l w k a j = by (same-draw w w) (j ≟ k)
  where
  f = answer-to l w
  hit : (f : By-depth) (k : Nat) → put k a f k ≡ just (as-bool a)
  hit f zero    = refl
  hit f (suc k) = hit (λ j → f (suc j)) k
  miss : (f : By-depth) (k j : Nat) → (j ≡ k → ⊥) → put k a f j ≡ f j
  miss f zero    zero    n = ⊥-elim (n refl)
  miss f zero    (suc j) n = refl
  miss f (suc k) zero    n = refl
  miss f (suc k) (suc j) n = miss (λ j → f (suc j)) k j λ e → n (cong suc e)
  by : (p : Dec (w ≡ w)) (q : Dec (j ≡ k)) → if-both p q (just (as-bool a)) (f j) ≡ put k a f j
  by (yes _) (yes e) = sym (trans (cong (put k a f) e) (hit f k))
  by (yes _) (no n)  = sym (miss f k j n)
  by (no n)  _       = ⊥-elim (n refl)

------------------------------------------------------------------------
-- Branches

private
  pick-one : {P Q : Nat → Set} (d : Draw) → Offers P d → Some Q d → Σ Nat λ m → P m × Q m
  pick-one (fixed u) p       q       = u , p , q
  pick-one (ask u d) (p , _) (inl q) = u , p , q
  pick-one (ask u d) (_ , r) (inr q) = pick-one d r q

  pick : {P Q : Nat → Set} (l : Answers) (b : Nat) (w : Which) → In-all P l b w → In-some Q l b w → Σ Nat λ m → P m × Q m
  pick l b first  p q = b , p , q
  pick l b second p q = pick-one (left-by l first b) p q
  pick l b third  p q = let x , p′ , q′ = pick-one (left-by l first b) p q in pick-one (left-by l second x) p′ q′

offers≡ : {P Q : Nat → Set} → ((m : Nat) → P m → Q m) → (d : Draw) → Offers P d → Offers Q d
offers≡ h (fixed u) p       = h u p
offers≡ h (ask u d) (p , r) = h u p , offers≡ h d r

in-every : {P Q : Nat → Set} → ((m : Nat) → P m → Q m) → (l : Answers) (b : Nat) (w : Which) → In-all P l b w → In-all Q l b w
in-every h l b first  p = h b p
in-every h l b second p = offers≡ h (left-by l first b) p
in-every h l b third  p = offers≡ (λ x → offers≡ h (left-by l second x)) (left-by l first b) p

------------------------------------------------------------------------
-- The theorem

one-is-enough : (l : Answers) (w : Which) (v b : Nat) (q : Answers) → Together l w v q b → Σ (Nat × Answer) (Expresses l w v b)
one-is-enough l w v b q h = by (all-branches (λ m → either (same-maybe? (drop v (left-by l w m)) (just (left-by l w m)))) l b w)
  where
  f g : By-depth
  f = answer-to l w
  g = answer-to (q ++ l) w
  good : (m : Nat) → drop v (left-by l w m) ≡ just (left-by (q ++ l) w m) → Good f g v m
  good m e = trans (cong (drop v) (sym (left-is l w m))) (trans e (cong just (left-is (q ++ l) w m)))
  by : In-all (Vacuous l w v) l b w ⊎ In-some (λ m → Vacuous l w v m → ⊥) l b w → Σ (Nat × Answer) (Expresses l w v b)
  -- v is nowhere
  by (inl n) = (b , says-no) , vacuous l b w v n says-no
  -- A branch with v settles which answer it is.
  by (inr s) = let m , e , n = pick l b w h s in
    use (single f g v m (λ p → n (trans (cong (drop v) (left-is l w m)) (trans p (cong just (sym (left-is l w m)))))) (good m e))
    where
    use : Single-for f g v → Σ (Nat × Answer) (Expresses l w v b)
    use ((k , a) , t) = (k , a) , in-every (λ m e → trans (cong (drop v) (left-is l w m)) (trans (t m (good m e)) (cong just (sym (trans (left-is (((w , k) , a) ∷ l) w m) (leaves≡ _ _ m (is-put l w k a))))))) l b w h

-- Two answers to the same question: the first one counts, so they are one answer.
first-counts : (l : Answers) (w : Which) (k : Nat) (a c : Answer) (w′ : Which) (j : Nat) → answer-to (((w , k) , a) ∷ ((w , k) , c) ∷ l) w′ j ≡ answer-to (((w , k) , a) ∷ l) w′ j
first-counts l w k a c w′ j = by (same-draw w′ w) (j ≟ k)
  where
  by : {P Q : Set} (p : Dec P) (q : Dec Q) {x y z : Maybe Bool} → if-both p q x (if-both p q y z) ≡ if-both p q x z
  by (yes _) (yes _) = refl
  by (yes _) (no _)  = refl
  by (no _)  _       = refl
