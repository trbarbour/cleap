{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27S: a step of the state is right, for any two worths above 0. The runs for more fuel
-- lie around those for less, and what is sent makes the new rows from the old ones, part by
-- part. So the state after any number of steps is the one for the sum of the fuels.
module CA27S.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic
open import CA13D.General using (size)
open import CA24G.Price using (price)
open import CA24G.Runs using (backwards)
open import CA26S.Line hiding (first; middle; last; Three)
open import CA26S.Points using (stretch-++; only-one)
open import CA27S.State

++-assoc : {A : Set} (us vs ws : List A) → (us ++ vs) ++ ws ≡ us ++ (vs ++ ws)
++-assoc []       vs ws = refl
++-assoc (u ∷ us) vs ws = cong (u ∷_) (++-assoc us vs ws)

++-nothing : {A : Set} (vs : List A) → vs ++ [] ≡ vs
++-nothing []       = refl
++-nothing (v ∷ vs) = cong (v ∷_) (++-nothing vs)

------------------------------------------------------------------------
-- A run that lies inside another one, and what makes the one from the other

Inside : Span → Span → Set
Inside (span a l) (span a′ l′) = (a′ ≤ a) × (a + l ≤ a′ + l′)

module _ (x y k j : Nat) where

  descending-++ : (a n m : Nat) → descending x y k j a (n + m) ≡ descending x y k j (a + n) m ++ descending x y k j a n
  descending-++ a n zero    = cong (descending x y k j a) (+-zero n)
  descending-++ a n (suc m) = trans (cong (descending x y k j a) (+-suc n m))
    (trans (cong (λ i → point x y k j i ∷ descending x y k j a (n + m)) (sym (+-assoc a n m))) (cong (point x y k j (a + n + m) ∷_) (descending-++ a n m)))

  -- The rows from the other end are the same rows backwards.
  descending-is : (a n : Nat) → descending x y k j a n ≡ backwards (stretch x y k j a n)
  descending-is a zero    = refl
  descending-is a (suc n) = trans (descending-++ a 1 n)
    (cong₂-++ (trans (cong (λ i → descending x y k j i n) (+-comm a 1)) (descending-is (suc a) n)) (cong (λ i → point x y k j i ∷ []) (+-zero a)))
    where
    cong₂-++ : {us us′ vs vs′ : Rows} → us ≡ us′ → vs ≡ vs′ → us ++ vs ≡ us′ ++ vs′
    cong₂-++ {us′ = us′} {vs = vs} p q = trans (cong (_++ vs) p) (cong (us′ ++_) q)

  module _ (a l a′ l′ : Nat) (inside : Inside (span a l) (span a′ l′)) where
    private
      p q : Nat
      p = a - a′
      q = (a′ + l′) - (a + l)

      reaches : a′ + p ≡ a
      reaches = restores a a′ (fst inside)

      whole : p + (l + q) ≡ l′
      whole = +-cancel a′ (trans (sym (+-assoc a′ p (l + q))) (trans (cong (_+ (l + q)) reaches) (trans (sym (+-assoc a l q)) (restores (a′ + l′) (a + l) (snd inside)))))

    ascending-grows : stretch x y k j a′ p ++ (stretch x y k j a l ++ stretch x y k j (a + l) q) ≡ stretch x y k j a′ l′
    ascending-grows = trans (cong (stretch x y k j a′ p ++_) (sym (stretch-++ x y k j a l q)))
      (trans (cong (λ i → stretch x y k j a′ p ++ stretch x y k j i (l + q)) (sym reaches)) (trans (sym (stretch-++ x y k j a′ p (l + q))) (cong (stretch x y k j a′) whole)))

    descending-grows : descending x y k j (a + l) q ++ (descending x y k j a l ++ descending x y k j a′ p) ≡ descending x y k j a′ l′
    descending-grows = trans (sym (++-assoc (descending x y k j (a + l) q) (descending x y k j a l) (descending x y k j a′ p)))
      (trans (cong (_++ descending x y k j a′ p) (sym (descending-++ a l q)))
        (trans (cong (λ i → descending x y k j i (l + q) ++ descending x y k j a′ p) (sym reaches)) (trans (sym (descending-++ a′ p (l + q))) (cong (descending x y k j a′) whole))))

part-grows : (r : Reading) (f : Found) (s s′ : Span) → Inside s s′ → around (sent-for r f (grown s s′)) (rows r f s) ≡ rows r f s′
part-grows up   none              s s′ i = refl
part-grows down none              s s′ i = refl
part-grows up   (found x y k j n) (span a l) (span a′ l′) i = ascending-grows x y k j a l a′ l′ i
part-grows down (found x y k j n) (span a l) (span a′ l′) i = descending-grows x y k j a l a′ l′ i

------------------------------------------------------------------------
-- All three parts

Within : Held → Held → Set
Within (held p q r) (held p′ q′ r′) = Inside p p′ × (Inside q q′ × Inside r r′)

cong₃ : {A B : Set} (f : A → A → A → B) {a a′ b b′ c c′ : A} → a ≡ a′ → b ≡ b′ → c ≡ c′ → f a b c ≡ f a′ b′ c′
cong₃ f refl refl refl = refl

take-right : (r : Reading) (f : Found) (h h′ : Held) → Within h h′ → take (delivery r f h h′) (shown r f h) ≡ shown r f h′
take-right up   f (held p q r) (held p′ q′ r′) (i , j , l) = cong₃ three (part-grows up f p p′ i) (part-grows up f q q′ j) (part-grows up f r r′ l)
take-right down f (held p q r) (held p′ q′ r′) (i , j , l) = cong₃ three (part-grows down f r r′ l) (part-grows down f q q′ j) (part-grows down f p p′ i)

------------------------------------------------------------------------
-- More fuel moves no start up and no end down.

private
  quotient-more : (m n d : Nat) → m ≤ n → quotient m d ≤ quotient n d
  quotient-more m n d l = quotient-greatest n d (quotient m d) (≤-trans (quotient m d * suc d) m n (quotient-fits m d (quotient m d) (≤-refl (quotient m d))) l)

  smaller-mono : (m m′ n n′ : Nat) → m ≤ m′ → n ≤ n′ → smaller m n ≤ smaller m′ n′
  smaller-mono m m′ n n′ p q = let u , v = smaller-fits m n (smaller m n) (≤-refl (smaller m n)) in
    smaller-greatest m′ n′ (smaller m n) (≤-trans (smaller m n) m m′ u p) (≤-trans (smaller m n) n n′ v q)

  -- Taking away from more, and taking away more
  minus-more : (m n b : Nat) → m ≤ n → m - b ≤ n - b
  minus-more m n b l = difference-least m b (n - b) (≤-trans m n (b + (n - b)) l (difference-covers n b (n - b) (≤-refl (n - b))))

  minus-less : (a m n : Nat) → m ≤ n → a - n ≤ a - m
  minus-less a m n l = difference-least a n (a - m) (≤-trans a (m + (a - m)) (n + (a - m)) (difference-covers a m (a - m) (≤-refl (a - m))) (+-mono m n (a - m) (a - m) l (≤-refl (a - m))))

  roundup-more : (m n d : Nat) → m ≤ n → roundup m d ≤ roundup n d
  roundup-more m n d l = roundup-least m d (roundup n d) (≤-trans m n (roundup n d * suc d) l (roundup-covers n d (roundup n d) (≤-refl (roundup n d))))

  test-more : (need have have′ n : Nat) → have ≤ have′ → choose (need ≤ᵇ have) n 0 ≤ choose (need ≤ᵇ have′) n 0
  test-more need have have′ n l = by (need ≤ᵇ have) (tested need have)
    where
    by : (d : Bool) → Means need have d → choose d n 0 ≤ choose (need ≤ᵇ have′) n 0
    by false p = tt
    by true  p = reflexive (sym (cong (λ d → choose d n 0) (test-true need have′ (≤-trans need have have′ p l))))

  one-is : (n : Nat) → smaller 1 (suc n) ≡ 1
  one-is n = only-one (smaller 1 (suc n)) 1 (fst (smaller-fits 1 (suc n) (smaller 1 (suc n)) (≤-refl (smaller 1 (suc n))))) (smaller-greatest 1 (suc n) 1 tt tt)

  -- The same start and no fewer points
  longer : (a l l′ : Nat) → l ≤ l′ → Inside (span a l) (span a l′)
  longer a l l′ p = ≤-refl a , +-mono a a l l′ (≤-refl a) p

  capped : Nat → Nat × Nat → Span
  capped n (a , l) = span (smaller a n) l

  -- A run up to the last point between the ends: start and end after the cap
  end-is : (n r : Nat) → from (capped (suc n) (from-number n r)) + count (capped (suc n) (from-number n r)) ≡ suc n
  end-is n zero    = cong (_+ n) (one-is n)
  end-is n (suc r) = by ((suc r) ≤ᵇ (suc n)) (tested (suc r) (suc n))
    where
    by : (d : Bool) → Means (suc r) (suc n) d → choose d (suc r) (suc n) + (n - r) ≡ suc n
    by true  l = cong suc (restores n r l)
    by false l = trans (cong (suc n +_) (nothing-left n r (≤-trans n (suc n) r (more 1 n) l))) (+-zero (suc n))

  start-more : (n r r′ : Nat) → r′ ≤ r → fst (from-number n r′) ≤ fst (from-number n r)
  start-more n zero    zero     l = tt
  start-more n (suc r) zero     l = tt
  start-more n (suc r) (suc r′) l = l

middle-inside : (w : Which) (need have have′ n : Nat) → have ≤ have′ → Inside (capped (suc n) (inner w need have n)) (capped (suc n) (inner w need have′ n))
middle-inside (rising d)  need have have′ n l = longer (smaller 1 (suc n)) (smaller n q) (smaller n q′) (smaller-mono n n q q′ (≤-refl n) (quotient-more (have - need) (have′ - need) d (minus-more have have′ need l)))
  where
  q q′ : Nat
  q  = quotient (have - need) d
  q′ = quotient (have′ - need) d
middle-inside (falling d) need have have′ n l =
    smaller-mono (fst (from-number n r′)) (fst (from-number n r)) (suc n) (suc n) (start-more n r r′ (roundup-more (need - have′) (need - have) d (minus-less need have have′ l))) (≤-refl (suc n))
  , reflexive (trans (end-is n r) (sym (end-is n r′)))
  where
  r r′ : Nat
  r  = roundup (need - have) d
  r′ = roundup (need - have′) d
middle-inside (level _)   need have have′ n l = longer (smaller 1 (suc n)) (choose (need ≤ᵇ have) n 0) (choose (need ≤ᵇ have′) n 0) (test-more need have have′ n l)

module _ (b c old new : Nat) (l : old ≤ new) where

  private
    end-inside : (a : Nat) (v : Nat × Nat) → Inside (span a (size (one-if (passes b c old v) v))) (span a (size (one-if (passes b c new v) v)))
    end-inside a v = longer a (size (one-if (passes b c old v) v)) (size (one-if (passes b c new v) v)) (by (passes b c old v) (tested (price b c v) old))
      where
      by : (d : Bool) → Means (price b c v) old d → size (one-if d v) ≤ size (one-if (passes b c new v) v)
      by false p = tt
      by true  p = reflexive (sym (cong (λ d → size (one-if d v)) (test-true (price b c v) new (≤-trans (price b c v) old new p l))))

  runs-grow : (f : Found) → Within (holding b c old f) (holding b c new f)
  runs-grow none                    = (tt , tt) , (tt , tt) , (tt , tt)
  runs-grow (found x y k j zero)    = end-inside 0 (point x y k j 0) , (tt , tt) , (tt , tt)
  runs-grow (found x y k j (suc n)) = end-inside 0 (point x y k j 0)
    , middle-inside (slope k j) (2 + (b + c)) (old + (x + y)) (new + (x + y)) n (+-mono old new (x + y) (x + y) l (≤-refl (x + y)))
    , end-inside (suc n) (point x y k j (suc n))

  -- One step, for every prepared line
  step-right : (r : Reading) (f : Found) → take (delivery r f (holding b c old f) (holding b c new f)) (shown r f (holding b c old f)) ≡ shown r f (holding b c new f)
  step-right r f = take-right r f (holding b c old f) (holding b c new f) (runs-grow f)

------------------------------------------------------------------------
-- Any number of steps: the state and the client's rows are those for all of the fuel at once.

both : (r : Reading) (b c fuel : Nat) → Found → Session × Three Rows
both r b c fuel f = opened b c fuel f , shown r f (holding b c fuel f)

follow-right : (r : Reading) (gs : List Nat) (b c fuel : Nat) (f : Found) → follow r gs (both r b c fuel f) ≡ both r b c (fuel + total gs) f
follow-right r []       b c fuel f = cong (λ n → both r b c n f) (sym (+-zero fuel))
follow-right r (g ∷ gs) b c fuel f = trans (cong (λ vs → follow r gs (opened b c (fuel + g) f , vs)) (step-right b c fuel (fuel + g) (subst (fuel ≤_) (+-comm g fuel) (more g fuel)) r f))
  (trans (follow-right r gs b c (fuel + g) f) (cong (λ n → both r b c n f) (+-assoc fuel g (total gs))))

------------------------------------------------------------------------
-- The rows of the state are the payments that the fuel buys, in order.

private
  first-row : (x y k j : Nat) (d : Bool) (i : Nat) → stretch x y k j i (size (one-if d (point x y k j i))) ≡ one-if d (point x y k j i)
  first-row x y k j true  i = refl
  first-row x y k j false i = refl

  -- The cap changes the start of an empty run only.
  cap-same : (x y k j n : Nat) (w : Which) (need have : Nat) → let s = inner w need have n in stretch x y k j (smaller (fst s) (suc n)) (snd s) ≡ stretch x y k j (fst s) (snd s)
  cap-same x y k j n w need have = by w
    where
    from-r : (r : Nat) → stretch x y k j (smaller (fst (from-number n r)) (suc n)) (snd (from-number n r)) ≡ stretch x y k j (fst (from-number n r)) (snd (from-number n r))
    from-r zero    = cong (λ a → stretch x y k j a n) (one-is n)
    from-r (suc r) = on (suc r ≤ᵇ suc n) (tested (suc r) (suc n))
      where
      on : (d : Bool) → Means (suc r) (suc n) d → stretch x y k j (choose d (suc r) (suc n)) (n - r) ≡ stretch x y k j (suc r) (n - r)
      on true  l = refl
      on false l = subst (λ z → stretch x y k j (suc n) z ≡ stretch x y k j (suc r) z) (sym (nothing-left n r (≤-trans n (suc n) r (more 1 n) l))) refl
    by : (w : Which) → let s = inner w need have n in stretch x y k j (smaller (fst s) (suc n)) (snd s) ≡ stretch x y k j (fst s) (snd s)
    by (rising d)  = cong (λ a → stretch x y k j a (smaller n (quotient (have - need) d))) (one-is n)
    by (falling d) = from-r (roundup (need - have) d)
    by (level _)   = cong (λ a → stretch x y k j a (choose (need ≤ᵇ have) n 0)) (one-is n)

  two : {us us′ vs vs′ : Rows} → us ≡ us′ → vs ≡ vs′ → us ++ vs ≡ us′ ++ vs′
  two {us′ = us′} {vs = vs} p q = trans (cong (_++ vs) p) (cong (us′ ++_) q)

  backwards-++ : (us vs : Rows) → backwards (us ++ vs) ≡ backwards vs ++ backwards us
  backwards-++ []       vs = sym (++-nothing (backwards vs))
  backwards-++ (u ∷ us) vs = trans (cong (_++ (u ∷ [])) (backwards-++ us vs)) (++-assoc (backwards vs) (backwards us) (u ∷ []))

rows-up : (b c fuel : Nat) (f : Found) → flat (shown up f (holding b c fuel f)) ≡ listed b c fuel f
rows-up b c fuel none                    = refl
rows-up b c fuel (found x y k j zero)    = cong (_++ []) (first-row x y k j (passes b c fuel (point x y k j 0)) 0)
rows-up b c fuel (found x y k j (suc n)) = two (first-row x y k j (passes b c fuel (point x y k j 0)) 0)
  (two (cap-same x y k j n (slope k j) (2 + (b + c)) (fuel + (x + y))) (first-row x y k j (passes b c fuel (point x y k j (suc n))) (suc n)))

rows-down : (f : Found) (h : Held) → flat (shown down f h) ≡ backwards (flat (shown up f h))
rows-down none              h            = refl
rows-down (found x y k j n) (held p q r) = trans (two (is r) (two (is q) (is p)))
  (trans (sym (++-assoc (backwards (up-rows r)) (backwards (up-rows q)) (backwards (up-rows p))))
    (sym (trans (backwards-++ (up-rows p) (up-rows q ++ up-rows r)) (cong (_++ backwards (up-rows p)) (backwards-++ (up-rows q) (up-rows r))))))
  where
  up-rows : Span → Rows
  up-rows = rows up (found x y k j n)
  is : (s : Span) → rows down (found x y k j n) s ≡ backwards (up-rows s)
  is (span a l) = descending-is x y k j a l
