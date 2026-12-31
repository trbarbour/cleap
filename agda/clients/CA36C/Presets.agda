{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36C: can ONE answer by depth say "this draw isn't v" in the chain, in all branches that are left?
-- In a branch the draw goes up to some m, and the depth of v there is m - v. So branches may want
-- different depths. A draw may also end before the depth is reached, or never offer v, or offer nothing
-- but v. `decide` tries every answer, and says no only with a separating branch for each one.
module CA36C.Presets where

open import Agda.Builtin.Nat using (_-_; _==_)
open import Kics.Base
open import Kics.Bag
open import Kics.Runtime using (_≤_)
open import CA11H.Direct using (when)
open import CA31A.Stock using (Answer) renaming (yes to says-yes; no to says-no)
open import CA33B.Draws using (Draw; fixed; ask)
open import CA33Q.Names using (as-bool; left-of)
open import CA35B.Depths using (not)
open import CA35B.Rows using (nums; sift)
open import CA35C.Asked
open import CA36C.Kept

------------------------------------------------------------------------
-- 1. What is left without a value

values : Maybe Draw → List Nat
values nothing  = []
values (just d) = nums d

-- It has the other values, in their order.
drop-values : (v : Nat) (d : Draw) → values (drop v d) ≡ sift (λ u → not (u == v)) (nums d)
drop-values v (fixed u) = by (not (u == v))
  where
  by : (b : Bool) → values (keep-first b u nothing) ≡ (when b (u ∷ []) ++ [])
  by true  = refl
  by false = refl
drop-values v (ask u d) = by (not (u == v)) (drop v d) (drop-values v d)
  where
  by : (b : Bool) (r : Maybe Draw) {xs : List Nat} → values r ≡ xs → values (keep-first b u r) ≡ (when b (u ∷ []) ++ xs)
  by true  nothing  e = cong (u ∷_) e
  by true  (just _) e = cong (u ∷_) e
  by false r        e = e

------------------------------------------------------------------------
-- 2. The branches that are left, and one preset in one branch

-- Something about the bound of the draw in every branch that the answers leave
In-all : (Nat → Set) → Answers → Nat → Which → Set
In-all P l b first  = P b
In-all P l b second = Offers P (left-by l first b)
In-all P l b third  = Offers (λ x → Offers P (left-by l second x)) (left-by l first b)

-- A number that a draw offers, with something that is true of it
Some : (Nat → Set) → Draw → Set
Some P (fixed v) = P v
Some P (ask v d) = P v ⊎ Some P d

-- A branch that is left, with something that is true of the bound there
In-some : (Nat → Set) → Answers → Nat → Which → Set
In-some P l b first  = P b
In-some P l b second = Some P (left-by l first b)
In-some P l b third  = Some (λ x → Some P (left-by l second x)) (left-by l first b)

module _ (l : Answers) (w : Which) (v : Nat) where

  -- In a branch where the draw goes up to m, one more answer leaves the old values without v.
  Says : Depth × Answer → Nat → Set
  Says p m = drop v (left-by l w m) ≡ just (left-by (p ∷ l) w m)

  Expresses : Nat → Nat × Answer → Set
  Expresses b (k , a) = In-all (Says ((w , k) , a)) l b w

  Separates : Nat → Nat × Answer → Set
  Separates b (k , a) = In-some (λ m → Says ((w , k) , a) m → ⊥) l b w

  -- Branches of three kinds: v isn't there; v is there with others; nothing but v is there
  Vacuous Impossible : Nat → Set
  Vacuous m    = drop v (left-by l w m) ≡ just (left-by l w m)
  Impossible m = drop v (left-by l w m) ≡ nothing

------------------------------------------------------------------------
-- 3. Deciding

same? : (d d′ : Draw) → Dec (d ≡ d′)
same? (fixed u) (fixed v) = by (u ≟ v)
  where
  by : Dec (u ≡ v) → Dec (fixed u ≡ fixed v)
  by (yes e) = yes (cong fixed e)
  by (no n)  = no λ e → n (cong top e)
    where
    top : Draw → Nat
    top (fixed u) = u
    top (ask u _) = u
same? (fixed _) (ask _ _) = no λ ()
same? (ask _ _) (fixed _) = no λ ()
same? (ask u d) (ask v e) = by (u ≟ v) (same? d e)
  where
  by : Dec (u ≡ v) → Dec (d ≡ e) → Dec (ask u d ≡ ask v e)
  by (yes p) (yes q) = yes (trans (cong (λ u → ask u d) p) (cong (ask v) q))
  by (no n)  _       = no λ e → n (cong top e)
    where
    top : Draw → Nat
    top (fixed u) = u
    top (ask u _) = u
  by (yes _) (no n)  = no λ e → n (cong below e)
    where
    below : Draw → Draw
    below (fixed u) = fixed u
    below (ask _ d) = d

same-maybe? : (r r′ : Maybe Draw) → Dec (r ≡ r′)
same-maybe? nothing  nothing  = yes refl
same-maybe? nothing  (just _) = no λ ()
same-maybe? (just _) nothing  = no λ ()
same-maybe? (just d) (just e) = by (same? d e)
  where
  by : Dec (d ≡ e) → Dec (just d ≡ just e)
  by (yes p) = yes (cong just p)
  by (no n)  = no λ q → n (cong (λ { nothing → d ; (just e) → e }) q)

either : {P : Set} → Dec P → P ⊎ (P → ⊥)
either (yes p) = inl p
either (no n)  = inr n

-- All of a draw's numbers have it, or some number hasn't.
all-or-some : {P Q : Nat → Set} → ((m : Nat) → P m ⊎ Q m) → (d : Draw) → Offers P d ⊎ Some Q d
all-or-some h (fixed v) = h v
all-or-some {P} {Q} h (ask v d) = by (h v) (all-or-some h d)
  where
  by : P v ⊎ Q v → Offers P d ⊎ Some Q d → (P v × Offers P d) ⊎ (Q v ⊎ Some Q d)
  by (inr q) _       = inr (inl q)
  by (inl p) (inr q) = inr (inr q)
  by (inl p) (inl r) = inl (p , r)

all-branches : {P Q : Nat → Set} → ((m : Nat) → P m ⊎ Q m) → (l : Answers) (b : Nat) (w : Which) → In-all P l b w ⊎ In-some Q l b w
all-branches h l b first  = h b
all-branches h l b second = all-or-some h (left-by l first b)
all-branches h l b third  = all-or-some (λ x → all-or-some h (left-by l second x)) (left-by l first b)

-- Both can't be.
not-both : {P : Nat → Set} (l : Answers) (b : Nat) (w : Which) → In-all P l b w → In-some (λ m → P m → ⊥) l b w → ⊥
not-both {P} l b w = by w
  where
  clash : {P Q : Nat → Set} → ((m : Nat) → P m → Q m → ⊥) → (d : Draw) → Offers P d → Some Q d → ⊥
  clash h (fixed v) p       q       = h v p q
  clash h (ask v d) (p , _) (inl q) = h v p q
  clash h (ask v d) (_ , r) (inr q) = clash h d r q
  by : (w : Which) → In-all P l b w → In-some (λ m → P m → ⊥) l b w → ⊥
  by first  p n = n p
  by second = clash (λ m p n → n p) (left-by l first b)
  by third  = clash (λ x → clash (λ m p n → n p) (left-by l second x)) (left-by l first b)

module _ (l : Answers) (b : Nat) (w : Which) (v : Nat) where

  one-preset : (p : Nat × Answer) → Expresses l w v b p ⊎ Separates l w v b p
  one-preset (k , a) = all-branches (λ m → either (same-maybe? (drop v (left-by l w m)) (just (left-by (((w , k) , a) ∷ l) w m)))) l b w

  private
    Found : Nat → Set
    Found n = Σ (Nat × Answer) (Expresses l w v b) ⊎ ((k : Nat) → k ≤ n → (a : Answer) → Separates l w v b (k , a))

    -- The depths n, n - 1, ... 0, but the lowest depth is tried first.
    up-to : (n : Nat) → Found n
    up-to n = go n
      where
      depth : (k : Nat) → Σ (Nat × Answer) (Expresses l w v b) ⊎ ((a : Answer) → Separates l w v b (k , a))
      depth k = by (one-preset (k , says-no)) (one-preset (k , says-yes))
        where
        by : _ ⊎ _ → _ ⊎ _ → Σ (Nat × Answer) (Expresses l w v b) ⊎ ((a : Answer) → Separates l w v b (k , a))
        by (inl e) _       = inl ((k , says-no) , e)
        by (inr _) (inl e) = inl ((k , says-yes) , e)
        by (inr n) (inr y) = inr λ { says-no → n ; says-yes → y }
      go : (n : Nat) → Found n
      go zero    = on (depth 0)
        where
        on : _ ⊎ _ → Found 0
        on (inl f) = inl f
        on (inr s) = inr λ { zero _ a → s a ; (suc k) k≤ a → ⊥-elim k≤ }
      go (suc n) = on (go n) (depth (suc n))
        where
        on : Found n → _ ⊎ _ → Found (suc n)
        on (inl f) _       = inl f
        on (inr s) (inl f) = inl f
        on (inr s) (inr t) = inr λ k k≤ a → split k k≤ a (≤-or k n k≤)
          where
          ≤-or : (k n : Nat) → k ≤ suc n → (k ≤ n) ⊎ (k ≡ suc n)
          ≤-or zero    n       h = inl tt
          ≤-or (suc zero)    zero h = inr refl
          ≤-or (suc (suc k)) zero h = ⊥-elim h
          ≤-or (suc k) (suc n) h = by (≤-or k n h)
            where
            by : (k ≤ n) ⊎ (k ≡ suc n) → (k ≤ n) ⊎ (suc k ≡ suc (suc n))
            by (inl p) = inl p
            by (inr e) = inr (cong suc e)
          split : (k : Nat) → k ≤ suc n → (a : Answer) → (k ≤ n) ⊎ (k ≡ suc n) → Separates l w v b (k , a)
          split k _ a (inl p) = s k p a
          split k _ a (inr e) = subst (λ k → Separates l w v b (k , a)) (sym e) (t a)

  -- No draw goes up to more than b. So an answer at a depth from b on is never asked for.

  -- From the bound of the branch on, an answer changes nothing.
  too-deep : (k : Nat) (a : Answer) (m : Nat) → m ≤ k → left-by (((w , k) , a) ∷ l) w m ≡ left-by l w m
  too-deep k a m h = left≡ _ _ m λ v v< → by (same-draw w w) ((m - suc v) ≟ k) (too-far k (m - suc v) (≤-trans (suc (m - suc v)) m k (below-it m v v<) h))
    where
    by : {P Q : Set} {r r′ : Maybe Bool} (p : Dec P) (q : Dec Q) → (Q → ⊥) → if-both p q r′ r ≡ r
    by (yes _) (yes q) n = ⊥-elim (n q)
    by (yes _) (no _)  n = refl
    by (no _)  _       n = refl

  private
    some-of : {R P Q : Nat → Set} → ((m : Nat) → R m → P m → Q m) → (d : Draw) → Offers R d → Some P d → Some Q d
    some-of h (fixed v) r       p       = h v r p
    some-of h (ask v d) (r , _) (inl p) = inl (h v r p)
    some-of h (ask v d) (_ , r) (inr p) = inr (some-of h d r p)

    -- Every bound that is left is at most b.
    somewhere : {P Q : Nat → Set} → ((m : Nat) → m ≤ b → P m → Q m) → (w : Which) → In-some P l b w → In-some Q l b w
    somewhere h first  p = h b (≤-self b) p
    somewhere h second p = some-of h (left-by l first b) (offered _ b b (≤-self b)) p
    somewhere h third  p = some-of (λ x x≤ → some-of h (left-by l second x) (offered _ x b x≤)) (left-by l first b) (offered _ b b (≤-self b)) p

    beyond : (k : Nat) → b ≤ k → (a : Answer) → Separates l w v b (b , a) → Separates l w v b (k , a)
    beyond k h a = somewhere (λ m m≤ n e → n (trans e (cong just (trans (too-deep k a m (≤-trans m b k m≤ h)) (sym (too-deep b a m m≤)))))) w

    either-way : (m n : Nat) → (m ≤ n) ⊎ (n ≤ m)
    either-way zero    n       = inl tt
    either-way (suc m) zero    = inr tt
    either-way (suc m) (suc n) = either-way m n

  -- One answer that says it, or for each answer a branch where it doesn't
  decide : Σ (Nat × Answer) (Expresses l w v b) ⊎ ((p : Nat × Answer) → Separates l w v b p)
  decide = by (up-to b)
    where
    by : Found b → Σ (Nat × Answer) (Expresses l w v b) ⊎ ((p : Nat × Answer) → Separates l w v b p)
    by (inl f) = inl f
    by (inr s) = inr λ { (k , a) → on k a (either-way k b) }
      where
      on : (k : Nat) (a : Answer) → (k ≤ b) ⊎ (b ≤ k) → Separates l w v b (k , a)
      on k a (inl h) = s k h a
      on k a (inr h) = beyond k h a (s b (≤-self b) a)

  -- Why not? A branch with nothing but v refutes every answer at once, since a draw always leaves something.
  empties : In-some (Impossible l w v) l b w → (p : Nat × Answer) → Separates l w v b p
  empties i (k , a) = somewhere (λ m _ e q → none (trans (sym e) q)) w i
    where
    none : {d : Draw} → nothing ≡ just d → ⊥
    none ()

  -- If v is in no branch, any answer that nobody asks for says it.
  vacuous : In-all (Vacuous l w v) l b w → (a : Answer) → Expresses l w v b (b , a)
  vacuous h a = by (one-preset (b , a))
    where
    by : Expresses l w v b (b , a) ⊎ Separates l w v b (b , a) → Expresses l w v b (b , a)
    by (inl e) = e
    by (inr s) = ⊥-elim (not-both l b w h (somewhere (λ m m≤ n e → n (trans e (cong just (sym (too-deep b a m m≤))))) w s))
