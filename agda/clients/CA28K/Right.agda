{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28K: the check says yes exactly for the row that has this number among the answers.
-- That holds for every target, both bounds, every fuel, every number and every pair, for a
-- second coin worth 2 or more, and so for the generated `change`.
module CA28K.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (sound)
open import CA10E.Budgets using (≤-trans)
open import CA11H.Workload using (tied; result)
open import CA13D.Arithmetic hiding (at)
open import CA13D.Draws using (request; request-status; ended; Solves; charge)
open import CA13D.Threshold
open import CA13D.General using (steps; pay; pays; payments; size; general)
open import CA24G.Price using (price; charged)
open import CA25M.Right using (change-is)
open import CA25M.Updates using (skip)
open import CA28K.Check

------------------------------------------------------------------------
-- The element with a number

at : {A : Set} → Nat → List A → Maybe A
at i       []       = nothing
at zero    (v ∷ vs) = just v
at (suc i) (v ∷ vs) = at i vs

private
  both-true : (d e : Bool) → (d && e) ≡ true → (d ≡ true) × (e ≡ true)
  both-true true e h = refl , h

  and-true : {d e : Bool} → d ≡ true → e ≡ true → (d && e) ≡ true
  and-true refl refl = refl

  below : (m n : Nat) → (m ≤ᵇ n) ≡ true → m ≤ n
  below m n h = subst (Means m n) h (tested m n)

  both-ways : (m n : Nat) → m ≤ n → n ≤ m → m ≡ n
  both-ways zero    zero    l k = refl
  both-ways (suc m) (suc n) l k = cong suc (both-ways m n l k)

  equal-to : (m n : Nat) → equal m n ≡ true → m ≡ n
  equal-to m n h = let l , k = both-true (m ≤ᵇ n) (n ≤ᵇ m) h in both-ways m n (below m n l) (below n m k)

  equal-from : (m n : Nat) → m ≡ n → equal m n ≡ true
  equal-from m n refl = and-true (test-true m m (≤-refl m)) (test-true m m (≤-refl m))

  only : {A : Set} {v w : A} → just v ≡ just w → v ≡ w
  only {A} {v} h = cong inner h
    where
    inner : Maybe A → A
    inner nothing  = v
    inner (just w) = w

  no : false ≡ true → ⊥
  no ()

  just-not : {A : Set} {v : A} → nothing ≡ just v → ⊥
  just-not ()

  empty : {A : Set} {v : A} {vs : List A} → [] ≡ v ∷ vs → ⊥
  empty e = just-not (cong (at zero) e)

------------------------------------------------------------------------
-- What the check tests

module _ (p t b c fuel : Nat) where
  private
    m q low : Nat
    m = suc p
    q = suc m
    low = lowest m t b

  Good : Nat → Nat × Nat → Set
  Good i (x , y) = (y ≡ low + i) × (Solves m t b c x y × (price b c (x , y) ≤ fuel))

  check-to : (i : Nat) (v : Nat × Nat) → check p t b c fuel i v ≡ true → Good i v
  check-to i (x , y) h =
    let r , h₁ = both-true (equal y (low + i)) _ h
        s , h₂ = both-true (equal (x + y * q) t) _ h₁
        l , d  = both-true ((x ≤ᵇ b) && (y ≤ᵇ c)) _ h₂
        l₁ , l₂ = both-true (x ≤ᵇ b) _ l
    in equal-to y (low + i) r , (below x b l₁ , below y c l₂ , equal-to (x + y * q) t s) , below (price b c (x , y)) fuel d

  check-from : (i : Nat) (v : Nat × Nat) → Good i v → check p t b c fuel i v ≡ true
  check-from i (x , y) (r , (l₁ , l₂ , s) , d) = and-true (equal-from y (low + i) r) (and-true (equal-from (x + y * q) t s)
    (and-true (and-true (test-true x b l₁) (test-true y c l₂)) (test-true (price b c (x , y)) fuel d)))

  ----------------------------------------------------------------------
  -- The answers as a list: they begin with the fewest coins.

  private
    s₀ : Span
    s₀ = affordable p t b c fuel

    From : Span → Set
    From none         = ⊤
    From (span a _ _) = a ≡ low

    from-low : From s₀
    from-low = tried r _ (tried (r - 1) _ (tried (r - 1 - 1) none tt))
      where
      r = reach p t b c fuel
      tried : (y : Nat) (o : Span) → From o → From (attempt (passes m t b c fuel) low y o)
      tried y o w = by (passes m t b c fuel y)
        where
        by : (d : Bool) → From (choose d (upto low y) o)
        by true  = refl
        by false = w

    at-steps : (i a n : Nat) → suc i ≤ n → at i (pays m t (steps a n)) ≡ just (pay m t (a + i))
    at-steps zero    a (suc n) l = cong (λ z → just (pay m t z)) (sym (+-zero a))
    at-steps (suc i) a (suc n) l = trans (at-steps i (suc a) n l) (cong (λ z → just (pay m t z)) (sym (+-suc a i)))

    at-inside : (i a n : Nat) (v : Nat × Nat) → at i (pays m t (steps a n)) ≡ just v → (suc i ≤ n) × (pay m t (a + i) ≡ v)
    at-inside i a n v h = by (suc i ≤ᵇ n) (tested (suc i) n)
      where
      past : (i a n : Nat) → n ≤ i → at i (pays m t (steps a n)) ≡ nothing
      past i       a zero    l = refl
      past (suc i) a (suc n) l = past i (suc a) n l
      by : (d : Bool) → Means (suc i) n d → (suc i ≤ n) × (pay m t (a + i) ≡ v)
      by true  l = l , only (trans (sym (at-steps i a n l)) h)
      by false l = ⊥-elim (just-not (trans (sym (past i a n l)) h))

    -- An answer's price, in CA13D's form and in CA24G's
    due-is : (y : Nat) → Feasible m t b c y → due m t b c y ≡ t + price b c (t - y * q , y)
    due-is y f = charged m t b c (t - y * q) y (solution m t b c y f)

  good-at : (i : Nat) (v : Nat × Nat) → Good i v → at i (payments m t s₀) ≡ just v
  good-at i (x , y) (r , s , d) = by s₀ (complete p t b c fuel y (f , paid)) (proper p t b c fuel) from-low
    where
    f : Feasible m t b c y
    f = fst (feasible m t b c x y s)
    x-is : x ≡ t - y * q
    x-is = snd (feasible m t b c x y s)
    paid : due m t b c y ≤ t + fuel
    paid = subst (_≤ t + fuel) (sym (trans (due-is y f) (cong (λ z → t + price b c (z , y)) (sym x-is)))) (+-mono t t (price b c (x , y)) fuel (≤-refl t) d)
    by : (s : Span) → Within s y → Proper s → From s → at i (payments m t s) ≡ just (x , y)
    by none         j       _       _ = ⊥-elim j
    by (span a l n) (_ , k) (_ , e) o = trans (at-steps i a n inside) (cong just (trans (cong (pay m t) here) (cong (_, y) (sym x-is))))
      where
      here : a + i ≡ y
      here = trans (cong (_+ i) o) (sym r)
      inside : suc i ≤ n
      inside = ≤-cancel a (suc i) n (subst (_≤ a + n) (sym (+-suc a i)) (subst (suc (a + i) ≤_) (sym e) (subst (_≤ l) (sym here) k)))

  at-good : (i : Nat) (v : Nat × Nat) → at i (payments m t s₀) ≡ just v → Good i v
  at-good i v h = by s₀ (sound p t b c fuel) (proper p t b c fuel) from-low h
    where
    by : (s : Span) → ((y : Nat) → Within s y → Affordable m t b c fuel y) → Proper s → From s → at i (payments m t s) ≡ just v → Good i v
    by none         a _       o j = ⊥-elim (just-not j)
    by (span a l n) g (_ , e) o j = subst (Good i) (snd inside) (cong (_+ i) o , solution m t b c (a + i) (fst good) , price-fits)
      where
      inside : (suc i ≤ n) × (pay m t (a + i) ≡ v)
      inside = at-inside i a n v j
      good : Affordable m t b c fuel (a + i)
      good = g (a + i) (subst (a ≤_) (+-comm i a) (more i a) , subst (suc (a + i) ≤_) e (subst (_≤ a + n) (+-suc a i) (+-mono a a (suc i) n (≤-refl a) (fst inside))))
      price-fits : price b c (pay m t (a + i)) ≤ fuel
      price-fits = ≤-cancel t (price b c (pay m t (a + i))) fuel (subst (_≤ t + fuel) (due-is (a + i) (fst good)) (snd good))

------------------------------------------------------------------------
-- Any search with these answers: the check is right in both directions.

module Against (p t b c fuel : Nat) (o : Outcome (Nat × Nat)) (is : o ≡ request (suc p) t b c fuel) where

  private
    listed : answers o ≡ payments (suc p) t (affordable p t b c fuel)
    listed = cong answers (trans is (general p t b c fuel))

  accepted : (i : Nat) (v : Nat × Nat) → check p t b c fuel i v ≡ true → at i (answers o) ≡ just v
  accepted i v h = trans (cong (at i) listed) (good-at p t b c fuel i v (check-to p t b c fuel i v h))

  found : (i : Nat) (v : Nat × Nat) → at i (answers o) ≡ just v → check p t b c fuel i v ≡ true
  found i v h = check-from p t b c fuel i v (at-good p t b c fuel i v (trans (sym (cong (at i) listed)) h))

  ----------------------------------------------------------------------
  -- Rows one after the other

  private
    after : {A : Set} (i : Nat) (vs : List A) (v : A) → at i vs ≡ just v → skip i vs ≡ v ∷ skip (suc i) vs
    after zero    []       v h = ⊥-elim (just-not h)
    after (suc i) []       v h = ⊥-elim (just-not h)
    after zero    (w ∷ vs) v h = cong (_∷ vs) (only h)
    after (suc i) (w ∷ vs) v h = after i vs v h

    none-left : {A : Set} (i : Nat) (vs : List A) → at i vs ≡ nothing → skip i vs ≡ []
    none-left zero    []       h = refl
    none-left (suc i) []       h = refl
    none-left zero    (v ∷ vs) h = ⊥-elim (just-not (sym h))
    none-left (suc i) (v ∷ vs) h = none-left i vs h

  -- Checked rows are the next answers, and nothing is said about what follows them.
  range : (i : Nat) (vs : List (Nat × Nat)) → checks p t b c fuel i vs ≡ true → skip i (answers o) ≡ vs ++ skip (i + size vs) (answers o)
  range i []       h = cong (λ n → skip n (answers o)) (sym (+-zero i))
  range i (v ∷ vs) h = let k , r = both-true (check p t b c fuel i v) _ h in
    trans (after i (answers o) v (accepted i v k)) (cong (v ∷_) (trans (range (suc i) vs r) (cong (λ n → vs ++ skip n (answers o)) (sym (+-suc i (size vs))))))

  range-from : (i : Nat) (vs ws : List (Nat × Nat)) → skip i (answers o) ≡ vs ++ ws → checks p t b c fuel i vs ≡ true
  range-from i []       ws h = refl
  range-from i (v ∷ vs) ws h = and-true (found i v (fst (first i (answers o) h))) (range-from (suc i) vs ws (snd (first i (answers o) h)))
    where
    first : (i : Nat) (us : List (Nat × Nat)) → skip i us ≡ v ∷ (vs ++ ws) → (at i us ≡ just v) × (skip (suc i) us ≡ vs ++ ws)
    first zero    []       e = ⊥-elim (empty e)
    first (suc i) []       e = ⊥-elim (empty e)
    first zero    (u ∷ us) e = cong (at zero) e , cong (skip 1) e
    first (suc i) (u ∷ us) e = first i us e

  -- Only one pair can be number i, so one more check tells whether there is any.
  only-candidate : (i : Nat) (v : Nat × Nat) → at i (answers o) ≡ just v → v ≡ candidate p t b c fuel i
  only-candidate i (x , y) h = by (check-to p t b c fuel i (x , y) (found i (x , y) h))
    where
    by : Good p t b c fuel i (x , y) → (x , y) ≡ candidate p t b c fuel i
    by (r , s , _) = trans (cong (_, y) (snd (feasible (suc p) t b c x y s))) (cong (pay (suc p) t) r)

  none-right : (i : Nat) → none-at p t b c fuel i ≡ true → at i (answers o) ≡ nothing
  none-right i h = by (at i (answers o)) refl
    where
    by : (r : Maybe (Nat × Nat)) → at i (answers o) ≡ r → at i (answers o) ≡ nothing
    by nothing  e = e
    by (just v) e = ⊥-elim (no (trans (sym (cong opposite (subst (λ w → check p t b c fuel i w ≡ true) (only-candidate i v e) (found i v e)))) h))

  none-from : (i : Nat) → at i (answers o) ≡ nothing → none-at p t b c fuel i ≡ true
  none-from i h = by (check p t b c fuel i (candidate p t b c fuel i)) refl
    where
    by : (d : Bool) → check p t b c fuel i (candidate p t b c fuel i) ≡ d → opposite d ≡ true
    by false e = refl
    by true  e = ⊥-elim (just-not (trans (sym h) (accepted i (candidate p t b c fuel i) e)))

  ----------------------------------------------------------------------
  -- A whole reply: exactly the answers from number i on, with the status

  private
    ended-is : status o ≡ ended ((b + c) ≤ᵇ fuel)
    ended-is = trans (cong status is) (request-status (suc p) t b c fuel)

    same-to : (s z : Status) → same-status s z ≡ true → s ≡ z
    same-to cut       cut       h = refl
    same-to cut       exhausted h = ⊥-elim (no h)
    same-to exhausted cut       h = ⊥-elim (no h)
    same-to exhausted exhausted h = refl

    same-from : (s : Status) → same-status s s ≡ true
    same-from cut       = refl
    same-from exhausted = refl

    nothing-more : {A : Set} (vs : List A) → vs ++ [] ≡ vs
    nothing-more []       = refl
    nothing-more (v ∷ vs) = cong (v ∷_) (nothing-more vs)

    past-end : {A : Set} (i : Nat) (vs : List A) → at (i + size (skip i vs)) vs ≡ nothing
    past-end zero    []       = refl
    past-end zero    (v ∷ vs) = past-end zero vs
    past-end (suc i) []       = refl
    past-end (suc i) (v ∷ vs) = past-end i vs

  reply-right : (i : Nat) (vs : List (Nat × Nat)) (s : Status) → check-reply p t b c fuel i vs s ≡ true → (vs ≡ skip i (answers o)) × (s ≡ status o)
  reply-right i vs s h =
    let k , r = both-true (checks p t b c fuel i vs) _ h
        n , e = both-true (none-at p t b c fuel (i + size vs)) _ r
    in sym (trans (range i vs k) (trans (cong (vs ++_) (none-left (i + size vs) (answers o) (none-right (i + size vs) n))) (nothing-more vs)))
     , trans (same-to s (ended ((b + c) ≤ᵇ fuel)) e) (sym ended-is)

  reply-from : (i : Nat) → check-reply p t b c fuel i (skip i (answers o)) (status o) ≡ true
  reply-from i = and-true (range-from i (skip i (answers o)) [] (sym (nothing-more (skip i (answers o)))))
    (and-true (none-from (i + size (skip i (answers o))) (past-end i (answers o))) (subst (λ z → same-status (status o) z ≡ true) ended-is (same-from (status o))))

------------------------------------------------------------------------
-- A checked row has one number, and a number has one row.

one-number : (p t b c fuel i j : Nat) (v : Nat × Nat) → check p t b c fuel i v ≡ true → check p t b c fuel j v ≡ true → i ≡ j
one-number p t b c fuel i j v h k = +-cancel (lowest (suc p) t b) (trans (sym (fst (check-to p t b c fuel i v h))) (fst (check-to p t b c fuel j v k)))

one-row : (p t b c fuel i : Nat) (v w : Nat × Nat) → check p t b c fuel i v ≡ true → check p t b c fuel i w ≡ true → v ≡ w
one-row p t b c fuel i v w h k = trans (only-candidate i v (accepted i v h)) (sym (only-candidate i w (accepted i w k)))
  where open Against p t b c fuel (request (suc p) t b c fuel) refl

------------------------------------------------------------------------
-- The generated `change`: x ones and y twos

module Change (t b c fuel : Nat) = Against 0 t b c fuel (result tied t b c fuel) (change-is t b c fuel)
