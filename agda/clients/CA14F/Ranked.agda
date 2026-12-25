{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14F, the selection against the labelled reference: which occurrence a rank names, at which
-- budgets the reference returns it, and why its place is the same after a budget has cut the list.
module CA14F.Ranked where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (outcome; exhausted; answers; status; _≤_; ≤-refl; ≤-suc)
open import CA10E.Budgets using (≤-trans)
open import CA12D.Numbers
open import CA12D.Interval using (Payment; Solution; lowest; highest; payments; interval; unguarded; found)
open import CA12D.Replay using (positive; charge; affordable; filter; put; reference; all-returned)
open import CA14F.Lists
open import CA14F.Occurrences
open import CA14F.Rank

------------------------------------------------------------------------
-- The rank in the interval

private
  payments-nth : (t y n r : Nat) → suc r ≤ n → nth (payments t y n) r ≡ just (t - twice (y + r) , y + r)
  payments-nth t y zero    r       ()
  payments-nth t y (suc n) zero    p = cong (λ z → just (t - twice z , z)) (sym (+-zero y))
  payments-nth t y (suc n) (suc r) p = trans (payments-nth t (suc y) n r p) (cong (λ z → just (t - twice z , z)) (sym (+-suc y r)))

  nth-none : {A : Set} (xs : List A) (r : Nat) → long xs ≤ r → nth xs r ≡ nothing
  nth-none []       r       p = refl
  nth-none (x ∷ xs) zero    ()
  nth-none (x ∷ xs) (suc r) p = nth-none xs r p

  payments-long : (t y n : Nat) → long (payments t y n) ≡ n
  payments-long t y zero    = refl
  payments-long t y (suc n) = cong suc (payments-long t (suc y) n)

at-rank : (t b c r : Nat) → suc r ≤ size t b c → nth (interval t b c) r ≡ just (payment t b r)
at-rank t b c r p = trans (cong (λ vs → nth vs r) (unguarded t (lowest t b) (highest t c))) (payments-nth t (lowest t b) (size t b c) r p)

size-counts : (t b c : Nat) → long (interval t b c) ≡ size t b c
size-counts t b c = trans (cong long (unguarded t (lowest t b) (highest t c))) (payments-long t (lowest t b) (size t b c))

-- It is a solution.
rank-solves : (t b c r : Nat) → suc r ≤ size t b c → Solution t b c (payment t b r)
rank-solves t b c r p = found t b c (fst (place (interval t b c) r (at-rank t b c r p)))

------------------------------------------------------------------------
-- The occurrence: the payment and the decisions that lead to it

occurrence : (t b c r : Nat) → Labelled Payment
occurrence t b c r = name b c (payment t b r)

-- The charge is what those decisions spend, with t added.
rank-spent : (t b c r : Nat) → suc r ≤ size t b c → long (fst (occurrence t b c r)) + t ≡ charged t b c r
rank-spent t b c r p = spent t b c (payment t b r) (rank-solves t b c r p)

-- With b + c the reference is finished, and its list is the whole interval. There the rank is the place.
whole : (t b c fuel : Nat) → b + c ≤ fuel → answers (labelled t b c fuel) ≡ map (name b c) (interval t b c)
whole t b c fuel p = trans (labelled-answers t b c fuel)
  (cong (map (name b c)) (trans (sym (reference-answers t b c fuel)) (cong answers (all-returned t b c fuel p))))
  where open import CA12D.Replay using (reference-answers)

unfiltered : (t b c fuel r : Nat) → b + c ≤ fuel → suc r ≤ size t b c → nth (answers (labelled t b c fuel)) r ≡ just (occurrence t b c r)
unfiltered t b c fuel r e p = trans (cong (λ xs → nth xs r) (whole t b c fuel e))
  (trans (nth-map (name b c) (interval t b c) r) (cong (apply (name b c)) (at-rank t b c r p)))

------------------------------------------------------------------------
-- At any budget the occurrence is returned exactly when it is affordable

private
  ∈-map : {A B : Set} (f : A → B) {v : A} (xs : List A) → v ∈ xs → f v ∈ map f xs
  ∈-map f (x ∷ xs) (inl e) = inl (cong f e)
  ∈-map f (x ∷ xs) (inr m) = inr (∈-map f xs m)

  ∈-unmap : {A B : Set} (f : A → B) {w : B} (xs : List A) → w ∈ map f xs → Σ A λ v → (v ∈ xs) × (f v ≡ w)
  ∈-unmap f (x ∷ xs) (inl e) = x , inl refl , e
  ∈-unmap f (x ∷ xs) (inr m) = let v , n , e = ∈-unmap f xs m in v , inr n , e

  returned-list : (t b c fuel : Nat) {v : Payment} → v ∈ interval t b c → charge b c v ≤ t + fuel → name b c v ∈ answers (labelled t b c fuel)
  returned-list t b c fuel {v} m q = subst (name b c v ∈_) (sym (labelled-answers t b c fuel))
    (∈-map (name b c) _ (from (∈-filter (affordable t b c fuel) (interval t b c)) (m , ≤→leq (charge b c v) (t + fuel) q)))
    where open import CA12D.Replay using (∈-filter)
          open import Kics.Bag using (from)

survives : (t b c fuel r : Nat) → suc r ≤ size t b c → charged t b c r ≤ t + fuel → occurrence t b c r ∈ answers (labelled t b c fuel)
survives t b c fuel r p q = returned-list t b c fuel (fst (place (interval t b c) r (at-rank t b c r p))) q

survived : (t b c fuel r : Nat) → occurrence t b c r ∈ answers (labelled t b c fuel) → charged t b c r ≤ t + fuel
survived t b c fuel r m =
  let v , n , e = ∈-unmap (name b c) _ (subst (occurrence t b c r ∈_) (labelled-answers t b c fuel) m)
      _ , h     = to (∈-filter (affordable t b c fuel) (interval t b c)) n
  in subst (λ v → charge b c v ≤ t + fuel) (cong snd e) (leq→≤ (charge b c v) (t + fuel) h)
  where open import CA12D.Replay using (∈-filter)
        open import Kics.Bag using (to)

------------------------------------------------------------------------
-- The place after the budget. In general it is the number of affordable entries before (Lists.after-filter).

private
  at-most-one : (n : Nat) → positive n ≤ 1
  at-most-one zero    = tt
  at-most-one (suc n) = tt

  -- A greater y never costs less: it adds a coin at least, and the two terms for x and y add at most two.
  dearer : (b c : Nat) (v w : Payment) → suc (snd v) ≤ snd w → charge b c v ≤ charge b c w
  dearer b c (x , y) (x′ , suc y′) p = +-mono b b _ _ (≤-refl b) (+-mono c c _ _ (≤-refl c)
    (≤-trans (y + (positive x + positive y)) (y + 2) (suc y′ + (positive x′ + 1))
      (+-mono y y _ 2 (≤-refl y) (+-mono (positive x) 1 (positive y) 1 (at-most-one x) (at-most-one y)))
      (subst (_≤ suc y′ + (positive x′ + 1)) (sym (+-suc y 1)) (+-mono y y′ 1 (positive x′ + 1) p (+-mono 0 (positive x′) 1 1 tt (≤-refl 1))))))

  -- So what is affordable among consecutive payments is an initial part of them.
  module _ (t b c fuel : Nat) where
    private
      q : Payment → Bool
      q = affordable t b c fuel
      pay : Nat → Payment
      pay y = t - twice y , y

    earlier : (y y′ : Nat) → suc y ≤ y′ → Holds (q (pay y′)) → q (pay y) ≡ true
    earlier y y′ p h = leq-yes (charge b c (pay y)) (t + fuel)
      (≤-trans (charge b c (pay y)) (charge b c (pay y′)) (t + fuel) (dearer b c (pay y) (pay y′) p) (leq→≤ (charge b c (pay y′)) (t + fuel) h))

    before : (y n r : Nat) → suc r ≤ n → Holds (q (pay (y + r))) → kept-before q (payments t y n) r ≡ r
    before y zero    r       () h
    before y (suc n) zero    p h = refl
    before y (suc n) (suc r) p h = trans (cong (λ d → one-if d + kept-before q (payments t (suc y) n) r) (earlier y (y + suc r) above h))
      (cong suc (before (suc y) n r p (subst (λ z → Holds (q (pay z))) (+-suc y r) h)))
      where
      above : suc y ≤ y + suc r
      above = subst (suc y ≤_) (sym (+-suc y r)) (subst (_≤ y + r) (+-zero y) (+-mono y y 0 r (≤-refl y) tt))

    none-kept : (y n : Nat) → ((z : Nat) → y ≤ z → Holds (q (pay z)) → ⊥) → filter q (payments t y n) ≡ []
    none-kept y zero    h = refl
    none-kept y (suc n) h = trans (cong (λ d → put d (pay y) (filter q (payments t (suc y) n))) (no (q (pay y)) (h y (≤-refl y))))
      (none-kept (suc y) n λ z p → h z (≤-trans y (suc y) z (≤-suc y y (≤-refl y)) p))
      where
      no : (d : Bool) → (Holds d → ⊥) → d ≡ false
      no true  h = ⊥-elim (h tt)
      no false h = refl

    after : (y n r : Nat) → (Holds (q (pay (y + r))) → ⊥) → nth (filter q (payments t y n)) r ≡ nothing
    after y zero    r       h = refl
    after y (suc n) zero    h = cong (λ xs → nth xs 0) (none-kept y (suc n) all-dear)
      where
      now : Holds (q (pay y)) → ⊥
      now k = h (subst (λ z → Holds (q (pay z))) (sym (+-zero y)) k)
      all-dear : (z : Nat) → y ≤ z → Holds (q (pay z)) → ⊥
      all-dear z p k with or-less (suc y) z
      ... | inl s = now (subst Holds (sym (earlier y z s k)) tt)
      ... | inr s = now (subst (λ z → Holds (q (pay z))) (≤-antisym z y s p) k)
        where open import CA11E.Price using (≤-antisym)
    after y (suc n) (suc r) h = step (q (pay y)) refl
      where
      rest = after (suc y) n r λ k → h (subst (λ z → Holds (q (pay z))) (sym (+-suc y r)) k)
      step : (d : Bool) → q (pay y) ≡ d → nth (put d (pay y) (filter q (payments t (suc y) n))) (suc r) ≡ nothing
      step true  e = rest
      step false e = cong (λ xs → nth xs (suc r)) (none-kept (suc y) n λ z p k → differ (trans (sym (earlier y z p k)) e))
        where
        differ : true ≡ false → ⊥
        differ ()

-- The number of affordable entries before an affordable rank is the rank.
rank-kept : (t b c fuel r : Nat) → suc r ≤ size t b c → charged t b c r ≤ t + fuel → kept-before (affordable t b c fuel) (interval t b c) r ≡ r
rank-kept t b c fuel r p h = trans (cong (λ vs → kept-before (affordable t b c fuel) vs r) (unguarded t (lowest t b) (highest t c)))
  (before t b c fuel (lowest t b) (size t b c) r p (≤→leq (charged t b c r) (t + fuel) h))

filtered : (t b c fuel r : Nat) → suc r ≤ size t b c → charged t b c r ≤ t + fuel → nth (answers (labelled t b c fuel)) r ≡ just (occurrence t b c r)
filtered t b c fuel r p h = trans (cong (λ xs → nth xs r) (labelled-answers t b c fuel))
  (trans (nth-map (name b c) (filter (affordable t b c fuel) (interval t b c)) r)
    (cong (apply (name b c)) (trans (cong (nth (filter (affordable t b c fuel) (interval t b c))) (sym (rank-kept t b c fuel r p h)))
      (after-filter (affordable t b c fuel) (interval t b c) r (at-rank t b c r p) (≤→leq (charged t b c r) (t + fuel) h)))))

-- A rank whose payment is too dear has nothing in its place, and neither has any later one.
too-dear : (t b c fuel r : Nat) → suc (t + fuel) ≤ charged t b c r → nth (answers (labelled t b c fuel)) r ≡ nothing
too-dear t b c fuel r h = trans (cong (λ xs → nth xs r) (labelled-answers t b c fuel))
  (trans (nth-map (name b c) (filter (affordable t b c fuel) (interval t b c)) r)
    (cong (apply (name b c)) (trans (cong (λ vs → nth (filter (affordable t b c fuel) vs) r) (unguarded t (lowest t b) (highest t c)))
      (after t b c fuel (lowest t b) (size t b c) r λ k → not-above (t + fuel)
        (≤-trans (suc (t + fuel)) (charged t b c r) (t + fuel) h (leq→≤ (charged t b c r) (t + fuel) k))))))

-- A rank out of range has nothing in its place at any budget.
no-rank : (t b c fuel r : Nat) → size t b c ≤ r → nth (answers (labelled t b c fuel)) r ≡ nothing
no-rank t b c fuel r p = trans (cong (λ xs → nth xs r) (labelled-answers t b c fuel))
  (trans (nth-map (name b c) kept r) (cong (apply (name b c)) (nth-none kept r
    (≤-trans (long kept) (size t b c) r (subst (long kept ≤_) (size-counts t b c) (fewer (interval t b c))) p))))
  where
  kept = filter (affordable t b c fuel) (interval t b c)
  fewer : (xs : List Payment) → long (filter (affordable t b c fuel) xs) ≤ long xs
  fewer []       = tt
  fewer (x ∷ xs) = by (affordable t b c fuel x)
    where
    by : (d : Bool) → long (put d x (filter (affordable t b c fuel) xs)) ≤ suc (long xs)
    by true  = fewer xs
    by false = ≤-suc (long (filter (affordable t b c fuel) xs)) (long xs) (fewer xs)

------------------------------------------------------------------------
-- The selection is the lookup

taken : {t b c fuel r : Nat} → Selected t b c fuel r → Maybe (Labelled Payment)
taken (beyond _)               = nothing
taken (dear _ _)               = nothing
taken {t} {b} {c} {r = r} (chosen _ _) = just (occurrence t b c r)

lookup : (t b c fuel r : Nat) (s : Selected t b c fuel r) → nth (answers (labelled t b c fuel)) r ≡ taken s
lookup t b c fuel r (beyond p)   = no-rank t b c fuel r p
lookup t b c fuel r (dear p q)   = too-dear t b c fuel r q
lookup t b c fuel r (chosen p q) = filtered t b c fuel r p q

-- The two reasons for `nothing` differ in what a larger budget does.
later : (t b c r : Nat) → suc r ≤ size t b c → nth (answers (labelled t b c (b + c))) r ≡ just (occurrence t b c r)
later t b c r = unfiltered t b c (b + c) r (≤-refl (b + c))

-- An occurrence has one place at most: wherever the reference returns it, it is there under its rank.
only-place : (t b c fuel r : Nat) (m : occurrence t b c r ∈ answers (labelled t b c fuel)) → index (answers (labelled t b c fuel)) m ≡ r
only-place t b c fuel r m = by (select t b c fuel k) (trans (sym (lookup t b c fuel k (select t b c fuel k))) (nth-index (answers (labelled t b c fuel)) m))
  where
  k = index (answers (labelled t b c fuel)) m
  absent : {A : Set} {x : A} → nothing ≡ just x → ⊥
  absent ()
  by : (s : Selected t b c fuel k) → taken s ≡ just (occurrence t b c r) → k ≡ r
  by (beyond _)   e = ⊥-elim (absent e)
  by (dear _ _)   e = ⊥-elim (absent e)
  by (chosen _ _) e = +-cancel (lowest t b) (cong (λ o → snd (snd o)) (just-injective e))
