{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12B: when the greatest price of a success may stand for the fuel that
-- finishes the search. The empty convention: without a success the number is 0.
module CA12B.Threshold where

open import Kics.Base
open import Kics.Bag hiding (each)
open import Kics.Runtime
open import CA10E.Budgets using (≤-trans)
open import CA10E.Fuel using (need; enough; needed)
open import CA11E.Price using (price; ≤-antisym)
open import CA12B.Paths
open import CA12B.Greatest

private variable
  A : Set
  v : A

succeeds fails : End A → Bool
succeeds (returned _) = true
succeeds failed       = false
fails    (returned _) = false
fails    failed       = true

-- `nothing` when no path ends so.
dearest-success deepest-failure : Decisions → Tree A → Maybe Nat
dearest-success = most succeeds
deepest-failure = most fails

orZero : Maybe Nat → Nat
orZero nothing  = zero
orZero (just n) = n

-- The candidate: what one gets from the prices of the successes.
by-prices : Decisions → Tree A → Nat
by-prices δ t = orZero (dearest-success δ t)

private
  returns-something : (e : End A) → True (succeeds e) → Σ A λ v → Returns v e
  returns-something (returned w) _ = w , refl

  returns-succeeds : (e : End A) → Returns v e → True (succeeds e)
  returns-succeeds (returned _) _ = tt

  failure : (e : End A) → Fails e → True (fails e)
  failure failed _ = tt

  failure⁻ : (e : End A) → True (fails e) → Fails e
  failure⁻ failed _ = tt

  bounded : {P : Set} {W : P → Set} {f : P → Nat} (m : Maybe Nat) → IsGreatest W f m → (p : P) → W p → f p ≤ orZero m
  bounded nothing  g p w = ⊥-elim (g p w)
  bounded (just m) g p w = fst g p w

-- What the two maxima say, in terms of derivations and of failing paths.
price≤ : (δ : Decisions) (t : Tree A) (d : Derivation δ t v) → price δ t d ≤ by-prices δ t
price≤ δ t d = let p , e = path δ t d in
  subst (_≤ by-prices δ t) (fresh-price δ t d) (bounded (dearest-success δ t) (most-greatest succeeds δ t) p (returns-succeeds (end δ t p) e))

DearestSuccess : (δ : Decisions) (t : Tree A) → Maybe Nat → Set
DearestSuccess {A} δ t nothing  = (v : A) → Derivation δ t v → ⊥
DearestSuccess {A} δ t (just m) = ((v : A) (d : Derivation δ t v) → price δ t d ≤ m) × Σ A λ v → Σ (Derivation δ t v) λ d → price δ t d ≡ m

dearest-is : (δ : Decisions) (t : Tree A) → DearestSuccess δ t (dearest-success δ t)
dearest-is {A} δ t = as-derivations (dearest-success δ t) (most-greatest succeeds δ t)
  where
  as-derivations : (m : Maybe Nat) → IsGreatest (Wanted succeeds δ t) (fresh δ t) m → DearestSuccess δ t m
  as-derivations nothing  g v d = let p , e = path δ t d in g p (returns-succeeds (end δ t p) e)
  as-derivations (just m) (g , p , w , k) =
    (λ v d → let q , e = path δ t d in subst (_≤ m) (fresh-price δ t d) (g q (returns-succeeds (end δ t q) e)))
    , (let v , e = returns-something (end δ t p) w in v , derived δ t p e , trans (price-fresh δ t p e) k)

failing≤ : (δ : Decisions) (t : Tree A) (p : Terminal δ t) → Fails (end δ t p) → fresh δ t p ≤ orZero (deepest-failure δ t)
failing≤ δ t p f = bounded (deepest-failure δ t) (most-greatest fails δ t) p (failure (end δ t p) f)

by-prices≤need : (δ : Decisions) (t : Tree A) → by-prices δ t ≤ need δ t
by-prices≤need δ t = least (dearest-success δ t) (most-greatest succeeds δ t)
  where
  least : (m : Maybe Nat) → IsGreatest (Wanted succeeds δ t) (fresh δ t) m → orZero m ≤ need δ t
  least nothing  g = tt
  least (just m) (_ , p , _ , e) = subst (_≤ need δ t) e (fresh≤need δ t p)

------------------------------------------------------------------------
-- What a threshold must do, for the status that Kics.Runtime reports

record Finishing (δ : Decisions) (t : Tree A) (k : Nat) : Set where
  field
    finished : (n : Nat) → k ≤ n → Exhausted (status (search n δ t))
    only     : (n : Nat) → Exhausted (status (search n δ t)) → k ≤ n
open Finishing public

need-finishing : (δ : Decisions) (t : Tree A) → Finishing δ t (need δ t)
need-finishing δ t = record { finished = λ n → enough n δ t ; only = λ n → needed n δ t }

finishing-need : (δ : Decisions) (t : Tree A) (k : Nat) → Finishing δ t k → k ≡ need δ t
finishing-need δ t k h = ≤-antisym k (need δ t) (only h (need δ t) (enough (need δ t) δ t (≤-refl (need δ t))))
                                                (needed k δ t (finished h k (≤-refl k)))

-- The condition: no failing path is deeper than the dearest success.
FailuresWithin : (δ : Decisions) (t : Tree A) → Nat → Set
FailuresWithin δ t k = (p : Terminal δ t) → Fails (end δ t p) → fresh δ t p ≤ k

within→need : (δ : Decisions) (t : Tree A) → FailuresWithin δ t (by-prices δ t) → by-prices δ t ≡ need δ t
within→need δ t h = ≤-antisym (by-prices δ t) (need δ t) (by-prices≤need δ t)
  (subst (_≤ by-prices δ t) (deepest-need δ t) (each (deepest δ t) (end δ t (deepest δ t)) refl))
  where
  each : (p : Terminal δ t) (e : End _) → end δ t p ≡ e → fresh δ t p ≤ by-prices δ t
  each p (returned v) k = subst (_≤ by-prices δ t) (price-fresh δ t p r) (price≤ δ t (derived δ t p r))
    where r = subst (Returns v) (sym k) refl
  each p failed       k = h p (subst Fails (sym k) tt)

-- Sufficient and necessary.
sufficient : (δ : Decisions) (t : Tree A) → FailuresWithin δ t (by-prices δ t) → Finishing δ t (by-prices δ t)
sufficient δ t h = subst (Finishing δ t) (sym (within→need δ t h)) (need-finishing δ t)

necessary : (δ : Decisions) (t : Tree A) → Finishing δ t (by-prices δ t) → FailuresWithin δ t (by-prices δ t)
necessary δ t h p _ = subst (fresh δ t p ≤_) (sym (finishing-need δ t _ h)) (fresh≤need δ t p)

-- The same as one comparison of two computed numbers.
compared→within : (δ : Decisions) (t : Tree A) → orZero (deepest-failure δ t) ≤ by-prices δ t → FailuresWithin δ t (by-prices δ t)
compared→within δ t h p f = ≤-trans (fresh δ t p) _ _ (failing≤ δ t p f) h

within→compared : (δ : Decisions) (t : Tree A) → FailuresWithin δ t (by-prices δ t) → orZero (deepest-failure δ t) ≤ by-prices δ t
within→compared δ t h = least (deepest-failure δ t) (most-greatest fails δ t)
  where
  least : (m : Maybe Nat) → IsGreatest (Wanted fails δ t) (fresh δ t) m → orZero m ≤ by-prices δ t
  least nothing  g = tt
  least (just m) (_ , p , w , e) = subst (_≤ by-prices δ t) e (h p (failure⁻ (end δ t p) w))

-- With a success somewhere: each failing path has a success at least as dear.
Matched : (δ : Decisions) (t : Tree A) → Set
Matched {A} δ t = (p : Terminal δ t) → Fails (end δ t p) → Σ A λ v → Σ (Derivation δ t v) λ d → fresh δ t p ≤ price δ t d

matched→within : (δ : Decisions) (t : Tree A) → Matched δ t → FailuresWithin δ t (by-prices δ t)
matched→within δ t h p f = let _ , d , q = h p f in ≤-trans (fresh δ t p) _ _ q (price≤ δ t d)

within→matched : (δ : Decisions) (t : Tree A) → Derivation δ t v → FailuresWithin δ t (by-prices δ t) → Matched δ t
within→matched {v = v} δ t d h p f = attained (dearest-success δ t) (dearest-is δ t) (h p f)
  where
  attained : (m : Maybe Nat) → DearestSuccess δ t m → fresh δ t p ≤ orZero m → Σ _ λ v → Σ (Derivation δ t v) λ d → fresh δ t p ≤ price δ t d
  attained nothing  g             q = ⊥-elim (g v d)
  attained (just m) (_ , w , c , e) q = w , c , subst (fresh δ t p ≤_) (sym e) q

-- Without a success the number is 0, and right only for a tree that needs nothing:
-- after the choices that are decided already, it fails at once.
barren-by-prices : (δ : Decisions) (t : Tree A) → ((v : A) → Derivation δ t v → ⊥) → by-prices δ t ≡ 0
barren-by-prices δ t h = none (dearest-success δ t) (dearest-is δ t)
  where
  none : (m : Maybe Nat) → DearestSuccess δ t m → orZero m ≡ 0
  none nothing  g = refl
  none (just m) (_ , v , d , _) = ⊥-elim (h v d)

barren-finishing : (δ : Decisions) (t : Tree A) → ((v : A) → Derivation δ t v → ⊥) → Finishing δ t (by-prices δ t) → need δ t ≡ 0
barren-finishing δ t h f = trans (sym (finishing-need δ t _ f)) (barren-by-prices δ t h)

barren-finishing⁻ : (δ : Decisions) (t : Tree A) → ((v : A) → Derivation δ t v → ⊥) → need δ t ≡ 0 → Finishing δ t (by-prices δ t)
barren-finishing⁻ δ t h e = subst (Finishing δ t) (trans e (sym (barren-by-prices δ t h))) (need-finishing δ t)

-- What is always right: both maxima. So `need` is all that failures add to prices.
need-both : (δ : Decisions) (t : Tree A) → need δ t ≡ max (by-prices δ t) (orZero (deepest-failure δ t))
need-both {A} δ t = ≤-antisym (need δ t) _
  (subst (_≤ max s f) (deepest-need δ t) (each (deepest δ t) (end δ t (deepest δ t)) refl))
  (larger (max-is s f))
  where
  s = by-prices δ t
  f = orZero (deepest-failure δ t)
  each : (p : Terminal δ t) (e : End A) → end δ t p ≡ e → fresh δ t p ≤ max s f
  each p (returned v) k = ≤-trans (fresh δ t p) s _ (subst (_≤ s) (price-fresh δ t p r) (price≤ δ t (derived δ t p r))) (≤-maxˡ s f)
    where r = subst (Returns v) (sym k) refl
  each p failed       k = ≤-trans (fresh δ t p) f _ (failing≤ δ t p (subst Fails (sym k) tt)) (≤-maxʳ s f)
  failure≤need : (m : Maybe Nat) → IsGreatest (Wanted fails δ t) (fresh δ t) m → orZero m ≤ need δ t
  failure≤need nothing  g = tt
  failure≤need (just m) (_ , p , _ , e) = subst (_≤ need δ t) e (fresh≤need δ t p)
  larger : (max s f ≡ s) ⊎ (max s f ≡ f) → max s f ≤ need δ t
  larger (inl e) = subst (_≤ need δ t) (sym e) (by-prices≤need δ t)
  larger (inr e) = subst (_≤ need δ t) (sym e) (failure≤need (deepest-failure δ t) (most-greatest fails δ t))
