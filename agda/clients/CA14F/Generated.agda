{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14F, the way to a generated program. CA11H's query `change` returns the outcome of the
-- reference at every fuel, and each rank is one derivation of its tree, whose price is the charge.
module CA14F.Generated where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst; _≅_; to; from; from-to; to-from)
open import Kics.Runtime using (Outcome; outcome; Exhausted; exhausted; answers; status; join; search; sound; exact; Derivation; _≤_; ≤-refl)
open import CA10F.Closed using (walk; single)
open import CA11E.Price using (price; paid; bought; ≤-antisym)
open import CA11H.Workload using (tied; tree; result)
open import CA11H.Closed using (only-if; closed)
open import CA12D.Numbers
open import CA12D.Interval using (Payment; interval; listed-once)
open import CA12D.Replay using (charge; reference; all-returned; returned≅) renaming (select to test-of; price to cost; price-law to cost-law)
open import CA14F.Lists
open import CA14F.Occurrences using (mapᴼ; labelled; unlabelled)
open import CA14F.Ranked
open import CA14F.Rank

private
  same-walk : {A : Set} (f m : Nat) (K K′ : Nat → Nat → Outcome A) → ((x g : Nat) → K x g ≡ K′ x g) → walk f m K ≡ walk f m K′
  same-walk f       zero    K K′ h = h zero f
  same-walk zero    (suc m) K K′ h = refl
  same-walk (suc f) (suc m) K K′ h = two (h (suc m) f) (same-walk f m K K′ h)
    where
    two : {o o′ p p′ : Outcome _} → o ≡ o′ → p ≡ p′ → join o p ≡ join o′ p′
    two refl refl = refl

  -- The guard of the generated program and the test of the reference.
  same-test : (t k : Nat) (v : Payment) → only-if t k (single v) ≡ test-of (k == t) v
  same-test zero    zero    v = refl
  same-test zero    (suc k) v = refl
  same-test (suc t) zero    v = refl
  same-test (suc t) (suc k) v = same-test t k v

generated : (t b c fuel : Nat) → result tied t b c fuel ≡ reference t b c fuel
generated t b c fuel = trans (closed tied t b c fuel) (same-walk fuel b _ _ λ x g → same-walk g c _ _ λ y _ → same-test t (x + twice y) (x , y))

------------------------------------------------------------------------
-- Derivations

module _ (t b c : Nat) where

  private
    T = tree tied t b c

    finished : Exhausted (status (search (b + c) [] T))
    finished = subst Exhausted (sym (trans (cong status (generated t b c (b + c))) (cong status (all-returned t b c (b + c) (≤-refl (b + c)))))) tt

    exactly : {v : Payment} → v ∈ answers (search (b + c) [] T) ≅ Derivation [] T v
    exactly = exact (b + c) [] T finished

    listed : answers (search (b + c) [] T) ≡ interval t b c
    listed = trans (cong answers (generated t b c (b + c))) (cong answers (all-returned t b c (b + c) (≤-refl (b + c))))

  -- A payment is derived in one way at most.
  one-way : {v : Payment} (d d′ : Derivation [] T v) → d ≡ d′
  one-way {v} d d′ = trans (sym (to-from exactly d)) (trans (cong (to exactly) (one (from exactly d) (from exactly d′))) (to-from exactly d′))
    where
    one : (m n : v ∈ answers (search (b + c) [] T)) → m ≡ n
    one = subst (λ vs → (m n : v ∈ vs) → m ≡ n) (sym listed) (listed-once t b c)

  -- Its price in the generated program is the one calculated from its two numbers.
  price-is : {v : Payment} (d : Derivation [] T v) → price [] T d + t ≡ charge b c v
  price-is {v} d = trans (cong (_+ t) (≤-antisym (price [] T d) (cost t b c v) below above)) (cost-law t b c v solves)
    where
    returned : (f : Nat) → v ∈ answers (search f [] T) → v ∈ answers (reference t b c f)
    returned f = subst (λ o → v ∈ answers o) (generated t b c f)
    there = returned (price [] T d) (fst (bought (price [] T d) [] T d (≤-refl (price [] T d))))
    solves = fst (to (returned≅ t b c (price [] T d)) there)
    above = snd (to (returned≅ t b c (price [] T d)) there)
    here : v ∈ answers (search (cost t b c v) [] T)
    here = subst (λ o → v ∈ answers o) (sym (generated t b c (cost t b c v))) (from (returned≅ t b c (cost t b c v)) (solves , ≤-refl (cost t b c v)))
    below = subst (λ d′ → price [] T d′ ≤ cost t b c v) (one-way (sound (cost t b c v) [] T here) d) (paid (cost t b c v) [] T here)

  -- The derivation at a rank,
  derivation : (r : Nat) → suc r ≤ size t b c → Derivation [] T (payment t b r)
  derivation r p = to exactly (fst (place (answers (search (b + c) [] T)) r (trans (cong (λ vs → nth vs r) listed) (at-rank t b c r p))))

  rank-price : (r : Nat) (p : suc r ≤ size t b c) → price [] T (derivation r p) + t ≡ charged t b c r
  rank-price r p = price-is (derivation r p)

  -- which the generated search returns under that rank, at every fuel that pays for it.
  rank-returned : (fuel r : Nat) (p : suc r ≤ size t b c) → charged t b c r ≤ t + fuel
                → Σ (payment t b r ∈ answers (result tied t b c fuel)) λ m → (index (answers (result tied t b c fuel)) m ≡ r) × (sound fuel [] T m ≡ derivation r p)
  rank-returned fuel r p q = let m , i = place (answers (result tied t b c fuel)) r at in m , i , one-way (sound fuel [] T m) (derivation r p)
    where
    at : nth (answers (result tied t b c fuel)) r ≡ just (payment t b r)
    at = trans (cong (λ o → nth (answers o) r) (trans (generated t b c fuel) (sym (unlabelled t b c fuel))))
      (trans (nth-map snd (answers (labelled t b c fuel)) r) (cong (apply snd) (filtered t b c fuel r p q)))

  -- And at no fuel that doesn't.
  rank-refused : (fuel r : Nat) → suc (t + fuel) ≤ charged t b c r → payment t b r ∈ answers (result tied t b c fuel) → ⊥
  rank-refused fuel r q m = not-above (t + fuel) (≤-trans (suc (t + fuel)) (charged t b c r) (t + fuel) q
    (subst (_≤ t + fuel) (trans (+-comm t (price [] T (sound fuel [] T m))) (price-is (sound fuel [] T m)))
      (+-mono t t (price [] T (sound fuel [] T m)) fuel (≤-refl t) (paid fuel [] T m))))
    where open import CA10E.Budgets using (≤-trans)
