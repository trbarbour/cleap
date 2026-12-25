{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14C, what a solver must supply to stand in for the search of a program, and
-- what a client may then conclude. No solver is given here.
module CA14C.Contract where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Paths
open import CA14C.Order
open import CA14C.Project

private variable
  A B : Set

-- The solver sees the number of bits and the conjunction. It lists rows.
Solver : Set
Solver = (n : Nat) → Guards n → List (Bits n)

-- Every satisfying row at one position, and no other row
Exact : Solver → Set
Exact s = (n : Nat) (gs : Guards n) (ρ : Bits n) → ρ ∈ s n gs ≅ Sat n ρ gs

-- The same list as `models`
InOrder : Solver → Set
InOrder s = (n : Nat) (gs : Guards n) → s n gs ≡ models n gs

in-order→exact : (s : Solver) → InOrder s → Exact s
in-order→exact s o n gs ρ = subst (λ xs → ρ ∈ xs ≅ Sat n ρ gs) (sym (o n gs)) (models-once n gs ρ)

------------------------------------------------------------------------
-- A one-to-one correspondence of positions also gives equal lengths

private
  without : {x : A} (ys : List A) → x ∈ ys → List A
  without (y ∷ ys) (inl _) = ys
  without (y ∷ ys) (inr p) = y ∷ without ys p

  shorter : {x : A} (ys : List A) (p : x ∈ ys) → size ys ≡ suc (size (without ys p))
  shorter (y ∷ ys) (inl _) = refl
  shorter (y ∷ ys) (inr p) = cong suc (shorter ys p)

  put : {x v : A} (ys : List A) (p : x ∈ ys) → v ∈ without ys p → v ∈ ys
  put (y ∷ ys) (inl _) q       = inr q
  put (y ∷ ys) (inr p) (inl e) = inl e
  put (y ∷ ys) (inr p) (inr q) = inr (put ys p q)

  -- Another position is the removed one, or it is still there.
  apart : {x v : A} (ys : List A) (p : x ∈ ys) (q : v ∈ ys)
        → (Σ (x ≡ v) λ e → subst (_∈ ys) e p ≡ q) ⊎ (Σ (v ∈ without ys p) λ r → put ys p r ≡ q)
  apart (y ∷ ys) (inl refl) (inl refl) = inl (refl , refl)
  apart (y ∷ ys) (inl e)    (inr q)    = inr (q , refl)
  apart (y ∷ ys) (inr p)    (inl e)    = inr (inl e , refl)
  apart (y ∷ ys) (inr p)    (inr q)    with apart ys p q
  ... | inl (refl , e) = inl (refl , cong inr e)
  ... | inr (r , e)    = inr (inr r , cong inr e)

  no-longer : (xs ys : List A) (f : {v : A} → v ∈ xs → v ∈ ys) → ({v : A} (p q : v ∈ xs) → f p ≡ f q → p ≡ q) → size xs ≤ size ys
  no-longer []       ys f inj = tt
  no-longer (x ∷ xs) ys f inj = subst (suc (size xs) ≤_) (sym (shorter ys at)) (no-longer xs (without ys at) (λ m → fst (moved m)) again)
    where
    at = f (inl refl)
    ne : {v : _} (m : v ∈ xs) (e : x ≡ v) → subst (_∈ ys) e at ≡ f (inr m) → ⊥
    ne m refl e with inj (inl refl) (inr m) e
    ... | ()
    moved : {v : _} (m : v ∈ xs) → Σ (v ∈ without ys at) λ r → put ys at r ≡ f (inr m)
    moved m with apart ys at (f (inr m))
    ... | inl (e , same) = ⊥-elim (ne m e same)
    ... | inr r          = r
    strip : {v : _} {p q : v ∈ xs} → _≡_ {A = v ∈ (x ∷ xs)} (inr p) (inr q) → p ≡ q
    strip {p = p} = cong λ { (inl _) → p ; (inr r) → r }
    again : {v : _} (p q : v ∈ xs) → fst (moved p) ≡ fst (moved q) → p ≡ q
    again p q e = strip (inj (inr p) (inr q) (trans (sym (snd (moved p))) (trans (cong (put ys at) e) (snd (moved q)))))

  antisym : (m n : Nat) → m ≤ n → n ≤ m → m ≡ n
  antisym zero    zero    p q = refl
  antisym (suc m) (suc n) p q = cong suc (antisym m n p q)

same-size : (xs ys : List A) → ({v : A} → v ∈ xs ≅ v ∈ ys) → size xs ≡ size ys
same-size xs ys e = antisym _ _
  (no-longer xs ys (to e) (λ p q r → trans (sym (from-to e p)) (trans (cong (from e) r) (from-to e q))))
  (no-longer ys xs (from e) (λ p q r → trans (sym (to-from e p)) (trans (cong (to e) r) (to-from e q))))

------------------------------------------------------------------------
-- What follows, for distinct keys that are open and fuel for every draw

module _ (s : Solver) (n : Nat) (δ : Decisions) (ks : Keys n) (d : Distinct n ks) (u : Undecided n δ ks) (gs : Guards n)
         (f : Nat) (enough : n ≤ f) (g : Bits n → A) where

  -- From an exact solver: the same occurrences, for any result made from the row
  same-bag : Exact s → (v : A) → v ∈ map g (s n gs) ≅ v ∈ answers (search f δ (program n ks gs g))
  same-bag x v = map-in g (s n gs) v ∘≅ Σ≅ (λ ρ → ×≅ (x n gs ρ ∘≅ back (models-once n gs ρ)) id≅) ∘≅ back (map-in g (models n gs) v) ∘≅
    subst (λ xs → v ∈ map g (models n gs) ≅ v ∈ xs) (sym (cong answers (ordered n δ ks d u gs g f enough))) id≅
    where
    back : {P Q : Set} → P ≅ Q → Q ≅ P
    back e = iso (from e) (to e) (to-from e) (from-to e)

  -- So the same number of them
  same-number : Exact s → size (map g (s n gs)) ≡ size (answers (search f δ (program n ks gs g)))
  same-number x = same-size _ _ λ {v} → same-bag x v

  -- From one that also keeps the order: the whole outcome
  same-outcome : InOrder s → search f δ (program n ks gs g) ≡ outcome (map g (s n gs)) exhausted
  same-outcome o = trans (ordered n δ ks d u gs g f enough) (cong (λ xs → outcome (map g xs) exhausted) (sym (o n gs)))

-- With less fuel the outcome is [] and cut, whatever the solver found (`Order.short`).
-- So a client that must reproduce the status has to compare the fuel with `n` itself.
≤-or-more : (n f : Nat) → (n ≤ f) ⊎ (suc f ≤ n)
≤-or-more zero    f       = inl tt
≤-or-more (suc n) zero    = inr tt
≤-or-more (suc n) (suc f) = ≤-or-more n f

at-fuel : {n f : Nat} → (n ≤ f) ⊎ (suc f ≤ n) → List A → Outcome A
at-fuel (inl _) xs = outcome xs exhausted
at-fuel (inr _) xs = outcome [] cut

same-at-every-fuel : (s : Solver) → InOrder s → (n : Nat) (δ : Decisions) (ks : Keys n) → Distinct n ks → Undecided n δ ks
                   → (gs : Guards n) (g : Bits n → A) (f : Nat)
                   → search f δ (program n ks gs g) ≡ at-fuel {n = n} {f} (≤-or-more n f) (map g (s n gs))
same-at-every-fuel s o n δ ks d u gs g f = go (≤-or-more n f)
  where
  go : (c : (n ≤ f) ⊎ (suc f ≤ n)) → search f δ (program n ks gs g) ≡ at-fuel {n = n} {f} c (map g (s n gs))
  go (inl p) = same-outcome s n δ ks d u gs f p g o
  go (inr p) = short n δ ks d u gs g f p
