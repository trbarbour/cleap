{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12B: what a budget misses, with evidence for each verdict. A cut may have
-- lost an answer, or only paths that fail. In the second case the list is complete,
-- and that is a fact about the tree: the status alone doesn't tell the two apart.
module CA12B.Diagnosis where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import CA10E.Budgets using (≤-trans)
open import CA10E.Fuel using (need; enough; needed; searched)
open import CA11E.Price using (price; searched-priced; admitted; returned→paid; ≤-prop)
open import CA12B.Paths
open import CA12B.Greatest
open import CA12B.Threshold

private variable
  A : Set
  v : A

compare : (m n : Nat) → (m ≤ n) ⊎ (suc n ≤ m)
compare zero    n       = inl tt
compare (suc m) zero    = inr tt
compare (suc m) (suc n) = compare m n

private
  not-both : (m n : Nat) → m ≤ n → suc n ≤ m → ⊥
  not-both (suc m) (suc n) p q = not-both m n p q

-- A path that takes more than the budget. It exists exactly when the search is cut.
Missed : (n : Nat) (δ : Decisions) (t : Tree A) → Set
Missed n δ t = Σ (Terminal δ t) λ p → suc n ≤ fresh δ t p

missed→cut : (n : Nat) (δ : Decisions) (t : Tree A) → Missed n δ t → status (search n δ t) ≡ cut
missed→cut n δ t (p , q) = is-cut (status (search n δ t)) λ e →
  not-both (need δ t) n (needed n δ t e) (≤-trans (suc n) (fresh δ t p) (need δ t) q (fresh≤need δ t p))
  where
  is-cut : (s : Status) → (Exhausted s → ⊥) → s ≡ cut
  is-cut exhausted h = ⊥-elim (h tt)
  is-cut cut       h = refl

covered-or-missed : (n : Nat) (δ : Decisions) (t : Tree A) → Exhausted (status (search n δ t)) ⊎ Missed n δ t
covered-or-missed n δ t with compare (need δ t) n
... | inl h = inl (enough n δ t h)
... | inr h = inr (deepest δ t , subst (suc n ≤_) (sym (deepest-need δ t)) h)

covered : (n : Nat) (δ : Decisions) (t : Tree A) → Exhausted (status (search n δ t)) → (p : Terminal δ t) → fresh δ t p ≤ n
covered n δ t e p = ≤-trans (fresh δ t p) (need δ t) n (fresh≤need δ t p) (needed n δ t e)

covered⁻ : (n : Nat) (δ : Decisions) (t : Tree A) → ((p : Terminal δ t) → fresh δ t p ≤ n) → Exhausted (status (search n δ t))
covered⁻ n δ t h = enough n δ t (subst (_≤ n) (deepest-need δ t) (h (deepest δ t)))

------------------------------------------------------------------------
-- When every success is paid for, the list is complete, whatever the status

paid-complete : (n : Nat) (δ : Decisions) (t : Tree A) → by-prices δ t ≤ n → v ∈ answers (search n δ t) ≅ Derivation δ t v
paid-complete n δ t h = admitted (searched-priced δ t) n ∘≅ iso fst (λ d → d , within d) (λ { (d , p) → cong (d ,_) (≤-prop (price δ t d) n _ p) }) (λ _ → refl)
  where
  within : (d : Derivation δ t v) → price δ t d ≤ n
  within d = ≤-trans (price δ t d) (by-prices δ t) n (price≤ δ t d) h

------------------------------------------------------------------------
-- The three verdicts

data Diagnosis {A : Set} (n : Nat) (δ : Decisions) (t : Tree A) : Set where
  all-covered     : Exhausted (status (search n δ t)) → Diagnosis n δ t
  misses-answer   : (v : A) (d : Derivation δ t v) → suc n ≤ price δ t d
                  → (Σ (v ∈ answers (search n δ t)) (λ x → sound n δ t x ≡ d) → ⊥) → Diagnosis n δ t
  misses-failures : (p : Terminal δ t) → Fails (end δ t p) → suc n ≤ fresh δ t p
                  → ({v : A} → v ∈ answers (search n δ t) ≅ Derivation δ t v) → Diagnosis n δ t

diagnose : (n : Nat) (δ : Decisions) (t : Tree A) → Diagnosis n δ t
diagnose {A} n δ t with compare (by-prices δ t) n
... | inr h = dear (dearest-success δ t) (dearest-is δ t) h
  where
  dear : (m : Maybe Nat) → DearestSuccess δ t m → suc n ≤ orZero m → Diagnosis n δ t
  dear (just m) (_ , v , d , e) q =
    let q′ = subst (suc n ≤_) (sym e) q
    in misses-answer v d q′ λ r → not-both (price δ t d) n (returned→paid (searched-priced δ t) n d r) q′
... | inl h = rest (deepest δ t) (deepest-need δ t) (end δ t (deepest δ t)) refl (compare (need δ t) n)
  where
  rest : (p : Terminal δ t) → fresh δ t p ≡ need δ t → (e : End A) → end δ t p ≡ e → (need δ t ≤ n) ⊎ (suc n ≤ need δ t) → Diagnosis n δ t
  rest p k e            f (inl c) = all-covered (enough n δ t c)
  rest p k failed       f (inr c) = misses-failures p (subst Fails (sym f) tt) (subst (suc n ≤_) (sym k) c) (paid-complete n δ t h)
  rest p k (returned v) f (inr c) = ⊥-elim (not-both (price δ t d) n (≤-trans (price δ t d) _ n (price≤ δ t d) h)
                                                    (subst (suc n ≤_) (sym (trans (price-fresh δ t p r) k)) c))
    where
    r = subst (Returns v) (sym f) refl
    d = derived δ t p r

-- As text for a reader: the decisions of the path that was missed, the last first.
data Shown (A : Set) : Set where
  all-done     : Shown A
  answer-lost  : A → Decisions → Shown A
  failure-left : Decisions → Shown A

shown : {n : Nat} {δ : Decisions} {t : Tree A} → Diagnosis n δ t → Shown A
shown (all-covered _)                         = all-done
shown {δ = δ} {t} (misses-answer v d _ _)     = answer-lost v (asked δ t (fst (path δ t d)))
shown {δ = δ} {t} (misses-failures p _ _ _)   = failure-left (asked δ t p)
