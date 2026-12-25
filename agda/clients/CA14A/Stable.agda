{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14A, the main result: the certificate holds exactly when no larger budget
-- returns one more occurrence. New occurrences are counted as positions, so a second
-- copy of an old answer is one too.
module CA14A.Stable where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA10E.Budgets using (≤-trans; nothing-dropped)
open import CA10E.Fuel using (within; within-reads; sound-injective)
open import CA11E.Price using (price; bought)
open import CA12A.Layers
open import CA12A.Account renaming (within to costs-within)
open import CA12A.Ranked using (divided; readˡ; paidˡ; waiting-price; resumed)
open import CA14A.Harmless

private variable
  A : Set
  v : A

------------------------------------------------------------------------
-- The certificate, item by item, and for the derivations behind the layer together

Nothing-behind : Layer A → Set
Nothing-behind {A} F = {v : A} → Behind F v → ⊥

harmless→nothing : (F : Layer A) → Harmless F → Nothing-behind F
harmless→nothing (item δ t ∷ F) (h , hs) (inl d) = h d
harmless→nothing (item δ t ∷ F) (h , hs) (inr b) = harmless→nothing F hs b

nothing→harmless : (F : Layer A) → Nothing-behind F → Harmless F
nothing→harmless []             n = tt
nothing→harmless (item δ t ∷ F) n = (λ d → n (inl d)) , nothing→harmless F (λ b → n (inr b))

------------------------------------------------------------------------
-- When a derivation behind a layer is returned: at its cost there, and not before

private
  too-much : (f k : Nat) → suc f + k ≤ f → ⊥
  too-much (suc f) k p = too-much f k p

arrives : (g : Nat) (F : Layer A) (b : Behind F v) → cost F b ≤ g → Σ (v ∈ found (layers g F)) λ x → to (accounted g F) (inl x) ≡ b
arrives {v = v} g F b p = side (from (accounted g F) b) (to-from (accounted g F) b)
  where
  side : (x : Split (layers g F) v) → to (accounted g F) x ≡ b → Σ (v ∈ found (layers g F)) λ x → to (accounted g F) (inl x) ≡ b
  side (inl x) e = x , e
  side (inr c) e = ⊥-elim (too-much g _ (subst (_≤ g) (trans (cong (cost F) (sym e)) (beyond g F c)) p))

------------------------------------------------------------------------
-- The certificate and silence at every budget

Silent : Layer A → Set
Silent {A} F = (g : Nat) {v : A} → v ∈ found (layers g F) → ⊥

harmless→silent : (F : Layer A) → Harmless F → Silent F
harmless→silent F h g x = harmless→nothing F h (to (accounted g F) (inl x))

silent→harmless : (F : Layer A) → Silent F → Harmless F
silent→harmless F s = nothing→harmless F λ b → s (cost F b) (fst (arrives (cost F b) F b (≤-refl (cost F b))))

-- What waits later came from what waits now, so evidence given once lasts.
lasts : (g : Nat) (F : Layer A) → Harmless F → Harmless (waiting (layers g F))
lasts g F h = nothing→harmless (waiting (layers g F)) λ b → harmless→nothing F h (to (accounted g F) (inr b))

------------------------------------------------------------------------
-- The list of answers, for a state of the search

empty : (xs : List A) → ({v : A} → v ∈ xs → ⊥) → xs ≡ []
empty []       n = refl
empty (x ∷ xs) n = ⊥-elim (n (inl refl))

private
  ++-[] : (xs : List A) → xs ++ [] ≡ xs
  ++-[] []       = refl
  ++-[] (x ∷ xs) = cong (x ∷_) (++-[] xs)

  tail : List A → List A
  tail []       = []
  tail (_ ∷ xs) = xs

  -- By position: nothing can be appended without a trace, not even a copy.
  nothing-added : (xs : List A) {ys : List A} → xs ++ ys ≡ xs → ys ≡ []
  nothing-added []       e = e
  nothing-added (x ∷ xs) e = nothing-added xs (cong tail e)

  at-empty : {xs : List A} → xs ≡ [] → v ∈ xs → ⊥
  at-empty refl ()

Final : State A → Set
Final s = (g : Nat) → found (resume g s) ≡ found s

harmless→final : (s : State A) → Harmless (waiting s) → Final s
harmless→final s h g = trans (cong (found s ++_) (empty _ (harmless→silent (waiting s) h g))) (++-[] (found s))

final→harmless : (s : State A) → Final s → Harmless (waiting s)
final→harmless s k = silent→harmless (waiting s) λ g → at-empty (nothing-added (found s) (k g))

-- Any number of further resumes, with any budgets
resumes : List Nat → State A → State A
resumes []       s = s
resumes (g ∷ gs) s = resumes gs (resume g s)

all-final : (gs : List Nat) (s : State A) → Harmless (waiting s) → (found (resumes gs s) ≡ found s) × Harmless (waiting (resumes gs s))
all-final []       s h = refl , h
all-final (g ∷ gs) s h = let e , k = all-final gs (resume g s) (lasts g (waiting s) h) in trans e (harmless→final s h g) , k

------------------------------------------------------------------------
-- For one tree: the certificate at budget f says that f pays for every success

private
  pays-or-not : (f : Nat) (n k : Nat) → n ≡ suc f + k → n ≤ f → ⊥
  pays-or-not f n k e p = too-much f k (subst (_≤ f) e p)

module _ {A : Set} (f : Nat) (δ : Decisions) (t : Tree A) where

  Left : Layer A
  Left = waiting (layers f (start δ t))

  All-paid : Set
  All-paid = {v : A} (d : Derivation δ t v) → price δ t d ≤ f

  -- Every derivation is behind a returned position, so it was paid for.
  all-returned : Harmless Left → {v : A} → v ∈ answers (ranked f δ t) ≅ Derivation δ t v
  all-returned h = iso inl (λ { (inl x) → x ; (inr b) → ⊥-elim (harmless→nothing Left h b) }) (λ _ → refl)
                       (λ { (inl x) → refl ; (inr b) → ⊥-elim (harmless→nothing Left h b) }) ∘≅ divided f δ t

  harmless→paid : Harmless Left → All-paid
  harmless→paid h d = subst (λ d → price δ t d ≤ f) (to-from (all-returned h) d) (paidˡ f δ t (from (all-returned h) d))

  paid→harmless : All-paid → Harmless Left
  paid→harmless p = nothing→harmless Left λ b → pays-or-not f _ _ (waiting-price f δ t b) (p (to (divided f δ t) (inr b)))

  -- So the budgets above f all give the same answers, in the same order.
  same-ranked : Harmless Left → (g : Nat) → answers (ranked (suc (f + g)) δ t) ≡ answers (ranked f δ t)
  same-ranked h g = trans (cong found (sym (resumed f g (start δ t)))) (harmless→final (layers f (start δ t)) h g)

  same-ranked⁻ : ((g : Nat) → answers (ranked (suc (f + g)) δ t) ≡ answers (ranked f δ t)) → Harmless Left
  same-ranked⁻ k = final→harmless (layers f (start δ t)) λ g → trans (cong found (resumed f g (start δ t))) (k g)

  -- The depth-first search of Kics.Runtime is settled by the same evidence.
  same-searched : Harmless Left → (m : Nat) → f ≤ m → answers (search f δ t) ≡ answers (search m δ t)
  same-searched h m p = nothing-dropped (within f m p δ t) λ y →
    let x , e = bought f δ t (sound m δ t y) (harmless→paid h (sound m δ t y))
    in x , sound-injective m δ t _ y (trans (within-reads f m p δ t x) e)

  -- One unit more: what `resume 0` adds are the successes of price f + 1, and only those.
  next-unit : {v : A} (x : v ∈ found (layers zero Left)) → price δ t (to (divided f δ t) (inr (to (accounted zero Left) (inl x)))) ≡ suc f
  next-unit x = trans (waiting-price f δ t b) (cong suc (trans (cong (f +_) (free (cost Left b) (costs-within zero Left x))) (+-zero f)))
    where
    b = to (accounted zero Left) (inl x)
    free : (n : Nat) → n ≤ 0 → n ≡ 0
    free zero p = refl
    +-zero : (n : Nat) → n + 0 ≡ n
    +-zero zero    = refl
    +-zero (suc n) = cong suc (+-zero n)

  next-unit⁻ : {v : A} (b : Behind Left v) → price δ t (to (divided f δ t) (inr b)) ≡ suc f → v ∈ found (layers zero Left)
  next-unit⁻ b e = fst (arrives zero Left b (rest f _ (trans (sym (waiting-price f δ t b)) e)))
    where
    rest : (f k : Nat) → suc f + k ≡ suc f → k ≤ 0
    rest f k e = none f k (cong (λ { zero → zero ; (suc n) → n }) e)
      where
      none : (f k : Nat) → f + k ≡ f → k ≤ 0
      none zero    k e = subst (_≤ 0) (sym e) tt
      none (suc f) k e = none f k (cong (λ { zero → zero ; (suc n) → n }) e)
