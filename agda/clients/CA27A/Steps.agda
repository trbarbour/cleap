{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27A: one check of the solver, for any budget. If one valuation satisfies all that
-- the check looks at, the check ends with a store that knows it, and owes the rest. If a
-- constraint contradicts what the store knows, the check refutes when it comes to it.
-- Both say how many constraints were looked at.
module CA27A.Steps where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime using (_≤_)
open import CA13H.Language
open import CA13H.Store
open import CA13H.Query using (run; run-rest)
open import CA15E.Prune
open import CA25A.Twins using (count-of)

-- What a check with the budget `k` looks at, and what it leaves
first rest : {B : Set} → Nat → List B → List B
first zero    xs       = []
first (suc k) []       = []
first (suc k) (x ∷ xs) = x ∷ first k xs
rest zero    xs       = xs
rest (suc k) []       = []
rest (suc k) (_ ∷ xs) = rest k xs

module _ (n : Nat) where

  -- A check that passes: `c` is its result. It owes `ds`. The store after it has `ρ`, and
  -- all its valuations have `P`.
  record Passed (ρ : Val n) (P : Val n → Set) (ds : Problem n) (c : Checked n) : Set where
    constructor passed
    field
      after    : Store n
      ends-as  : c ≡ open-as (known after ds)
      possible : In n ρ after
      keeps    : (τ : Val n) → In n τ after → P τ

  -- What the check looks at is satisfied by `ρ`.
  pass : (k : Nat) (ρ : Val n) (σ : Store n) (cs : Problem n) → In n ρ σ → All n ρ (first k cs)
       → Passed ρ (λ τ → In n τ σ × All n τ (first k cs)) (rest k cs) (result (run n k σ cs))
  pass zero    ρ σ []       m _       = passed σ refl m λ τ i → i , tt
  pass (suc k) ρ σ []       m _       = passed σ refl m λ τ i → i , tt
  pass zero    ρ σ (_ ∷ _)  m _       = passed σ refl m λ τ i → i , tt
  pass (suc k) ρ σ (c ∷ cs) m (s , a) = by (tell n σ c) (tell-exact n σ c)
    where
    by : (r : Maybe (Store n)) → Exact n r (λ τ → In n τ σ × Sat n τ c)
       → Passed ρ (λ τ → In n τ σ × (Sat n τ c × All n τ (first k cs))) (rest k cs) (result (run-rest n k r cs))
    by nothing  e = ⊥-elim (e ρ (m , s))
    by (just τ) e = let passed σ′ x z w = pass k ρ τ cs (snd (e ρ) (m , s)) a in
      passed σ′ x z λ υ i → let p , q = w υ i ; u , v = fst (e υ) p in u , v , q

  -- It looks at as many constraints as it may, if there are enough.
  looks-all : (k : Nat) (ρ : Val n) (σ : Store n) (cs : Problem n) → k ≤ count-of cs → In n ρ σ → All n ρ (first k cs) → looks n k σ cs ≡ k
  looks-all zero    ρ σ []       _ m _       = refl
  looks-all zero    ρ σ (_ ∷ _)  _ m _       = refl
  looks-all (suc k) ρ σ (c ∷ cs) h m (s , a) = by (tell n σ c) (tell-exact n σ c)
    where
    by : (r : Maybe (Store n)) → Exact n r (λ τ → In n τ σ × Sat n τ c) → suc (looks-rest n k r cs) ≡ suc k
    by nothing  e = ⊥-elim (e ρ (m , s))
    by (just τ) e = cong suc (looks-all k ρ τ cs h (snd (e ρ) (m , s)) a)

  -- A check that refutes at the constraint `d`, after the constraints `cs`. `d` contradicts
  -- the store or one of them.
  refute : (k : Nat) (ρ : Val n) (σ : Store n) (cs ds : Problem n) (d : Atom n) → suc (count-of cs) ≤ k → In n ρ σ → All n ρ cs
         → ((τ : Val n) → In n τ σ → All n τ cs → Sat n τ d → ⊥)
         → (result (run n k σ (cs ++ d ∷ ds)) ≡ refuted) × (looks n k σ (cs ++ d ∷ ds) ≡ suc (count-of cs))
  refute (suc k) ρ σ []       ds d _ m _       no = by (tell n σ d) (tell-finds n σ d λ τ i → no τ i tt)
    where
    by : (r : Maybe (Store n)) → r ≡ nothing → (result (run-rest n k r ds) ≡ refuted) × (suc (looks-rest n k r ds) ≡ 1)
    by nothing  _ = refl , refl
    by (just _) ()
  refute (suc k) ρ σ (c ∷ cs) ds d h m (s , a) no = by (tell n σ c) (tell-exact n σ c)
    where
    by : (r : Maybe (Store n)) → Exact n r (λ τ → In n τ σ × Sat n τ c)
       → (result (run-rest n k r (cs ++ d ∷ ds)) ≡ refuted) × (suc (looks-rest n k r (cs ++ d ∷ ds)) ≡ suc (suc (count-of cs)))
    by nothing  e = ⊥-elim (e ρ (m , s))
    by (just τ) e = let x , y = refute k ρ τ cs ds d h (snd (e ρ) (m , s)) a (λ υ i b → let u , v = fst (e υ) i in no υ u (v , b)) in x , cong suc y
