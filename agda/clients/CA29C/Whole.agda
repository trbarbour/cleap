{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29C, the bits of a whole plan. Only a block that can be entered and is paid costs any. The
-- reader of `Reader` makes a block's conditions when it gets there, so a request that ends early
-- pays for the blocks up to its last answer. `bill` follows the reader and adds these costs.
module CA29C.Whole where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (Decisions ; _≤_ ; ≤-refl)
open import CA10C.Polynomials using (+-assoc ; +-zero)
open import CA10E.Budgets using (≤-trans)
open import CA11C.Size using (+-mono)
open import CA13H.Language using (Val)
open import CA13H.Store using (Store)
open import CA14C.Program using (Keys)
open import CA14C.Contract using (≤-or-more)
open import CA15A.Solve using (store)
open import CA18D.Word using (need)
open import CA19B.Plan
open import CA23G.Cursor using (next-in)
open import CA23G.Reader using (At ; at)
open import CA29C.Cost
open import CA29C.Reader

-- What the conditions of one block cost
Price : Set
Price = (n : Nat) → Decisions → Keys n → Nat

module _ (c : Price) (f : Nat) (δ : Decisions) where

  if-paid : (p : Nat) → (p ≤ f) ⊎ (suc f ≤ p) → Nat → Nat
  if-paid p (inl _) k = k
  if-paid p (inr _) k = 0

  of-entry : {A : Set} → Branch A → Entry → Nat
  of-entry β nothing        = 0
  of-entry β (just (t , ε)) = if-paid (t + need (width β) ε (keys β)) (≤-or-more (t + need (width β) ε (keys β)) f) (c (width β) ε (keys β))

  -- All these blocks
  over : {A : Set} → List (Branch A) → Nat
  over []       = 0
  over (β ∷ βs) = of-entry β (enter δ (route β)) + over βs

-- A bound for each block is a bound for the plan.
over-≤ : (c d : Price) → ((n : Nat) (δ : Decisions) (ks : Keys n) → c n δ ks ≤ d n δ ks) → {A : Set} (f : Nat) (δ : Decisions) (βs : List (Branch A)) → over c f δ βs ≤ over d f δ βs
over-≤ c d h f δ []       = tt
over-≤ c d h f δ (β ∷ βs) = +-mono (of-entry c f δ β (enter δ (route β))) (of-entry d f δ β (enter δ (route β))) (over c f δ βs) (over d f δ βs) (into (enter δ (route β))) (over-≤ c d h f δ βs)
  where
  into : (e : Entry) → of-entry c f δ β e ≤ of-entry d f δ β e
  into nothing        = tt
  into (just (t , ε)) = by (≤-or-more (t + need (width β) ε (keys β)) f)
    where
    by : (r : (t + need (width β) ε (keys β) ≤ f) ⊎ (suc f ≤ t + need (width β) ε (keys β)))
       → if-paid c f δ (t + need (width β) ε (keys β)) r (c (width β) ε (keys β)) ≤ if-paid d f δ (t + need (width β) ε (keys β)) r (d (width β) ε (keys β))
    by (inl _) = h (width β) ε (keys β)
    by (inr _) = tt

------------------------------------------------------------------------
-- What the reader pays for q answers

module _ (tell : Telling) (c : Price) {A : Set} (f : Nat) (δ : Decisions) where

  -- For the first solution of these blocks: `seek`, clause by clause
  to-first  : List (Branch A) → Nat
  to-entry  : (β : Branch A) → Entry → List (Branch A) → Nat
  to-paid   : (β : Branch A) (ε : Decisions) (p : Nat) → (p ≤ f) ⊎ (suc f ≤ p) → List (Branch A) → Nat
  to-solved : (β : Branch A) → Maybe (Store (width β)) → List (Branch A) → Nat
  to-first []       = 0
  to-first (β ∷ βs) = to-entry β (enter δ (route β)) βs
  to-entry β nothing        βs = to-first βs
  to-entry β (just (t , ε)) βs = to-paid β ε (t + need (width β) ε (keys β)) (≤-or-more (t + need (width β) ε (keys β)) f) βs
  to-paid β ε p (inl _) βs = c (width β) ε (keys β) + to-solved β (store (width β) (tell (width β) ε (keys β) ++ guards β)) βs
  to-paid β ε p (inr _) βs = to-first βs
  to-solved β nothing  βs = to-first βs
  to-solved β (just σ) βs = 0

  -- For the solution after this one: nothing inside a block
  to-moved : {n : Nat} → Maybe (Val n) → List (Branch A) → Nat
  to-moved nothing  βs = to-first βs
  to-moved (just _) βs = 0

  to-next : At {A} f δ → Nat
  to-next (at β σ ρ βs) = to-moved (next-in (width β) σ ρ) βs

  -- `k` is what the state costs. No answer is asked for: nothing is made.
  billed : Nat → Maybe (At {A} f δ) → Nat → Nat
  billed zero    m        k = 0
  billed (suc q) nothing  k = k
  billed (suc q) (just s) k = k + billed q (after tell f δ s) (to-next s)

  bill : List (Branch A) → Nat → Nat
  bill βs q = billed q (seek tell f δ βs) (to-first βs)

  ----------------------------------------------------------------------
  -- It never pays a block twice, and no more than all blocks.

  private
    left : Maybe (At {A} f δ) → Nat
    left nothing              = 0
    left (just (at _ _ _ βs)) = over c f δ βs

    first-exact : (βs : List (Branch A)) → to-first βs + left (seek tell f δ βs) ≡ over c f δ βs
    first-exact []       = refl
    first-exact (β ∷ βs) = into (enter δ (route β))
      where
      into : (e : Entry) → to-entry β e βs + left (entering tell f δ β e βs) ≡ of-entry c f δ β e + over c f δ βs
      into nothing        = first-exact βs
      into (just (t , ε)) = by (≤-or-more (t + need (width β) ε (keys β)) f)
        where
        solved : (r : Maybe (Store (width β))) → to-solved β r βs + left (opened tell f δ β r βs) ≡ over c f δ βs
        solved nothing  = first-exact βs
        solved (just σ) = refl
        by : (r : (t + need (width β) ε (keys β) ≤ f) ⊎ (suc f ≤ t + need (width β) ε (keys β)))
           → to-paid β ε (t + need (width β) ε (keys β)) r βs + left (paying tell f δ β ε (t + need (width β) ε (keys β)) r βs) ≡ if-paid c f δ (t + need (width β) ε (keys β)) r (c (width β) ε (keys β)) + over c f δ βs
        by (inl _) = trans (+-assoc (c (width β) ε (keys β)) _ _) (cong (c (width β) ε (keys β) +_) (solved (store (width β) (tell (width β) ε (keys β) ++ guards β))))
        by (inr _) = first-exact βs

    next-exact : (s : At {A} f δ) → to-next s + left (after tell f δ s) ≡ left (just s)
    next-exact (at β σ ρ βs) = by (next-in (width β) σ ρ)
      where
      by : (m : Maybe (Val (width β))) → to-moved m βs + left (moved tell f δ β σ m βs) ≡ over c f δ βs
      by nothing  = first-exact βs
      by (just _) = refl

    billed-≤ : (q : Nat) (m : Maybe (At {A} f δ)) (k : Nat) → billed q m k ≤ k + left m
    billed-≤ zero    m        k = tt
    billed-≤ (suc q) nothing  k = subst (_≤ k + 0) (+-zero k) (≤-refl (k + 0))
    billed-≤ (suc q) (just s) k = +-mono k k (billed q (after tell f δ s) (to-next s)) (left (just s)) (≤-refl k)
      (subst (billed q (after tell f δ s) (to-next s) ≤_) (next-exact s) (billed-≤ q (after tell f δ s) (to-next s)))

  bill-≤ : (βs : List (Branch A)) (q : Nat) → bill βs q ≤ over c f δ βs
  bill-≤ βs q = subst (bill βs q ≤_) (first-exact βs) (billed-≤ q (seek tell f δ βs) (to-first βs))

------------------------------------------------------------------------
-- For the index, in the names of the blocks that are entered and paid

index-plan : {tell : Telling} {A : Set} (f : Nat) (δ : Decisions) (p : Plan A) (q : Nat) → bill tell indexing f δ (branches p) q ≤ over index-bits f δ (branches p)
index-plan {tell} f δ p q = ≤-trans (bill tell indexing f δ (branches p) q) (over indexing f δ (branches p)) (over index-bits f δ (branches p))
  (bill-≤ tell indexing f δ (branches p) q) (over-≤ indexing index-bits indexing-≤ f δ (branches p))
