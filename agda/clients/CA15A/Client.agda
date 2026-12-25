{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15A, the clients: which programs and which questions the solver may answer in
-- place of the search. A client returns something made from the row, by a function.
module CA15A.Client where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Paths
open import CA14C.Order
open import CA14C.Project
open import CA14C.Contract
open import CA13H.Language using (_⇔_)
open import CA15A.Solve using (by-store; in-order; rows-exact; path≅position)

private variable
  A : Set

private
  back : {P Q : Set} → P ≅ Q → Q ≅ P
  back e = iso (from e) (to e) (to-from e) (from-to e)

------------------------------------------------------------------------
-- 1. What a client gets, for distinct open keys

module _ (n : Nat) (δ : Decisions) (ks : Keys n) (d : Distinct n ks) (u : Undecided n δ ks) (gs : Guards n) where

  -- The paths of a visible result are the solver's rows above it, one for one. So the
  -- copies stay as long as the function is applied to every row.
  fibre : (g : Bits n → A) (v : A) → Derivation δ (program n ks gs g) v ≅ Σ (Bits n) λ β → (β ∈ by-store n gs) × (g β ≡ v)
  fibre g v = result-paths n δ ks d u gs g v ∘≅ Σ≅ λ β → ×≅ (back (rows-exact n gs β)) id≅

  fibre-listed : (g : Bits n → A) (v : A) → Derivation δ (program n ks gs g) v ≅ v ∈ map g (by-store n gs)
  fibre-listed g v = fibre g v ∘≅ back (map-in g (by-store n gs) v)

  -- In numbers, when some of the bits are returned
  visible-copies : (m : Mask n) (v : Bits (shown n m)) → copies (shown n m) v (map (see n m) (by-store n gs)) ≡ completions n m gs v
  visible-copies m v = trans (cong (λ xs → copies (shown n m) v (map (see n m) xs)) (in-order n gs)) (model-copies n m gs v)

  -- The outcome at every fuel, if the client compares the fuel with `n`
  at-every-fuel : (g : Bits n → A) (f : Nat) → search f δ (program n ks gs g) ≡ at-fuel {n = n} {f} (≤-or-more n f) (map g (by-store n gs))
  at-every-fuel = same-at-every-fuel by-store in-order n δ ks d u gs

  ----------------------------------------------------------------------
  -- 2. Without that comparison: for exactly which fuels?

  private
    cut-not-exhausted : cut ≡ exhausted → ⊥
    cut-not-exhausted ()

    -- `suc f ≤ n` and `n ≤ f` exclude each other
    not-both : (n f : Nat) → suc f ≤ n → n ≤ f → ⊥
    not-both (suc n) zero    p ()
    not-both (suc n) (suc f) p q = not-both n f p q

    no-rows : (g : Bits n → A) (xs : List (Bits n)) → [] ≡ map g xs → xs ≡ []
    no-rows g []       e  = refl
    no-rows g (x ∷ xs) ()

  -- The whole outcome: when there is fuel for every draw, and never otherwise.
  outcome-exactly : (g : Bits n → A) (f : Nat) → (search f δ (program n ks gs g) ≡ outcome (map g (by-store n gs)) exhausted) ⇔ (n ≤ f)
  outcome-exactly g f = by (≤-or-more n f) , λ p → same-outcome by-store n δ ks d u gs f p g in-order
    where
    by : (n ≤ f) ⊎ (suc f ≤ n) → search f δ (program n ks gs g) ≡ outcome (map g (by-store n gs)) exhausted → n ≤ f
    by (inl p) e = p
    by (inr p) e = ⊥-elim (cut-not-exhausted (cong status (trans (sym (short n δ ks d u gs g f p)) e)))

  -- The answers without the status: also when the solver finds nothing.
  answers-exactly : (g : Bits n → A) (f : Nat) → (answers (search f δ (program n ks gs g)) ≡ map g (by-store n gs)) ⇔ ((n ≤ f) ⊎ (by-store n gs ≡ []))
  answers-exactly g f = by (≤-or-more n f) , λ { (inl p) → cong answers (snd (outcome-exactly g f) p) ; (inr e) → empty e (≤-or-more n f) }
    where
    by : (n ≤ f) ⊎ (suc f ≤ n) → answers (search f δ (program n ks gs g)) ≡ map g (by-store n gs) → (n ≤ f) ⊎ (by-store n gs ≡ [])
    by (inl p) e = inl p
    by (inr p) e = inr (no-rows g _ (trans (sym (cong answers (short n δ ks d u gs g f p))) e))
    empty : by-store n gs ≡ [] → (n ≤ f) ⊎ (suc f ≤ n) → answers (search f δ (program n ks gs g)) ≡ map g (by-store n gs)
    empty e (inl p) = cong answers (snd (outcome-exactly g f) p)
    empty e (inr p) = trans (cong answers (short n δ ks d u gs g f p)) (cong (map g) (sym e))

------------------------------------------------------------------------
-- 3. For exactly which keys? The solver never sees them.

private
  not-other : (b : Bool) → b ≡ flip b → ⊥
  not-other false ()
  not-other true  ()

  some-row : (n : Nat) → Bits n
  some-row zero    = tt
  some-row (suc n) = false , some-row n

  open-before : (n : Nat) (i : ID) (b : Bool) (δ : Decisions) (js : Keys n) → Undecided n ((i , b) ∷ δ) js → Apart n i js × Undecided n δ js
  open-before zero    i b δ _        w       = tt , tt
  open-before (suc n) i b δ (j , js) (w , r) = let a , v = passes w ; as , vs = open-before n i b δ js r in (a , as) , v , vs
    where
    passes : decided j ((i , b) ∷ δ) ≡ nothing → (sameID j i ≡ false) × (decided j δ ≡ nothing)
    passes w with sameID j i
    passes () | true
    passes w  | false = refl , w

-- If every row keeps to the decisions, the keys are distinct and nothing decided them.
all-fit : (n : Nat) (δ : Decisions) (ks : Keys n) → ((β : Bits n) → Fits n δ ks β) → Distinct n ks × Undecided n δ ks
all-fit zero    δ _        h = tt , tt
all-fit (suc n) δ (i , is) h = by (decided i δ) refl
  where
  by : (c : Maybe Bool) → decided i δ ≡ c → Distinct (suc n) (i , is) × Undecided (suc n) δ (i , is)
  by (just c) e = ⊥-elim (not-other c (fst (subst (λ x → FitsC x n δ i is (flip c) (some-row n)) e (h (flip c , some-row n)))))
  by nothing  e = let ds , us = all-fit n ((i , false) ∷ δ) is (λ β → subst (λ x → FitsC x n δ i is false β) e (h (false , β))) ; as , vs = open-before n i false δ is us in
    (as , ds) , e , vs

-- The solver gives the paths' rows for every condition
Stands : (n : Nat) → Decisions → Keys n → Set
Stands n δ ks = (gs : Guards n) (β : Bits n) → Derivation δ (program n ks gs λ β → β) β ⇔ (β ∈ by-store n gs)

-- For exactly the programs of CA14C's theorem. The other way needs only the condition
-- that is always true.
keys-exactly : (n : Nat) (δ : Decisions) (ks : Keys n) → Stands n δ ks ⇔ (Distinct n ks × Undecided n δ ks)
keys-exactly n δ ks = (λ s → all-fit n δ ks λ β → fits-all β (to (all-paths n δ ks [] (λ β → β) β) (snd (s [] β) (from (rows-exact n [] β) tt)))) ,
  λ { (d , u) gs β → to (path≅position n δ ks d u gs β) , from (path≅position n δ ks d u gs β) }
  where
  fits-all : (β : Bits n) → (Σ (Bits n) λ γ → Fits n δ ks γ × (⊤ × (γ ≡ β))) → Fits n δ ks β
  fits-all β (γ , f , _ , e) = subst (Fits n δ ks) e f
