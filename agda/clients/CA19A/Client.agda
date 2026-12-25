{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19A, the solver in place of the search for ANY keys and any earlier decisions.
-- CA15A's solver gets the added guards in front of the program's own, and the client
-- compares its fuel with CA18D's `need`. No hypothesis on the keys is left.
module CA19A.Client where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Paths using (Sat-unique; map-in; Undecided)
open import CA14C.Project using (size)
open import CA14C.Contract using (≤-or-more; at-fuel)
open import CA13H.Language using (Val; _⇔_)
open import CA15A.Translate using (row)
open import CA15A.Solve using (by-store; in-order; store; store-means; Member; member-unique)
open import CA18D.Word using (consistent; need)
open import CA18D.Paths using (result-rows; row-path; Consistent-unique)
open import CA18D.Order using (consistent-models; at-every-fuel; ordered; short; positions; select-cong)
open import CA18D.Keyed using (distinct-need)
open import CA19A.Compile

private variable
  A : Set

-- The rows, and the outcome at a given fuel. Neither one runs the search or draws.
solved : (n : Nat) → Decisions → Keys n → Guards n → List (Bits n)
solved n δ ks gs = by-store n (added n δ ks ++ gs)

outcome-at : (f n : Nat) → Decisions → Keys n → Guards n → (Bits n → A) → Outcome A
outcome-at f n δ ks gs g = at-fuel {n = need n δ ks} {f} (≤-or-more (need n δ ks) f) (map g (solved n δ ks gs))

private
  back : {P Q : Set} → P ≅ Q → Q ≅ P
  back e = iso (from e) (to e) (to-from e) (from-to e)

  together : (n : Nat) (hs gs : Guards n) (ρ : Bits n) → satisfies n (hs ++ gs) ρ ≡ (satisfies n hs ρ && satisfies n gs ρ)
  together n []       gs ρ = refl
  together n (h ∷ hs) gs ρ with check n ρ h
  ... | true  = together n hs gs ρ
  ... | false = refl

  one-by-one : (p q : A → Bool) (xs : List A) → select (λ x → p x && q x) xs ≡ select p (select q xs)
  one-by-one p q []       = refl
  one-by-one p q (x ∷ xs) = go (p x) (q x) refl
    where
    go : (a b : Bool) → p x ≡ a → keep-if (a && b) x (select (λ x → p x && q x) xs) ≡ select p (keep-if b x (select q xs))
    go true  true  e = trans (cong (x ∷_) (one-by-one p q xs)) (cong (λ a → keep-if a x (select p (select q xs))) (sym e))
    go false true  e = trans (one-by-one p q xs) (cong (λ a → keep-if a x (select p (select q xs))) (sym e))
    go true  false e = one-by-one p q xs
    go false false e = one-by-one p q xs

  Sat-++ : (n : Nat) (ρ : Bits n) (hs gs : Guards n) → Sat n ρ (hs ++ gs) ⇔ (Sat n ρ hs × Sat n ρ gs)
  Sat-++ n ρ []       gs = (λ s → tt , s) , snd
  Sat-++ n ρ (h ∷ hs) gs = let f , g = Sat-++ n ρ hs gs in
    (λ { (s , r) → (s , fst (f r)) , snd (f r) }) , λ { ((s , r) , t) → s , g (r , t) }

module _ (n : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) where

  ----------------------------------------------------------------------
  -- 1. The rows: the solver's list is the search's list

  same-list : solved n δ ks gs ≡ consistent-models n δ ks gs
  same-list = trans (in-order n (added n δ ks ++ gs)) (trans
    (select-cong (λ ρ → trans (together n (added n δ ks) gs ρ) (cong (_&& satisfies n gs ρ) (added-test n δ ks ρ))) (rows n))
    (one-by-one (consistent n δ ks) (satisfies n gs) (rows n)))

  ----------------------------------------------------------------------
  -- 2. The occurrences, by two inverse maps, before anything is projected

  -- A path that returns a row is a position of the row in the solver's list.
  path≅position : (β : Bits n) → Derivation δ (program n ks gs λ β → β) β ≅ β ∈ solved n δ ks gs
  path≅position β = positions n δ ks gs β ∘≅ subst (λ xs → β ∈ consistent-models n δ ks gs ≅ β ∈ xs) (sym same-list) id≅

  paths≅positions : Σ (Bits n) (Derivation δ (program n ks gs λ β → β)) ≅ Σ (Bits n) λ β → β ∈ solved n δ ks gs
  paths≅positions = Σ≅ path≅position

  -- It is also a proof that the store admits the row's valuation.
  path≅member : (ρ : Val n) → Derivation δ (program n ks gs λ β → β) (row n ρ) ≅ Member n (store n (added n δ ks ++ gs)) ρ
  path≅member ρ = row-path n δ ks gs β ∘≅ iso
    (λ { (c , s) → snd means (snd split (from (added≅consistent n δ ks β) c , s)) })
    (λ m → let s , t = fst split (fst means m) in to (added≅consistent n δ ks β) s , t)
    (λ { (c , s) → pair (Consistent-unique n δ ks β _ c) (Sat-unique n β gs _ s) })
    (λ m → member-unique n (store n (added n δ ks ++ gs)) ρ _ m)
    where
    β = row n ρ
    means = store-means n (added n δ ks ++ gs) ρ
    split = Sat-++ n β (added n δ ks) gs
    pair : {P Q : Set} {p p′ : P} {q q′ : Q} → p ≡ p′ → q ≡ q′ → (p , q) ≡ (p′ , q′)
    pair refl refl = refl

  -- Then the projection: the paths of a result are the solver's rows above it, so its
  -- copies stay, if the function is applied to every row.
  fibre : (g : Bits n → A) (v : A) → Derivation δ (program n ks gs g) v ≅ Σ (Bits n) λ β → (β ∈ solved n δ ks gs) × (g β ≡ v)
  fibre g v = result-rows n δ ks gs g v ∘≅ Σ≅ λ β →
    iso (λ { (c , s , e) → (c , s) , e }) (λ { ((c , s) , e) → c , s , e }) (λ _ → refl) (λ _ → refl)
    ∘≅ ×≅ (back (row-path n δ ks gs β) ∘≅ path≅position β) id≅

  fibre-listed : (g : Bits n → A) (v : A) → Derivation δ (program n ks gs g) v ≅ v ∈ map g (solved n δ ks gs)
  fibre-listed g v = fibre g v ∘≅ back (map-in g (solved n δ ks gs) v)

  ----------------------------------------------------------------------
  -- 3. The outcome at every fuel: values, repetitions, order and status

  same-outcome : (g : Bits n → A) (f : Nat) → search f δ (program n ks gs g) ≡ outcome-at f n δ ks gs g
  same-outcome g f = trans (at-every-fuel n δ ks gs g f)
    (cong (λ xs → at-fuel {n = need n δ ks} {f} (≤-or-more (need n δ ks) f) (map g xs)) (sym same-list))

  -- Without the comparison the outcome is the solver's list, exhausted, for exactly the
  -- fuels from `need` on. It makes no difference whether the guards contradict.
  outcome-exactly : (g : Bits n → A) (f : Nat) → (search f δ (program n ks gs g) ≡ outcome (map g (solved n δ ks gs)) exhausted) ⇔ (need n δ ks ≤ f)
  outcome-exactly g f = by (≤-or-more (need n δ ks) f) , λ p → trans (ordered n δ ks gs g f p) (cong (λ xs → outcome (map g xs) exhausted) (sym same-list))
    where
    cut≢exhausted : cut ≡ exhausted → ⊥
    cut≢exhausted ()
    by : (need n δ ks ≤ f) ⊎ (suc f ≤ need n δ ks) → search f δ (program n ks gs g) ≡ outcome (map g (solved n δ ks gs)) exhausted → need n δ ks ≤ f
    by (inl p) e = p
    by (inr p) e = ⊥-elim (cut≢exhausted (cong status (trans (sym (short n δ ks gs g f p)) e)))

------------------------------------------------------------------------
-- 4. CA15A's clients are the case in which nothing is added.

nothing-added : (n : Nat) (δ : Decisions) (ks : Keys n) → Distinct n ks → Undecided n δ ks → added n δ ks ≡ []
nothing-added n δ ks d u = none (added n δ ks) (no-more (size (added n δ ks)) n (trans (cong (size (added n δ ks) +_) (sym (distinct-need n δ ks d u))) (number n δ ks)))
  where
  none : (gs : Guards n) → size gs ≡ 0 → gs ≡ []
  none [] e = refl
  pred : Nat → Nat
  pred zero    = zero
  pred (suc k) = k
  +-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
  +-suc zero    n = refl
  +-suc (suc m) n = cong suc (+-suc m n)
  no-more : (k n : Nat) → k + n ≡ n → k ≡ 0
  no-more zero    n       e = refl
  no-more (suc k) zero    ()
  no-more (suc k) (suc n) e = no-more (suc k) n (trans (sym (+-suc k n)) (cong pred e))

as-before : (n : Nat) (δ : Decisions) (ks : Keys n) → Distinct n ks → Undecided n δ ks → (gs : Guards n) → solved n δ ks gs ≡ by-store n gs
as-before n δ ks d u gs = cong (λ hs → by-store n (hs ++ gs)) (nothing-added n δ ks d u)
