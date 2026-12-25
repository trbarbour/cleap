{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14A, evidence that costs less than finishing the search. It must come from
-- whoever built the tree: a law for a whole family, or a bound on what a success
-- costs. The last part shows that watching the search gives none.
module CA14A.Cheap where

open import Kics.Base
open import Kics.Bag using (sym; cong; subst)
open Kics.Bag._≅_ using (to)
open import Kics.Runtime
open import Link.Follow using (final)
open import CA10G.Sequence using (then≅)
open import CA10E.Fuel using (need)
open import CA11E.Price using (price; priceC)
open import CA12A.Layers
open import CA12A.Account using (Behind; cost; accounted) renaming (within to costs-within)
open import CA12B.Paths using (length)
open import CA12B.Controls using (failures; gap; gap-need; Shorter)
open import CA14A.Harmless
open import CA14A.Stable

private variable
  A B : Set
  v : A

------------------------------------------------------------------------
-- Laws by the way a tree is built

-- No success, whatever was decided before
Never : Tree A → Set
Never t = (δ : Decisions) → Barren δ t

never-fail : Never {A} fail
never-fail δ ()

never-choice : (i : ID) (l r : Tree A) → Never l → Never r → Never (choice i l r)
never-choice i l r h k δ = go (decided i δ)
  where
  go : (m : Maybe Bool) → DerivationC m δ i l r v → ⊥
  go (just false) d       = h δ d
  go (just true)  d       = k δ d
  go nothing      (inl d) = h ((i , false) ∷ δ) d
  go nothing      (inr d) = k ((i , true) ∷ δ) d

-- A choice that was decided on the way in needs evidence for one side only.
side : Bool → Tree A → Tree A → Tree A
side false l r = l
side true  l r = r

barren-decided : (i : ID) (l r : Tree A) (b : Bool) {δ : Decisions} → decided i δ ≡ just b → Barren δ (side b l r) → Barren δ (choice i l r)
barren-decided i l r b {δ} e h {v} d = go b h (subst (λ m → DerivationC m δ i l r v) e d)
  where
  go : (b : Bool) → Barren δ (side b l r) → DerivationC (just b) δ i l r v → ⊥
  go false h d = h d
  go true  h d = h d

-- A sequence: the first part fails, or what follows fails after each of its successes.
barren-first : (δ : Decisions) (t : Tree A) (k : A → Tree B) → Barren δ t → Barren δ (t >>=ᵀ k)
barren-first δ t k h d = h (fst (snd (to (then≅ δ t k) d)))

barren-rest : (δ : Decisions) (t : Tree A) (k : A → Tree B) → ({a : A} (d : Derivation δ t a) → Barren (final δ t d) (k a)) → Barren δ (t >>=ᵀ k)
barren-rest δ t k h d = let _ , e , r = to (then≅ δ t k) d in h e r

-- For every item of a layer at once, whatever its decisions
All-never : Layer A → Set
All-never []             = ⊤
All-never (item _ t ∷ F) = Never t × All-never F

all-never : (F : Layer A) → All-never F → Harmless F
all-never []             n        = tt
all-never (item δ t ∷ F) (n , ns) = n δ , all-never F ns

------------------------------------------------------------------------
-- A family whose waste grows without bound, and one proof for all of it

never-failures : (k : Nat) (i : ID) → Never (failures k i)
never-failures zero    i = never-fail
never-failures (suc k) i = never-choice i _ _ (never-failures k (true ∷ i)) (never-failures k (true ∷ i))

-- CA12B's `gap k` has a success of price 1 and k more layers of failures. It is
-- settled at 1. To see its end takes the budget k + 1.
gap-settled : (k : Nat) → Harmless (Left 1 [] (gap k)) × (need [] (gap k) ≡ suc k)
gap-settled k = paid→harmless 1 [] (gap k) one , gap-need k
  where
  one : (d : Derivation [] (gap k) v) → price [] (gap k) d ≤ 1
  one (inl _) = tt
  one (inr d) = ⊥-elim (never-failures k (true ∷ []) ((([] , true)) ∷ []) d)

------------------------------------------------------------------------
-- No evidence: that nothing came for a while. `spine k` is silent for k units and
-- then returns a success, for every k.

spine : Nat → ID → Tree Nat
spine zero    i = ret 7
spine (suc k) i = choice i (spine k (true ∷ i)) fail

private
  shorter-suc : (δ : Decisions) (i : ID) → Shorter δ i → Shorter δ (true ∷ i)
  shorter-suc []            i s       = tt
  shorter-suc ((j , _) ∷ δ) i (l , s) = ≤-suc (suc (length j)) (length i) l , shorter-suc δ i s

  other : (i j : ID) → suc (length j) ≤ length i → sameID i j ≡ false
  other (false ∷ i) []          l = refl
  other (true ∷ i)  []          l = refl
  other (false ∷ i) (false ∷ j) l = other i j l
  other (false ∷ i) (true ∷ j)  l = refl
  other (true ∷ i)  (false ∷ j) l = refl
  other (true ∷ i)  (true ∷ j)  l = other i j l

  undecided : (δ : Decisions) (i : ID) → Shorter δ i → decided i δ ≡ nothing
  undecided []            i s       = refl
  undecided ((j , _) ∷ δ) i (l , s) with sameID i j | other i j l
  ... | true  | ()
  ... | false | _ = undecided δ i s

spine-price : (k : Nat) (δ : Decisions) (i : ID) → Shorter δ i → (d : Derivation δ (spine k i) v) → price δ (spine k i) d ≡ k
spine-price zero    δ i s d = refl
spine-price {v} (suc k) δ i s d = go (decided i δ) (undecided δ i s) d
  where
  go : (m : Maybe Bool) → m ≡ nothing → (d : DerivationC m δ i (spine k (true ∷ i)) fail v) → priceC m δ i (spine k (true ∷ i)) fail d ≡ suc k
  go nothing  e (inl d) = cong suc (spine-price k _ (true ∷ i) (≤-refl (length i) , shorter-suc δ i s) d)
  go nothing  e (inr ())
  go (just _) ()

spine-success : (k : Nat) (δ : Decisions) (i : ID) → Shorter δ i → Derivation δ (spine k i) 7
spine-success zero    δ i s = refl
spine-success (suc k) δ i s = subst (λ m → DerivationC m δ i (spine k (true ∷ i)) fail 7) (sym (undecided δ i s))
  (inl (spine-success k _ (true ∷ i) (≤-refl (length i) , shorter-suc δ i s)))

late : Nat → Layer Nat
late k = item (([] , true) ∷ []) (spine k (true ∷ [])) ∷ []

silence-is-no-evidence : (k : Nat) → ((g : Nat) → suc g ≤ k → found (layers g (late k)) ≡ []) × (Harmless (late k) → ⊥)
silence-is-no-evidence k = (λ g p → empty _ (quiet g p)) , λ h → fst h (spine-success k _ (true ∷ []) (tt , tt))
  where
  its-cost : (b : Behind (late k) v) → cost (late k) b ≡ k
  its-cost (inl d) = spine-price k _ (true ∷ []) (tt , tt) d
  not-yet : (g k : Nat) → suc g ≤ k → k ≤ g → ⊥
  not-yet (suc g) (suc k) p q = not-yet g k p q
  not-yet zero    (suc k) p ()
  quiet : (g : Nat) → suc g ≤ k → v ∈ found (layers g (late k)) → ⊥
  quiet g p x = not-yet g k p (subst (_≤ g) (its-cost (to (accounted g (late k)) (inl x))) (costs-within g (late k) x))
