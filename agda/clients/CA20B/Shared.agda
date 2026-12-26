{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20B, a plan of CA19B run by one walk. A split is looked at once on each way that
-- reaches it. The decisions and the fuel that is left go along. The solver is asked at a block
-- that is reached, and only if the fuel is enough for its draws. A split that can't be paid for
-- is one cut, and nothing below it is looked at. The solver is an argument.
module CA20B.Shared where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Contract using (≤-or-more ; at-fuel)
open import CA18D.Word using (need)
open import CA18D.Order using (consistent-models ; at-every-fuel)
open import CA19B.Told using (solved-models)
open import CA19B.Plan
open import CA19B.Exact using (exact-plan ; as-plan ; as-plan-tree)
import CA19A.Client as A
import CA19B.Told as B

private variable
  X : Set

-- What answers for a block: its rows, under the decisions made before it
Blocks : Set
Blocks = (n : Nat) → Decisions → Keys n → Guards n → List (Bits n)

-- The rows that the draws would give, in their order
Listed : Blocks → Set
Listed s = (n : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) → s n δ ks gs ≡ consistent-models n δ ks gs

within : {price f : Nat} → (price ≤ f) ⊎ (suc f ≤ price) → Bool
within (inl _) = true
within (inr _) = false

enough : (price f : Nat) → Bool
enough price f = within {price} {f} (≤-or-more price f)

at-block : Blocks → Bool → Decisions → (n : Nat) → Keys n → Guards n → (Bits n → X) → Outcome X
at-block s true  δ n ks gs g = outcome (map g (s n δ ks gs)) exhausted
at-block s false δ n ks gs g = outcome [] cut

shared  : Blocks → Nat → Decisions → Plan X → Outcome X
sharedC : Blocks → Maybe Bool → Nat → Decisions → ID → Plan X → Plan X → Outcome X
shared s f δ (block n ks gs g) = at-block s (enough (need n δ ks) f) δ n ks gs g
shared s f δ (split i p q)     = sharedC s (decided i δ) f δ i p q
sharedC s (just false) f       δ i p q = shared s f δ p
sharedC s (just true)  f       δ i p q = shared s f δ q
sharedC s nothing      zero    δ i p q = outcome [] cut
sharedC s nothing      (suc f) δ i p q = join (shared s f ((i , false) ∷ δ) p) (shared s f ((i , true) ∷ δ) q)

------------------------------------------------------------------------
-- The theorem, for any plan, fuel and earlier decisions, and any solver with the right rows

private
  joined : {o o′ p p′ : Outcome X} → o ≡ o′ → p ≡ p′ → join o p ≡ join o′ p′
  joined refl refl = refl

module _ (s : Blocks) (listed : Listed s) where

  shared-search  : (p : Plan X) (f : Nat) (δ : Decisions) → shared s f δ p ≡ search f δ (tree p)
  shared-searchC : (m : Maybe Bool) (f : Nat) (δ : Decisions) (i : ID) (p q : Plan X) → sharedC s m f δ i p q ≡ searchC m f δ i (tree p) (tree q)
  shared-search (block n ks gs g) f δ = trans (go (≤-or-more (need n δ ks) f)) (sym (at-every-fuel n δ ks gs g f))
    where
    go : (c : (need n δ ks ≤ f) ⊎ (suc f ≤ need n δ ks)) → at-block s (within {need n δ ks} {f} c) δ n ks gs g ≡ at-fuel {n = need n δ ks} {f} c (map g (consistent-models n δ ks gs))
    go (inl _) = cong (λ ρs → outcome (map g ρs) exhausted) (listed n δ ks gs)
    go (inr _) = refl
  shared-search (split i p q) f δ = shared-searchC (decided i δ) f δ i p q
  shared-searchC (just false) f       δ i p q = shared-search p f δ
  shared-searchC (just true)  f       δ i p q = shared-search q f δ
  shared-searchC nothing      zero    δ i p q = refl
  shared-searchC nothing      (suc f) δ i p q = joined (shared-search p f _) (shared-search q f _)

  shared-exact : (p : Plan X) (f : Nat) (δ : Decisions) → shared s f δ p ≡ from-store f δ p
  shared-exact p f δ = trans (shared-search p f δ) (exact-plan p f δ)

  -- Every finite tree has a plan, so this runs each of them. A failure needs a `spare` result.
  shared-any : (spare : X) (t : Tree X) (f : Nat) (δ : Decisions) → shared s f δ (as-plan spare t) ≡ search f δ t
  shared-any spare t f δ = trans (shared-search (as-plan spare t) f δ) (cong (search f δ) (as-plan-tree spare t))

------------------------------------------------------------------------
-- CA19A and CA19B tell the store of keys by different conditions. Their rows are the same list,
-- so either one can stand at the blocks.

rows-A rows-B : Blocks
rows-A = A.solved
rows-B = B.solved

listed-A : Listed rows-A
listed-A = A.same-list
listed-B : Listed rows-B
listed-B = solved-models

same-rows : (n : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) → rows-A n δ ks gs ≡ rows-B n δ ks gs
same-rows n δ ks gs = trans (listed-A n δ ks gs) (sym (listed-B n δ ks gs))

same-runs : (p : Plan X) (f : Nat) (δ : Decisions) → shared rows-A f δ p ≡ shared rows-B f δ p
same-runs p f δ = trans (shared-exact rows-A listed-A p f δ) (sym (shared-exact rows-B listed-B p f δ))
