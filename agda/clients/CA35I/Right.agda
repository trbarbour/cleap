{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35I, what holds of the bundle queries. The rest holds for any `Queries` (CA35I.Whole,
-- Saved.RepliesRight).
--
--   `same-tree`    the saved search looks at the tree that CA19F.Client looks at;
--   `as-ask`       a search that was stopped once and then completed has the rows of CA19F.Client's
--                  `ask`, each as often, whatever its solver budget;
--   `each-once`    and each row as often as the source program derives it.
module CA35I.Right where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (∅; _▸_; nat; _⊗_; _yields_)
open import Search.Certificate
open import Search.Programs using (numᴸ)
open import CA11J.Rounds using (Request)
open import CA11J.RoundsStores using (Keeping)
open import CA19F.Client using (ask; tree)
open import CA19F.ClientRight using (outcome-right)
open import CA19F.Queries using (bundle-offer)
open import CA22B.Text using (Symbol)
open import CA22M.Exact using (sum; calls)
open import CA29A.Clients using (bundle-certified; module Bundle)
open import Saved.Header using (as-stored; within)
open import Saved.Replies hiding (refused)
open import CA35I.Bundles
open import CA35I.Whole

given-numbers : (b t c : Nat) → Envᴸ (∅ ▸ nat ▸ nat ▸ nat)
given-numbers b t c = ((tt , numᴸ b) , numᴸ t) , numᴸ c

same-tree : (b t c : Nat) → tree-of (bundle b t c) ≡ tree bundle-offer (left []) (given-numbers b t c)
same-tree b t c = refl

-- The search in two processes, for one query
module _ (b t c first : Nat) (h h′ : Keeping) (rs rs′ : List Request) (limit : Nat) (text : List Symbol) (ws : List Nat) where

  private
    q = bundle b t c
  reply₁ reply₂ : Reply bundles
  reply₁ = reply bundles (begin h first q (pages rs))
  reply₂ = reply bundles (go-on h′ limit as-stored q text (calls ws ++ pages rs′))

  shown-rows : List (Nat × Nat)
  shown-rows = rows (lines-in reply₁) ++ rows (lines-in reply₂)

  module _ (stored : text-in reply₁ ≡ just text) (fits : within limit text ≡ true) (enough : last-number 0 (lines-in reply₁) ≤ sum ws)
           (done : last-status (last-status cut (lines-in reply₁)) (lines-in reply₂) ≡ exhausted) where

    private
      as-one = in-two bundles q first h h′ rs rs′ limit text ws stored fits enough

      finished : Exhausted (status (whole bundles q first (rs ++ rs′)))
      finished = subst Exhausted (trans (sym done) (snd as-one)) tt

      as-search : (n : Nat) → Exhausted (status (search n [] (tree-of q))) → (v : Nat × Nat) → v ∈ shown-rows ≅ v ∈ answers (search n [] (tree-of q))
      as-search n y v = subst (λ xs → v ∈ xs ≅ v ∈ answers (search n [] (tree-of q))) (sym (fst as-one)) (nothing-lost bundles q first (rs ++ rs′) n finished y v)

    as-ask : (k m : Nat) → Exhausted (status (ask k m bundle-offer (left []) (given-numbers b t c)))
           → (v : Nat × Nat) → v ∈ shown-rows ≅ v ∈ answers (ask k m bundle-offer (left []) (given-numbers b t c))
    as-ask k m y v = subst (λ o → v ∈ shown-rows ≅ v ∈ answers o) (sym is) (as-search m (subst (λ o → Exhausted (status o)) is y) v)
      where
      is : ask k m bundle-offer (left []) (given-numbers b t c) ≡ search m [] (tree-of q)
      is = outcome-right k m bundle-offer (left []) (given-numbers b t c)

    each-once : (v : Nat × Nat) → v ∈ shown-rows ≅ _yields_ {nat ⊗ nat} (Bundle.source-of b t c) v
    each-once v = as-search n y v ∘≅ Certificate.complete (bundle-certified b t c n) y
      where
      n = height (tree-of q)
      y = exhausts n [] (tree-of q) (≤-refl n)
