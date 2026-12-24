{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14A, the other direction from ONE budget: a layer that is silent at `bound`
-- is silent for ever. To compute `bound` the whole reachable tree is walked, as a
-- finished search does. This belongs to the proof, and the search never calls it.
module CA14A.Bound where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA10E.Budgets using (≤-trans)
open import CA10E.Fuel using (need)
open import CA11E.Price using (price; price≤need)
open import CA12A.Layers
open import CA12A.Account using (Behind; cost)
open import CA12B.Paths
open import CA12B.Greatest using (≤-maxˡ; ≤-maxʳ; deepest)
open import CA12B.Threshold using (orZero; dearest-success; dearest-is; DearestSuccess; by-prices; price≤)
open import CA14A.Harmless
open import CA14A.Stable

private variable
  A : Set
  v : A

bound : Layer A → Nat
bound []             = zero
bound (item δ t ∷ F) = max (need δ t) (bound F)

bounded : (F : Layer A) (b : Behind F v) → cost F b ≤ bound F
bounded (item δ t ∷ F) (inl d) = ≤-trans (price δ t d) (need δ t) (bound (item δ t ∷ F)) (price≤need δ t d) (≤-maxˡ (need δ t) (bound F))
bounded (item δ t ∷ F) (inr b) = ≤-trans (cost F b) (bound F) (bound (item δ t ∷ F)) (bounded F b) (≤-maxʳ (need δ t) (bound F))

one-budget : (F : Layer A) → found (layers (bound F) F) ≡ [] → Harmless F
one-budget F e = nothing→harmless F λ b → none e (fst (arrives (bound F) F b (bounded F b)))
  where
  none : {xs : List _} → xs ≡ [] → v ∈ xs → ⊥
  none refl ()

-- Whether a cut is harmless can always be found out, at that price.
harmless? : (F : Layer A) → Dec (Harmless F)
harmless? []             = yes tt
harmless? (item δ t ∷ F) = go (dearest-success δ t) (dearest-is δ t) (harmless? F)
  where
  go : (m : Maybe Nat) → DearestSuccess δ t m → Dec (Harmless F) → Dec (Harmless (item δ t ∷ F))
  go (just m) (_ , v , d , _) r       = no λ h → fst h d
  go nothing  n               (yes h) = yes ((λ {v} d → n v d) , h)
  go nothing  n               (no ¬h) = no λ h → ¬h (snd h)

------------------------------------------------------------------------
-- In CA12B's terms: a number of the whole tree, and the paths behind the cut

harmless→by-prices : (f : Nat) (δ : Decisions) (t : Tree A) → Harmless (Left f δ t) → by-prices δ t ≤ f
harmless→by-prices f δ t h = go (dearest-success δ t) (dearest-is δ t)
  where
  go : (m : Maybe Nat) → DearestSuccess δ t m → orZero m ≤ f
  go nothing  _                = tt
  go (just m) (_ , v , d , e)  = subst (_≤ f) e (harmless→paid f δ t h d)

by-prices→harmless : (f : Nat) (δ : Decisions) (t : Tree A) → by-prices δ t ≤ f → Harmless (Left f δ t)
by-prices→harmless f δ t p = paid→harmless f δ t λ d → ≤-trans (price δ t d) (by-prices δ t) f (price≤ δ t d) p

-- `Barren` says that every path to an end fails. There always is one, so a layer
-- that waits hides at least one failure.
only-failures : (δ : Decisions) (t : Tree A) → Barren δ t → (p : Terminal δ t) → Fails (end δ t p)
only-failures δ t h p = go (end δ t p) refl
  where
  go : (e : End _) → end δ t p ≡ e → Fails e
  go failed       _ = tt
  go (returned v) r = ⊥-elim (h (derived δ t p (subst (Returns v) (sym r) refl)))

only-failures⁻ : (δ : Decisions) (t : Tree A) → ((p : Terminal δ t) → Fails (end δ t p)) → Barren δ t
only-failures⁻ δ t h {v} d = clash (end δ t (fst (path δ t d))) (snd (path δ t d)) (h (fst (path δ t d)))
  where
  clash : (e : End _) → Returns v e → Fails e → ⊥
  clash failed       ()
  clash (returned _) _ ()

hidden-failure : (F : Layer A) → Waits F → Harmless F → Σ (Item A) λ p → Σ (Terminal (decisions p) (subtree p)) λ q → Fails (end (decisions p) (subtree p) q)
hidden-failure (item δ t ∷ F) _ (h , _) = item δ t , deepest δ t , only-failures δ t h (deepest δ t)
