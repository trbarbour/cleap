{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34Q: CA34B's description of draws, for CA19F's `bundle`, whose second draw goes up to
-- the first one. The description comes from the evidence that `derive` makes. Its places are the
-- ones that CA34A read off by hand, and names made from it serve CA34A's questions.
module CA34Q.Mapped where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Examples using (upToᴸ; upToᴱ; +ᴱ)
open import Kics.Types using (Natᴸ)
open import Link.Derive using (derive)
open import Link.Places using (TranslatesFor)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (∅; _▸_; nat)
open import Search.Programs using (numᴸ)
open import Translated using (upToᵗ; +ᵗ)
open import CA11H.Linked using (minusᵗ; settledᵗ)
open import CA11H.Workload using (minusᴱ; settledᴱ)
open import CA19F.Queries using (bundle; R-bundle)
open import CA31A.Stock using (Answer)
open import CA10F.Closed using () renaming (next to next-of-upTo)
open import CA33Q.Names using (name)
open import CA34A.Asked using (Question; x-is; y-below-x; z-is; expected; mapped) renaming (Said to Answers; names-at to names-by-hand; key to key-by-hand; with-name to add-by-hand; deep to deep-by-hand)
open import CA34A.Bundle using (tree-at; x-at; y-at; z-at)
open import CA34B.Agree using (name-in; name-from; add-name)
open import CA34B.Sites
open import Link.Translate using (Apart; below)

------------------------------------------------------------------------
-- 1. The evidence, and the three draws in it

bundleᵗ : TranslatesFor R-bundle bundle
bundleᵗ = derive ((quote upToᴱ , quote upToᵗ) ∷ (quote +ᴱ , quote +ᵗ) ∷ (quote minusᴱ , quote minusᵗ) ∷ (quote settledᴱ , quote settledᵗ) ∷ []) R-bundle bundle

numbers : (b t c : Nat) → Envᴸ (∅ ▸ nat ▸ nat ▸ nat)
numbers b t c = ((tt , numᴸ b) , numᴸ t) , numᴸ c

all-covered : (s : Supply) → Covered (bundleᵗ s)
all-covered s = _

module _ (s : Supply) (b t c : Nat) where

  three-draws : Σ Site λ σ → Σ Site λ τ → Σ Site λ υ → sites (bundleᵗ s) (numbers b t c) ≡ σ ∷ τ ∷ υ ∷ []
  three-draws = _ , _ , _ , refl

  site-x site-y site-z : Site
  site-x = fst three-draws
  site-y = fst (snd three-draws)
  site-z = fst (snd (snd three-draws))

  -- The places are CA34A's.
  as-by-hand : (place site-x ≡ x-at s) × (place site-y ≡ y-at s) × (place site-z ≡ z-at s)
  as-by-hand = refl , refl , refl

  -- The bounds. That y's draw depends on x's shows here: its bound is the draw of x itself.
  bounds : (bound site-x ≡ numᴸ b) × (bound site-y ≡ upToᴸ (place site-x) (bound site-x)) × (bound site-z ≡ numᴸ c)
  bounds = refl , refl , refl

  regions : (region site-x ≡ below (x-at s)) × (region site-y ≡ below (y-at s)) × (region site-z ≡ below (z-at s))
  regions = refl , refl , refl

  -- Still, no two of the three share a name.
  separated : Separate (site-x ∷ site-y ∷ site-z ∷ [])
  separated = separate (bundleᵗ s) (numbers b t c)

-- So the bound of y isn't a numeral, unless x can only be 0. CA34B's theorem asks for one.
no-numeral : (s : Supply) (b t c m : Nat) → bound (site-y s (suc b) t c) ≡ numᴸ m → ⊥
no-numeral s b t c zero    ()
no-numeral s b t c (suc m) ()

------------------------------------------------------------------------
-- 2. Names from the description. For x and z it's CA34B's. For y the description gives the k-th
-- question without a bound, and that's what CA34A's question "is y equal to x less k?" needs.

go-on : Site → Nat → Supply → Supply
go-on σ zero    s = s
go-on σ (suc k) s = go-on σ k (next σ s)

question : Site → Nat → Maybe ID
question σ k = key σ (go-on σ k (place σ))

module _ (s : Supply) (b t c : Nat) where

  key-of : Question → Maybe ID
  key-of (x-is v)      = name-in (site-x s b t c) b v
  key-of (y-below-x k) = question (site-y s b t c) k
  key-of (z-is v)      = name-in (site-z s b t c) c v

  derived-names : Answers → Decisions
  derived-names []            = []
  derived-names ((q , a) ∷ l) = add-name (key-of q) a (derived-names l)

------------------------------------------------------------------------
-- 3. They are CA34A's names, and so the search does what the answers say.

same-name : (s : Supply) (m v : Nat) → name-from next-of-upTo just s m v ≡ name s m v
same-name s zero    v = refl
same-name s (suc m) v with v ≟ suc m
... | yes _ = refl
... | no _  = same-name (next-of-upTo s) m v

private
  same-depth : (σ : Site) → ((s : Supply) → next σ s ≡ next-of-upTo s) → (k : Nat) (s : Supply) → go-on σ k s ≡ deep-by-hand k s
  same-depth σ h zero    s = refl
  same-depth σ h (suc k) s = trans (cong (go-on σ k) (h s)) (same-depth σ h k (next-of-upTo s))

  adds : (m m′ : Maybe ID) (a : Answer) (δ δ′ : Decisions) → m ≡ m′ → δ ≡ δ′ → add-name m a δ ≡ add-by-hand m′ a δ′
  adds nothing  _ a δ _ refl refl = refl
  adds (just i) _ a δ _ refl refl = refl

same-key : (s : Supply) (b t c : Nat) (q : Question) → key-of s b t c q ≡ key-by-hand s b c q
same-key s b t c (x-is v)      = same-name (x-at s) b v
same-key s b t c (y-below-x k) = cong just (same-depth (site-y s b t c) (λ _ → refl) k (y-at s))
same-key s b t c (z-is v)      = same-name (z-at s) c v

same-names : (s : Supply) (b t c : Nat) (l : Answers) → derived-names s b t c l ≡ names-by-hand s b c l
same-names s b t c []            = refl
same-names s b t c ((q , a) ∷ l) = adds _ _ a _ _ (same-key s b t c q) (same-names s b t c l)

-- From the evidence to the outcome, at every supply. `expected` has no name and no supply.
derived : (l : Answers) (b t c fuel : Nat) (s : Supply) → search fuel (derived-names s b t c l) (tree-at s b t c) ≡ expected l b t c fuel
derived l b t c fuel s = trans (cong (λ δ → search fuel δ (tree-at s b t c)) (same-names s b t c l)) (mapped l b t c fuel s)
