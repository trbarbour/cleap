{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34B: the two programs. Each has its evidence, made by `derive` when it landed, and all
-- the places below come from there. No path is written in this file.
--
--   joined   the guide's connector problem (CA31A), with the evidence of CA33A
--   change   CA11H's change problem, with the evidence of CA11H
module CA34B.Derived where

open import Agda.Builtin.Nat using (_*_)
open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Types using (Pairᴸ; observePair)
open import Link.Read using (Envᴸ)
open import Link.Translate using (Apart)
open import Meaning.Demand using (∅; _▸_; nat)
open import Search.Programs using (numᴸ)
open import CA11H.Linked using (changeᵗ)
open import CA11H.Workload using (changeᴸ)
open import CA31A.Stock using (joinedᴸ)
open import CA32B.Prices using (Price; the-draw; add)
open import CA33A.Linked using (joinedᵗ)
open import CA33Q.Names using (Said)
open import CA33Q.Mapped using (names-at; tree-at; expected; mapped)
open import CA34B.Agree
open import CA34B.Sites

data Program : Set where
  joined change : Program

numbers : (t b c : Nat) → Envᴸ (∅ ▸ nat ▸ nat ▸ nat)
numbers t b c = ((tt , numᴸ t) , numᴸ b) , numᴸ c

-- The callee's supply, as in CA33A and CA11H: the call is at s, and its callee at the left.
tree : Program → Supply → (t b c : Nat) → Tree (Nat × Nat)
tree joined s t b c = observePair (joinedᴸ (left s) (numᴸ t) (numᴸ b) (numᴸ c))
tree change s t b c = observePair (changeᴸ (left s) (numᴸ t) (numᴸ b) (numᴸ c))

draws : Program → Supply → (t b c : Nat) → List Site
draws joined s t b c = sites (joinedᵗ (left s)) (numbers t b c)
draws change s t b c = sites (changeᵗ (left s)) (numbers t b c)

------------------------------------------------------------------------
-- 1. Both have two draws, and every choice is in one of them.

first second : List Site → Maybe Site
first []           = nothing
first (σ ∷ _)      = just σ
second []          = nothing
second (_ ∷ l)     = first l

all-covered : (s : Supply) → Covered (joinedᵗ s) × Covered (changeᵗ s)
all-covered s = _

module _ (s : Supply) (t b c : Nat) where

  -- Agda finds the two sites from the list. They are the only unknowns here.
  two-draws : (p : Program) → Σ Site λ σ → Σ Site λ τ → draws p s t b c ≡ σ ∷ τ ∷ []
  two-draws joined = _ , _ , refl
  two-draws change = _ , _ , refl

  site-x site-y : Program → Site
  site-x p = fst (two-draws p)
  site-y p = fst (snd (two-draws p))

  x-up-to : (p : Program) → Up-to (site-x p) b
  x-up-to joined = record { own-key = λ _ → refl ; own-next = λ _ → refl ; numeral = refl ; whole = refl }
  x-up-to change = record { own-key = λ _ → refl ; own-next = λ _ → refl ; numeral = refl ; whole = refl }

  y-up-to : (p : Program) → Up-to (site-y p) c
  y-up-to joined = record { own-key = λ _ → refl ; own-next = λ _ → refl ; numeral = refl ; whole = refl }
  y-up-to change = record { own-key = λ _ → refl ; own-next = λ _ → refl ; numeral = refl ; whole = refl }

  -- That the draws are independent comes from the evidence too.
  independent : (p : Program) → Apart (region (site-x p)) (region (site-y p))
  independent joined = fst (fst (separate (joinedᵗ (left s)) (numbers t b c)))
  independent change = fst (fst (separate (changeᵗ (left s)) (numbers t b c)))

names : Program → Supply → (t b c : Nat) → List Said → Decisions
names p s t b c = translate (site-x s t b c p) (site-y s t b c p) b c

------------------------------------------------------------------------
-- 2. The agreement with the emitted tree, at every supply, for any answers, numbers and fuel

price : Program → Nat → Nat
price joined y = (y + (y + y)) + y
price change y = y + y

-- `problem` also asks for the supplies of `settled`, `minus` and `+`. These choose nothing, and
-- their results don't depend on them, so that any supply will do. The places of the draws matter.

derived : (p : Program) (l : List Said) (t b c fuel : Nat) (s : Supply)
        → search fuel (names p s t b c l) (tree p s t b c) ≡ after-answers l t b c fuel (price p)
derived joined l t b c fuel s =
  agrees (site-x s t b c joined) (site-y s t b c joined) b c (x-up-to s t b c joined) (y-up-to s t b c joined) (independent s t b c joined)
    l t fuel (price joined) (tree joined s t b c) s s s (add s (add s the-draw (add s the-draw the-draw)) the-draw) refl λ _ → refl
derived change l t b c fuel s =
  agrees (site-x s t b c change) (site-y s t b c change) b c (x-up-to s t b c change) (y-up-to s t b c change) (independent s t b c change)
    l t fuel (price change) (tree change s t b c) s s s (add s the-draw the-draw) refl λ _ → refl

any-two-supplies : (p : Program) (l : List Said) (t b c fuel : Nat) (s s′ : Supply)
                 → search fuel (names p s t b c l) (tree p s t b c) ≡ search fuel (names p s′ t b c l) (tree p s′ t b c)
any-two-supplies p l t b c fuel s s′ = trans (derived p l t b c fuel s) (sym (derived p l t b c fuel s′))

------------------------------------------------------------------------
-- 3. For the connector the derived names are the ones that CA33Q wrote by hand.

as-by-hand : (l : List Said) (t b c : Nat) (s : Supply) → names joined s t b c l ≡ names-at s b c l
as-by-hand l t b c s = same-names (site-x s t b c joined) (site-y s t b c joined) b c (x-up-to s t b c joined) (y-up-to s t b c joined) (independent s t b c joined) l
