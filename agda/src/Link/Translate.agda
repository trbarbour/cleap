{-# OPTIONS --safe --cubical-compatible #-}

-- The typed translation relation. An element of `Tr e f A` says, rule by rule, that
-- the lifted computation `f` translates the source expression `e`, and that every
-- choice it makes of its own lies in the region `A`. `f` is any function of the
-- lifted environment, so also a GENERATED one: each rule only asks that `f` unfolds
-- as the construct says, which for a generated body holds by `refl`.
--
-- No rule takes a semantic claim as a premise. The premises are unfoldings, regions
-- and translations of the parts.
module Link.Translate where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies using (Below)
open import Kics.Types
open import Meaning.Demand hiding (join)
open import Meaning.Answers using (firstOr; secondOr; pred)
open import Meaning.Approximation
open import Meaning.Decisions
open import Meaning.Narrow using (atMostᴱ-trans; value-below)
open import Link.Read
open import Link.Follow

------------------------------------------------------------------------
-- Regions of identities

data Region : Set where
  nowhere : Region
  at      : ID → Region
  below   : Supply → Region
  _∪_     : Region → Region → Region
infixr 5 _∪_

infix 4 _∋_ _⊆_
_∋_ : Region → ID → Set
nowhere ∋ i = ⊥
at j    ∋ i = i ≡ j
below s ∋ i = Below s i
(A ∪ B) ∋ i = (A ∋ i) ⊎ (B ∋ i)

_⊆_ : Region → Region → Set
A ⊆ B = (i : ID) → A ∋ i → B ∋ i

-- Needed of two regions whose choices can be demanded together.
Apart : Region → Region → Set
Apart A B = (i : ID) → A ∋ i → B ∋ i → ⊥

------------------------------------------------------------------------
-- The rules

data Tr  : (Γ : Ctx) (τ : Ty) → Exp Γ τ → (Envᴸ Γ → Lifted τ) → Region → Set
data Tr* : (Γ Φ : Ctx) → Args Γ Φ → (Envᴸ Γ → Envᴸ Φ) → Region → Set

-- How a function `F` that is generated from structural recursion unfolds. `next`
-- is the supply of the recursive call. The result of that call is one value, which
-- the body gets whole. A choice in the argument keeps its identity, and both of its
-- branches go on with the same supply: only one of them can be taken.
record Unfolds {Γ : Ctx} {τ : Ty} (F : Supply → Natᴸ → Envᴸ Γ → Lifted τ) (next : Supply → Supply)
  (z : Supply → Envᴸ Γ → Lifted τ) (b : Supply → Envᴸ (Γ ▸ nat ▸ τ) → Lifted τ) : Set where
  field
    at-zero   : (s : Supply) (γ : Envᴸ Γ) → F s zeroᴸ γ ≡ z s γ
    at-suc    : (s : Supply) (n : Natᴸ) (γ : Envᴸ Γ) → F s (sucᴸ n) γ ≡ b s ((γ , n) , F (next s) n γ)
    at-choice : (s : Supply) (i : ID) (l r : Natᴸ) (γ : Envᴸ Γ) → F s (choiceᴺ i l r) γ ≡ choiceOf τ i (F s l γ) (F s r γ)
    at-fail   : (s : Supply) (γ : Envᴸ Γ) → Fails τ (F s failᴺ γ)

-- The regions of a recursion: `all s` for a call with the supply `s`. What one step
-- chooses is apart from all that the steps below it may choose.
record Steps (next : Supply → Supply) (zeros steps all : Supply → Region) : Set where
  field
    zero-in : (s : Supply) → zeros s ⊆ all s
    step-in : (s : Supply) → steps s ⊆ all s
    next-in : (s : Supply) → all (next s) ⊆ all s
    fresh   : (s : Supply) → Apart (all (next s)) (steps s)

data Tr where
  varᵗ  : ∀ {Γ τ f} (x : Var Γ τ) → ((γ : Envᴸ Γ) → f γ ≡ valueᴸ x γ) → Tr Γ τ (var x) f nowhere
  zeroᵗ : ∀ {Γ f} → ((γ : Envᴸ Γ) → f γ ≡ zeroᴸ) → Tr Γ nat zeroᵉ f nowhere
  sucᵗ  : ∀ {Γ e f g A} → ((γ : Envᴸ Γ) → f γ ≡ sucᴸ (g γ)) → Tr Γ nat e g A → Tr Γ nat (sucᵉ e) f A
  failᵗ : ∀ {Γ τ f} → ((γ : Envᴸ Γ) → Fails τ (f γ)) → Tr Γ τ failᵉ f nowhere
  pairᵗ : ∀ {Γ a b f g h A B} → ((γ : Envᴸ Γ) → f γ ≡ pairᴸ (g γ) (h γ))
        → Tr Γ nat a g A → Tr Γ nat b h B → Apart A B → Tr Γ (nat ⊗ nat) (pairᵉ a b) f (A ∪ B)
  -- The two alternatives needn't be apart.
  choiceᵗ : ∀ {Γ τ a b f g h A B} (i : ID) → ((γ : Envᴸ Γ) → f γ ≡ choiceOf τ i (g γ) (h γ))
        → Tr Γ τ a g A → Tr Γ τ b h B → Apart (at i) A → Apart (at i) B → Tr Γ τ (a ⁇ᵉ b) f (at i ∪ A ∪ B)
  bindᵗ : ∀ {Γ σ τ a b f g h A B} → ((γ : Envᴸ Γ) → f γ ≡ h (γ , g γ))
        → Tr Γ σ a g A → Tr (Γ ▸ σ) τ b h B → Apart A B → Tr Γ τ (bindᵉ a b) f (A ∪ B)
  callᵗ : ∀ {Γ Φ τ c as f h gs A B} → ((γ : Envᴸ Γ) → f γ ≡ h (gs γ))
        → Tr* Γ Φ as gs A → Tr Φ τ c h B → Apart A B → Tr Γ τ (call c as) f (A ∪ B)
  recᵗ  : ∀ {Γ τ e z b f g A} {F : Supply → Natᴸ → Envᴸ Γ → Lifted τ} {fz : Supply → Envᴸ Γ → Lifted τ}
          {fb : Supply → Envᴸ (Γ ▸ nat ▸ τ) → Lifted τ} {zeros steps all : Supply → Region}
          (next : Supply → Supply) (s : Supply) → ((γ : Envᴸ Γ) → f γ ≡ F s (g γ) γ) → Unfolds F next fz fb
        → Tr Γ nat e g A → ((s : Supply) → Tr Γ τ z (fz s) (zeros s)) → ((s : Supply) → Tr (Γ ▸ nat ▸ τ) τ b (fb s) (steps s))
        → Steps next zeros steps all → Apart A (all s) → Tr Γ τ (rec e z b) f (A ∪ all s)
  -- A region may be given as a larger one.
  inᵗ   : ∀ {Γ τ e f A B} → A ⊆ B → Tr Γ τ e f A → Tr Γ τ e f B

data Tr* where
  εᵗ   : ∀ {Γ gs} → Tr* Γ ∅ ε gs nowhere
  _▹ᵗ_ : ∀ {Γ Φ σ as a gs A B} {apart : Apart A B}
       → Tr* Γ Φ as (λ γ → fst (gs γ)) A → Tr Γ σ a (λ γ → snd (gs γ)) B → Tr* Γ (Φ ▸ σ) (as ▹ a) gs (A ∪ B)
  in*  : ∀ {Γ Φ as gs A B} → A ⊆ B → Tr* Γ Φ as gs A → Tr* Γ Φ as gs B
