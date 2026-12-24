{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11F, how long a run is and how much it keeps. `work` is EXACTLY the number
-- of transitions that are left, so each one makes it smaller by one and a quota
-- drains a state if and only if it reaches that number. `size` is a bound that
-- doesn't follow the decisions. What is pending is at most one item for each open
-- choice on a path, and one more.
module CA11F.Work where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA10E.Budgets using (≤-trans)
open import CA11F.Machine
open import CA11F.Meaning
open import Agda.Builtin.Nat using (_-_)

private variable
  A : Set

------------------------------------------------------------------------
-- Arithmetic

+-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
+-assoc zero    b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

+-mono : (a b c d : Nat) → a ≤ c → b ≤ d → a + b ≤ c + d
+-mono zero    b zero    d p q = q
+-mono zero    b (suc c) d p q = ≤-suc b (c + d) (+-mono zero b c d tt q)
+-mono (suc a) b (suc c) d p q = +-mono a b c d p q

≤-+ : (a b : Nat) → a ≤ a + b
≤-+ zero    b = tt
≤-+ (suc a) b = ≤-+ a b

none-left : (w q : Nat) → w ≤ q → w - q ≡ zero
none-left zero    zero    p = refl
none-left zero    (suc q) p = refl
none-left (suc w) (suc q) p = none-left w q p

covered : (w q : Nat) → w - q ≡ zero → w ≤ q
covered zero    q       e = tt
covered (suc w) zero    e = subst (λ { zero → ⊥ ; (suc _) → ⊤ }) e tt
covered (suc w) (suc q) e = covered w q e

------------------------------------------------------------------------
-- The number of transitions

cost  : Nat → Decisions → Tree A → Nat
costC : Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Nat
cost n δ (ret _)        = 1
cost n δ (choice i l r) = costC (decided i δ) n δ i l r
cost n δ fail           = 1
costC (just false) n       δ i l r = suc (cost n δ l)
costC (just true)  n       δ i l r = suc (cost n δ r)
costC nothing      zero    δ i l r = 1
costC nothing      (suc n) δ i l r = suc (cost n ((i , false) ∷ δ) l + cost n ((i , true) ∷ δ) r)

total : List (Item A) → Nat
total []               = zero
total (item n δ t ∷ k) = cost n δ t + total k

work : State A → Nat
work σ = total (frontier σ)

advance-work  : (vs : List A) (s : Status) (n : Nat) (δ : Decisions) (t : Tree A) (k : List (Item A))
              → suc (work (advance vs s n δ t k)) ≡ cost n δ t + total k
advanceC-work : (d : Maybe Bool) (vs : List A) (s : Status) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (k : List (Item A))
              → suc (work (advanceC d vs s n δ i l r k)) ≡ costC d n δ i l r + total k
advance-work vs s n δ (ret _)        k = refl
advance-work vs s n δ (choice i l r) k = advanceC-work (decided i δ) vs s n δ i l r k
advance-work vs s n δ fail           k = refl
advanceC-work (just false) vs s n       δ i l r k = refl
advanceC-work (just true)  vs s n       δ i l r k = refl
advanceC-work nothing      vs s zero    δ i l r k = refl
advanceC-work nothing      vs s (suc n) δ i l r k = cong suc (sym (+-assoc (cost n ((i , false) ∷ δ) l) _ (total k)))

-- Each transition does one unit of the work.
work-left : (q : Nat) (σ : State A) → work (resume q σ) ≡ work σ - q
work-left zero    σ               = refl
work-left (suc q) (state vs s []) = refl
work-left (suc q) (state vs s (item n δ t ∷ k)) =
  trans (work-left q (advance vs s n δ t k)) (cong (_- suc q) (advance-work vs s n δ t k))

no-work : (σ : State A) → work σ ≡ zero → Drained σ
no-work (state vs s [])               e = tt
no-work (state vs s (item n δ t ∷ k)) e =
  subst (λ { zero → ⊥ ; (suc _) → ⊤ }) (trans (advance-work vs s n δ t k) e) tt

drained-no-work : (σ : State A) → Drained σ → work σ ≡ zero
drained-no-work (state vs s []) d = refl

-- A quota is enough exactly when it is at least the work.
drains : (q : Nat) (σ : State A) → work σ ≤ q → Drained (resume q σ)
drains q σ p = no-work (resume q σ) (trans (work-left q σ) (none-left (work σ) q p))

drains-only : (q : Nat) (σ : State A) → Drained (resume q σ) → work σ ≤ q
drains-only q σ d = covered (work σ) q (trans (sym (work-left q σ)) (drained-no-work (resume q σ) d))

------------------------------------------------------------------------
-- A bound that can be read off the tree, for any fuel and decisions

nodes : Tree A → Nat
nodes (ret _)        = 1
nodes (choice _ l r) = suc (nodes l + nodes r)
nodes fail           = 1

cost≤nodes  : (n : Nat) (δ : Decisions) (t : Tree A) → cost n δ t ≤ nodes t
costC≤nodes : (d : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → costC d n δ i l r ≤ suc (nodes l + nodes r)
cost≤nodes n δ (ret _)        = tt
cost≤nodes n δ (choice i l r) = costC≤nodes (decided i δ) n δ i l r
cost≤nodes n δ fail           = tt
costC≤nodes (just false) n δ i l r = ≤-trans (cost n δ l) (nodes l) _ (cost≤nodes n δ l) (≤-+ (nodes l) (nodes r))
costC≤nodes (just true)  n δ i l r = +-mono zero (cost n δ r) (nodes l) (nodes r) tt (cost≤nodes n δ r)
costC≤nodes nothing zero    δ i l r = tt
costC≤nodes nothing (suc n) δ i l r = +-mono (cost n _ l) _ (nodes l) _ (cost≤nodes n _ l) (cost≤nodes n _ r)

size : List (Item A) → Nat
size []               = zero
size (item _ _ t ∷ k) = nodes t + size k

total≤size : (k : List (Item A)) → total k ≤ size k
total≤size []               = tt
total≤size (item n δ t ∷ k) = +-mono (cost n δ t) _ (nodes t) _ (cost≤nodes n δ t) (total≤size k)

-- Any state can be finished.
finish : State A → State A
finish σ = resume (size (frontier σ)) σ

finish-drained : (σ : State A) → Drained (finish σ)
finish-drained σ = drains (size (frontier σ)) σ (total≤size (frontier σ))

finish-reports : (σ : State A) → reported (finish σ) ≡ ⟦ σ ⟧
finish-reports σ = trans (sym (drained-means (finish σ) (finish-drained σ))) (resume-means (size (frontier σ)) σ)

-- After any pause, finishing gives the search's own result.
finish-agrees : (q n : Nat) (δ : Decisions) (t : Tree A) → reported (finish (resume q (start n δ t))) ≡ search n δ t
finish-agrees q n δ t =
  trans (finish-reports (resume q (start n δ t))) (trans (resume-means q (start n δ t)) (start-means n δ t))

------------------------------------------------------------------------
-- What is kept

-- A number for each item that no choice increases and that an open one decreases.
record Potential (A : Set) : Set where
  field
    amount  : Nat → Tree A → Nat
    leftᵈ   : (n : Nat) (i : ID) (l r : Tree A) → amount n l ≤ amount n (choice i l r)
    rightᵈ  : (n : Nat) (i : ID) (l r : Tree A) → amount n r ≤ amount n (choice i l r)
    leftᵒ   : (n : Nat) (i : ID) (l r : Tree A) → suc (amount n l) ≤ amount (suc n) (choice i l r)
    rightᵒ  : (n : Nat) (i : ID) (l r : Tree A) → suc (amount n r) ≤ amount (suc n) (choice i l r)
open Potential

by-fuel : Potential A
by-fuel = record { amount = λ n _ → n ; leftᵈ = λ n _ _ _ → ≤-refl n ; rightᵈ = λ n _ _ _ → ≤-refl n ; leftᵒ = λ n _ _ _ → ≤-refl n ; rightᵒ = λ n _ _ _ → ≤-refl n }

by-height : Potential A
by-height = record
  { amount = λ _ → height
  ; leftᵈ  = λ _ i l r → ≤-suc (height l) _ (fst (sides l r))
  ; rightᵈ = λ _ i l r → ≤-suc (height r) _ (snd (sides l r))
  ; leftᵒ  = λ _ i l r → fst (sides l r)
  ; rightᵒ = λ _ i l r → snd (sides l r)
  }
  where
  sides : (l r : Tree A) → (height l ≤ max (height l) (height r)) × (height r ≤ max (height l) (height r))
  sides l r = max-≤ (height l) (height r) _ (≤-refl (max (height l) (height r)))

module _ (P : Potential A) (N : Nat) where

  -- Each item's number and the items behind it are together at most `N`.
  Fits : List (Item A) → Set
  Fits []               = ⊤
  Fits (item n δ t ∷ k) = (length k + amount P n t ≤ N) × Fits k

  private
    lower : (m a b : Nat) → a ≤ b → m + b ≤ N → m + a ≤ N
    lower m a b p q = ≤-trans (m + a) (m + b) N (+-mono m a m b (≤-refl m) p) q

    -- One item more behind it, if its number is one less.
    shift : (m a b : Nat) → suc a ≤ b → suc m + a ≤ m + b
    shift zero    a b p = p
    shift (suc m) a b p = shift m a b p

    one-more : (m a b : Nat) → suc a ≤ b → m + b ≤ N → suc m + a ≤ N
    one-more m a b p q = ≤-trans (suc m + a) (m + b) N (shift m a b p) q

  advance-fits  : (vs : List A) (s : Status) (n : Nat) (δ : Decisions) (t : Tree A) (k : List (Item A))
                → Fits (item n δ t ∷ k) → Fits (frontier (advance vs s n δ t k))
  advanceC-fits : (d : Maybe Bool) (vs : List A) (s : Status) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (k : List (Item A))
                → Fits (item n δ (choice i l r) ∷ k) → Fits (frontier (advanceC d vs s n δ i l r k))
  advance-fits vs s n δ (ret _)        k (_ , f) = f
  advance-fits vs s n δ (choice i l r) k f       = advanceC-fits (decided i δ) vs s n δ i l r k f
  advance-fits vs s n δ fail           k (_ , f) = f
  advanceC-fits (just false) vs s n       δ i l r k (p , f) = lower (length k) _ _ (leftᵈ P n i l r) p , f
  advanceC-fits (just true)  vs s n       δ i l r k (p , f) = lower (length k) _ _ (rightᵈ P n i l r) p , f
  advanceC-fits nothing      vs s zero    δ i l r k (_ , f) = f
  advanceC-fits nothing      vs s (suc n) δ i l r k (p , f) =
    one-more (length k) (amount P n l) _ (leftᵒ P n i l r) p ,
    lower (length k) (amount P n r) _ (≤-trans (amount P n r) (suc (amount P n r)) _ (≤-suc (amount P n r) _ (≤-refl (amount P n r))) (rightᵒ P n i l r)) p ,
    f

  resume-fits : (q : Nat) (σ : State A) → Fits (frontier σ) → Fits (frontier (resume q σ))
  resume-fits zero    σ                             f = f
  resume-fits (suc q) (state vs s [])               f = f
  resume-fits (suc q) (state vs s (item n δ t ∷ k)) f = resume-fits q (advance vs s n δ t k) (advance-fits vs s n δ t k f)

  few : (k : List (Item A)) → Fits k → length k ≤ suc N
  few []               f       = tt
  few (item n δ t ∷ k) (p , _) = ≤-trans (length k) (length k + amount P n t) N (≤-+ (length k) (amount P n t)) p

  pending≤ : (q n : Nat) (δ : Decisions) (t : Tree A) → amount P n t ≤ N → pending (resume q (start n δ t)) ≤ suc N
  pending≤ q n δ t p = few (frontier (resume q (start n δ t))) (resume-fits q (start n δ t) (p , tt))

-- At every pause, whatever the quota.
pending≤fuel : (q n : Nat) (δ : Decisions) (t : Tree A) → pending (resume q (start n δ t)) ≤ suc n
pending≤fuel q n δ t = pending≤ by-fuel n q n δ t (≤-refl n)

pending≤height : (q n : Nat) (δ : Decisions) (t : Tree A) → pending (resume q (start n δ t)) ≤ suc (height t)
pending≤height q n δ t = pending≤ by-height (height t) q n δ t (≤-refl (height t))
