{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17C, how many subtrees the switching search holds, pending or waiting. The
-- threshold is looked at only between rounds, and yet it bounds a round: with the limit
-- raised by one, each choice that waits gives two items without a price to spend, and an
-- item without one leaves at most one subtree behind. So a round that is kept holds at
-- most twice the threshold, at any moment. After the change there are at most as many
-- subtrees as the limit, and one more. These are numbers of subtrees, not of bytes.
module CA17C.Held where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA10E.Budgets using (≤-trans)
open import CA11F.Machine as F using (onto; length)
open import CA11F.Work using (+-mono; ≤-+)
open import CA14G.Machine
open import CA14G.Rounds using (module Repeated)
open import CA17C.Agreement using (exceeds-less; +-zero)
open import CA17C.Switch hiding (limit)

private variable
  S A : Set

held : State S A → Nat
held (state n x (keeping σ))   = length (Keep.now σ) + length (Keep.later σ)
held (state n x (repeating σ)) = length (Again.frontier σ)

private
  +-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
  +-suc zero    n = refl
  +-suc (suc m) n = cong suc (+-suc m n)

------------------------------------------------------------------------
-- A kept round, after the first

module Kept-round where
  open Keep

  -- Items that can't pay for an open choice
  Unpaid : List (Item A) → Set
  Unpaid []               = ⊤
  Unpaid (item n δ t ∷ k) = (n ≡ 0) × Unpaid k

  size : Keep.State A → Nat
  size σ = length (now σ) + length (later σ)

  private
    Fine : Nat → Keep.State A → Set
    Fine m σ = Unpaid (now σ) × (size σ ≤ m)

    fewer : (m a : Nat) → suc a ≤ m → a ≤ m
    fewer m a p = ≤-trans a (suc a) m (≤-suc a a (≤-refl a)) p

  advance-fine  : (m : Nat) (vs : List A) (ws : List (Waiting A)) (δ : Decisions) (t : Tree A) (k : List (Item A))
                → Unpaid k → suc (length k + length ws) ≤ m → Fine m (advance vs ws 0 δ t k)
  advanceC-fine : (d : Maybe Bool) (m : Nat) (vs : List A) (ws : List (Waiting A)) (δ : Decisions) (i : ID) (l r : Tree A) (k : List (Item A))
                → Unpaid k → suc (length k + length ws) ≤ m → Fine m (advanceC d vs ws 0 δ i l r k)
  advance-fine m vs ws δ (ret _)        k u p = u , fewer m (length k + length ws) p
  advance-fine m vs ws δ (choice i l r) k u p = advanceC-fine (decided i δ) m vs ws δ i l r k u p
  advance-fine m vs ws δ fail           k u p = u , fewer m (length k + length ws) p
  advanceC-fine (just false) m vs ws δ i l r k u p = (refl , u) , p
  advanceC-fine (just true)  m vs ws δ i l r k u p = (refl , u) , p
  advanceC-fine nothing      m vs ws δ i l r k u p = u , subst (_≤ m) (sym (+-suc (length k) (length ws))) p

  resume-fine : (q m : Nat) (σ : Keep.State A) → Fine m σ → Fine m (Keep.resume q σ)
  resume-fine zero    m σ                                 f = f
  resume-fine (suc q) m (state vs [] ws)                  f = f
  resume-fine (suc q) m (state vs (item .0 δ t ∷ k) ws) ((refl , u) , p) = resume-fine q m (advance vs ws 0 δ t k) (advance-fine m vs ws δ t k u p)

  opened-unpaid : (ws : List (Waiting A)) (k : List (Item A)) → Unpaid k → Unpaid (opened 0 ws k)
  opened-unpaid []                   k u = u
  opened-unpaid (waits δ i l r ∷ ws) k u = opened-unpaid ws _ (refl , refl , u)

  opened-length : (ws : List (Waiting A)) (k : List (Item A)) → length (opened 0 ws k) ≡ length ws + (length ws + length k)
  opened-length []                   k = refl
  opened-length (waits δ i l r ∷ ws) k = trans (opened-length ws _)
    (trans (cong (length ws +_) (trans (+-suc (length ws) _) (cong suc (+-suc (length ws) (length k))))) (+-suc (length ws) _))

  raised-fine : (vs : List A) (ws : List (Waiting A)) → Fine (length ws + length ws) (raise 0 (state vs [] ws))
  raised-fine vs ws = opened-unpaid ws [] tt ,
    subst (_≤ length ws + length ws) (sym (trans (+-zero _) (trans (opened-length ws []) (cong (length ws +_) (+-zero (length ws)))))) (≤-refl (length ws + length ws))

------------------------------------------------------------------------
-- A round from the root

module Repeated-round where
  open Again
  open Repeated using (limit)

  -- Each item's limit and the number of items behind it are together at most m.
  Fits : Nat → List (Item′ A) → Set
  Fits m []                = ⊤
  Fits m (item′ f δ t ∷ k) = (length k + limit f ≤ m) × Fits m k

  private
    lower : (a b m : Nat) → a + suc b ≤ m → suc (a + b) ≤ m
    lower a b m p = subst (_≤ m) (+-suc a b) p

    less : (a b m : Nat) → a + suc b ≤ m → a + b ≤ m
    less a b m p = ≤-trans (a + b) (suc (a + b)) m (≤-suc (a + b) (a + b) (≤-refl (a + b))) (lower a b m p)

  advance-fits  : (m : Nat) (vs : List A) (s : Status) (f : Left) (δ : Decisions) (t : Tree A) (k : List (Item′ A))
                → length k + limit f ≤ m → Fits m k → Fits m (frontier (advance vs s f δ t k))
  advanceC-fits : (d : Maybe Bool) (m : Nat) (vs : List A) (s : Status) (f : Left) (δ : Decisions) (i : ID) (l r : Tree A) (k : List (Item′ A))
                → length k + limit f ≤ m → Fits m k → Fits m (frontier (advanceC d vs s f δ i l r k))
  advance-fits m vs s (before _ _) δ (ret _)        k p u = u
  advance-fits m vs s (within _)   δ (ret _)        k p u = u
  advance-fits m vs s f            δ (choice i l r) k p u = advanceC-fits (decided i δ) m vs s f δ i l r k p u
  advance-fits m vs s f            δ fail           k p u = u
  advanceC-fits (just false) m vs s f                  δ i l r k p u = p , u
  advanceC-fits (just true)  m vs s f                  δ i l r k p u = p , u
  advanceC-fits nothing      m vs s (before zero g)    δ i l r k p u = lower (length k) g m p , less (length k) g m p , u
  advanceC-fits nothing      m vs s (before (suc n) g) δ i l r k p u = lower (length k) (n + suc g) m p , less (length k) (n + suc g) m p , u
  advanceC-fits nothing      m vs s (within zero)      δ i l r k p u = u
  advanceC-fits nothing      m vs s (within (suc n))   δ i l r k p u = lower (length k) n m p , less (length k) n m p , u

  resume-fits : (q m : Nat) (σ : Again.State A) → Fits m (frontier σ) → Fits m (frontier (Again.resume q σ))
  resume-fits zero    m σ                             u       = u
  resume-fits (suc q) m (state vs s [])               u       = u
  resume-fits (suc q) m (state vs s (item′ f δ t ∷ k)) (p , u) = resume-fits q m (advance vs s f δ t k) (advance-fits m vs s f δ t k p u)

  few : (m : Nat) (k : List (Item′ A)) → Fits m k → length k ≤ suc m
  few m []                u       = tt
  few m (item′ f δ t ∷ k) (p , _) = ≤-trans (length k) (length k + limit f) m (≤-+ (length k) (limit f)) p

------------------------------------------------------------------------
-- The switching search

Repeating : State S A → Set
Repeating (state _ _ (keeping _))   = ⊥
Repeating (state _ _ (repeating _)) = ⊤

module _ (build : S → Tree A) (δ : Decisions) (θ : Nat) where
  private
    larger : (a b : Nat) → a ≤ b → a + a ≤ b + b
    larger a b p = +-mono a a b b p p

  -- A round that follows a kept one, whether it is kept too or begins at the root: at
  -- most 2 θ subtrees, or one more than its limit. This holds after any quota.
  Bounded : State S A → Set
  Bounded s@(state n x (keeping _))   = held s ≤ θ + θ
  Bounded s@(state n x (repeating _)) = held s ≤ suc n

  bounded : (q n : Nat) (x : S) (vs : List A) (ws : List (Waiting A)) → Bounded (resume build δ q (next build δ θ (state n x (keeping (Keep.state vs [] ws)))))
  bounded q n x vs ws = by (exceeds θ ws) refl
    where
    by : (b : Bool) → exceeds θ ws ≡ b → Bounded (resume build δ q (turn build δ b n x vs ws))
    by true  e = Repeated-round.few (n + 1) _ (Repeated-round.resume-fits q (n + 1) _ (≤-refl (n + 1) , tt))
    by false e = ≤-trans (Kept-round.size (Keep.resume q (Keep.raise 0 (Keep.state vs [] ws)))) (length ws + length ws) (θ + θ)
      (snd (Kept-round.resume-fine q (length ws + length ws) (Keep.raise 0 (Keep.state vs [] ws)) (Kept-round.raised-fine vs ws))) (larger (length ws) θ (exceeds-less θ ws e))

  -- And every later round
  repeats : (q n : Nat) (x : S) (vs : List A) → held (resume build δ q (next build δ θ (state n x (repeating (Again.state vs cut []))))) ≤ suc (n + 1)
  repeats q n x vs = Repeated-round.few (n + 1) _ (Repeated-round.resume-fits q (n + 1) _ (≤-refl (n + 1) , tt))

  -- It never changes back.
  stays : (q : Nat) (s : State S A) → Repeating s → Repeating (next build δ θ (resume build δ q s))
  stays q (state n x (repeating σ)) r = by (Again.resume q σ)
    where
    by : (σ : Again.State A) → Repeating (next build δ θ (state n x (repeating σ)))
    by (Again.state vs exhausted [])      = tt
    by (Again.state vs cut [])            = tt
    by (Again.state vs exhausted (_ ∷ _)) = tt
    by (Again.state vs cut (_ ∷ _))       = tt
