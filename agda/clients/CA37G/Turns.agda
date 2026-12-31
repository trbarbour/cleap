{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37G, what a budget pays for, for any members and any solve.
--
-- * k members need at most one solve for each choice of two or more of them (`all-choices`), and with that budget the work is done (`enough`).
-- * A budget is paid in full, or the work is done and no more was paid (`charged`).
-- * For the work itself, `go`, two budgets one after the other do and pay what one with both amounts does, also the empty solves (`in-parts`). So a stop
--   costs nothing, and nothing is solved again. `turn` also tests whether the limits meet, and then it pays nothing. So several turns can pay less than one.
-- * No turn makes the limits wider (`narrower`). If they meet, a turn pays nothing (`no-need`).
module CA37G.Turns where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; smaller ; Means ; tested ; test-true ; # ; _⊕_ ; arrange)
open import CA15C.Finite using (size)
open import CA23F.Numbers using (plus ; +-zero ; +-suc ; +-comm ; +-assoc ; ≤-refl ; ≤-trans ; ≤-more ; ≤-plus ; ≤-same)
open import CA27F.Union using (power-of)
open import CA30R.Ledger using (larger)
open import CA37G.Walk

private
  chosen : {A : Set} (P : A → Set) (a b : Nat) {x y : A} → (a ≤ b → P x) → (suc b ≤ a → P y) → P (choose (a ≤ᵇ b) x y)
  chosen P a b {x} {y} f g = by (a ≤ᵇ b) (tested a b)
    where
    by : (c : Bool) → Means a b c → P (choose c x y)
    by true  m = f m
    by false m = g m

  one-less : (a : Nat) → a ≤ suc a
  one-less a = subst (a ≤_) (+-comm a 1) (≤-more a 1)

  more-left : (a b : Nat) → a ≤ b + a
  more-left a b = subst (a ≤_) (+-comm a b) (≤-more a b)

  larger-left : (a b : Nat) → a ≤ larger a b
  larger-left a b = chosen (a ≤_) a b (λ l → l) (λ _ → ≤-refl a)

  smaller-left : (a b : Nat) → smaller a b ≤ a
  smaller-left a b = chosen (_≤ a) a b (λ _ → ≤-refl a) (λ l → ≤-trans b (suc b) a (one-less b) l)

module _ {X : Set} (meet : X → X → Maybe (X × Nat)) where
  open Walk meet

  ------------------------------------------------------------------------
  -- 1. How many solves can be left

  need-open : Open → Nat
  need-open (meeting s a m ms d rest) = suc (size ms) + (choices (suc (size ms) + size d) + choices (size rest))
  need-open (within s a W rest)       = need-open W + choices (size rest)

  need : Work → Nat
  need (done s)  = 0
  need (still W) = need-open W

  choices-more : (k m : Nat) → choices m ≤ choices (k + m)
  choices-more zero    m = ≤-refl (choices m)
  choices-more (suc k) m = ≤-trans (choices m) (choices (k + m)) (choices (suc (k + m))) (choices-more k m)
    (≤-trans (choices (k + m)) (choices (k + m) + choices (k + m)) (choices (suc (k + m))) (≤-more (choices (k + m)) _) (more-left (choices (k + m) + choices (k + m)) (k + m)))

  -- With the k members alone and with none: a power of two
  all-choices : (k : Nat) → choices k + suc k ≡ power-of k
  all-choices zero    = refl
  all-choices (suc k) = trans (arrange (k ∷ choices k ∷ 1 ∷ []) ((# 0 ⊕ (# 1 ⊕ # 1)) ⊕ (# 2 ⊕ (# 2 ⊕ # 0))) ((# 1 ⊕ (# 2 ⊕ # 0)) ⊕ (# 1 ⊕ (# 2 ⊕ # 0))) refl)
    (plus (all-choices k) (all-choices k))

  next-need : (s : Nat) (ms : List Member) → need (next s ms) ≤ choices (size ms)
  next-need s []           = tt
  next-need s (a ∷ [])     = tt
  next-need s (a ∷ m ∷ ms) = ≤-same (cong (λ k → suc (size ms) + (choices k + choices (suc (size ms)))) (+-zero (suc (size ms))))

  wrap-need : (s : Nat) (a : Member) (W : Work) (rest : List Member) → need (wrap s a W rest) ≤ need W + choices (size rest)
  wrap-need s a (done k)  rest = next-need _ rest
  wrap-need s a (still W) rest = ≤-refl (need-open W + choices (size rest))

  onward-need : (s : Nat) (a : Member) (ms d rest : List Member) → need (onward s a ms d rest) ≤ size ms + (choices (size ms + size d) + choices (size rest))
  onward-need s a []       d rest = ≤-trans (need (wrap s a (next 0 d) rest)) (need (next 0 d) + choices (size rest)) (choices (size d) + choices (size rest))
    (wrap-need s a (next 0 d) rest) (≤-plus (need (next 0 d)) (choices (size d)) (choices (size rest)) (choices (size rest)) (next-need 0 d) (≤-refl (choices (size rest))))
  onward-need s a (m ∷ ms) d rest = ≤-refl (need-open (meeting s a m ms d rest))

  left : Solved-one → Work
  left (solved-one _ W) = W

  private
    after-need : (s : Nat) (a m : Member) (ms d rest : List Member) (r : Maybe Member) → suc (need (left (after-meet s a ms d rest r))) ≤ need-open (meeting s a m ms d rest)
    after-need s a m ms d rest nothing = ≤-trans (need (onward s a ms d rest)) (size ms + (choices (size ms + size d) + R)) (size ms + (choices (suc (size ms) + size d) + R))
      (onward-need s a ms d rest) (≤-plus (size ms) (size ms) (choices (size ms + size d) + R) (choices (suc (size ms) + size d) + R) (≤-refl (size ms))
        (≤-plus (choices (size ms + size d)) (choices (suc (size ms) + size d)) R R (choices-more 1 (size ms + size d)) (≤-refl R)))
      where R = choices (size rest)
    after-need s a m ms d rest (just c) = chosen (λ W → need W ≤ size ms + (C + R)) (snd a) (snd c)
        (λ _ → ≤-trans (need (next s rest)) R (size ms + (C + R)) (next-need s rest) (≤-trans R (C + R) (size ms + (C + R)) (more-left R C) (more-left (C + R) (size ms))))
        (λ _ → subst (λ k → need (onward s a ms (c ∷ d) rest) ≤ size ms + (choices k + R)) (+-suc (size ms) (size d)) (onward-need s a ms (c ∷ d) rest))
      where
      R = choices (size rest)
      C = choices (suc (size ms) + size d)

  -- Each solve leaves fewer.
  step-need : (W : Open) → suc (need (left (step W))) ≤ need-open W
  step-need (meeting s a m ms d rest) = after-need s a m ms d rest (meet (fst a) (fst m))
  step-need (within s a W rest) with step W | step-need W
  ... | solved-one _ V | l = ≤-trans (suc (need (wrap s a V rest))) (suc (need V) + choices (size rest)) (need-open W + choices (size rest))
    (wrap-need s a V rest) (≤-plus (suc (need V)) (need-open W) (choices (size rest)) (choices (size rest)) l (≤-refl (choices (size rest))))

  Finished : Work → Set
  Finished (done _)  = ⊤
  Finished (still _) = ⊥

  -- With this budget the work is done.
  enough : (g : Nat) (W : Work) (l h p e : Nat) → need W ≤ g → Finished (work (go g W l h p e))
  enough zero    (done s)  l h p e n = tt
  enough zero    (still W) l h p e n = ≤-trans (suc (need (left (step W)))) (need-open W) 0 (step-need W) n
  enough (suc g) (done s)  l h p e n = tt
  enough (suc g) (still W) l h p e n with step W | step-need W
  ... | solved-one x V | m = enough g V l h (suc p) (x + e) (≤-trans (suc (need V)) (need-open W) (suc g) m n)

  -- So these members are counted with as many solves as they have choices of two or more, or with fewer.
  enough-for : (s l h p e : Nat) (ms : List Member) → Finished (work (go (choices (size ms)) (next s ms) l h p e))
  enough-for s l h p e ms = enough (choices (size ms)) (next s ms) l h p e (next-need s ms)

  ------------------------------------------------------------------------
  -- 2. What is paid

  charged : (g : Nat) (W : Work) (l h p e : Nat) → (paid (go g W l h p e) ≡ g + p) ⊎ (Finished (work (go g W l h p e)) × (paid (go g W l h p e) ≤ g + p))
  charged zero    W         l h p e = inl refl
  charged (suc g) (done s)  l h p e = inr (tt , more-left p (suc g))
  charged (suc g) (still W) l h p e with step W
  ... | solved-one x V = by (charged g V l h (suc p) (x + e))
    where
    by : _ → _
    by (inl q)       = inl (trans q (+-suc g p))
    by (inr (f , q)) = inr (f , subst (paid (go g V l h (suc p) (x + e)) ≤_) (+-suc g p) q)

  -- The work and both counts
  record Same (S T : State) : Set where
    field
      same-work  : work S ≡ work T
      same-paid  : paid S ≡ paid T
      same-empty : empty S ≡ empty T
  open Same public

  -- One budget and then another, whatever limits the second one starts from
  in-parts : (g k : Nat) (W : Work) (l h p e l′ h′ : Nat) →
             Same (go k (work (go g W l h p e)) l′ h′ (paid (go g W l h p e)) (empty (go g W l h p e))) (go (g + k) W l h p e)
  in-parts zero    k W l h p e l′ h′ = any-limits k W p e
    where
    any-limits : (k : Nat) (W : Work) (p e : Nat) → Same (go k W l′ h′ p e) (go k W l h p e)
    any-limits zero    W         p e = record { same-work = refl ; same-paid = refl ; same-empty = refl }
    any-limits (suc k) (done s)  p e = record { same-work = refl ; same-paid = refl ; same-empty = refl }
    any-limits (suc k) (still W) p e with step W
    ... | solved-one x V = any-limits k V (suc p) (x + e)
  in-parts (suc g) zero    (done s) l h p e l′ h′ = record { same-work = refl ; same-paid = refl ; same-empty = refl }
  in-parts (suc g) (suc k) (done s) l h p e l′ h′ = record { same-work = refl ; same-paid = refl ; same-empty = refl }
  in-parts (suc g) k (still W) l h p e l′ h′ with step W
  ... | solved-one x V = in-parts g k V l h (suc p) (x + e) l′ h′

  ------------------------------------------------------------------------
  -- 3. The limits over the turns

  record Narrower (S T : State) : Set where
    field
      not-lower  : low S ≤ low T
      not-higher : high T ≤ high S
  open Narrower public

  narrower-go : (g : Nat) (W : Work) (l h p e : Nat) → (l ≤ low (go g W l h p e)) × (high (go g W l h p e) ≤ h)
  narrower-go zero    W         l h p e = larger-left l (lowest W) , smaller-left h (highest W)
  narrower-go (suc g) (done s)  l h p e = larger-left l s , smaller-left h s
  narrower-go (suc g) (still W) l h p e with step W
  ... | solved-one x V = narrower-go g V l h (suc p) (x + e)

  narrower : (g : Nat) (S : State) → Narrower S (turn g S)
  narrower g S = chosen (Narrower S) (high S) (low S) (λ _ → record { not-lower = ≤-refl (low S) ; not-higher = ≤-refl (high S) })
    λ _ → record { not-lower = fst goes ; not-higher = snd goes }
    where goes = narrower-go g (work S) (low S) (high S) (paid S) (empty S)

  -- Limits that meet: nothing changes, and nothing is paid.
  no-need : (g : Nat) (S : State) → high S ≤ low S → turn g S ≡ S
  no-need g S l = cong (λ b → choose b S (go g (work S) (low S) (high S) (paid S) (empty S))) (test-true (high S) (low S) l)
