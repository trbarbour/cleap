{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38D: for one direct count (CA37G's, for any members and any solve), limits that are better at the beginning never cost a solve. After the same
-- budgets in the same turns, the count with the cap is either at the same place with limits that are no wider, or it has stopped with no more solves
-- (`never-more`). CA37G tests its limits at the beginning of a turn only. So the cap saves something if the budget comes in several turns.
module CA38D.Fewer where

open import Kics.Base
open import Kics.Bag using (sym ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; smaller ; Means ; tested ; test-true ; smaller-greatest ; smaller-fits)
open import CA23F.Numbers using (≤-refl ; ≤-trans ; ≤-same)
open import CA30R.Ledger using (larger)
open import CA37G.Walk

module _ {X : Set} (meet : X → X → Maybe (X × Nat)) where
  open Walk meet

  turns : List Nat → State → State
  turns []       S = S
  turns (g ∷ gs) S = turns gs (turn g S)

  -- `T` is as far as S, or it has stopped and paid no more.
  data Ahead (T S : State) : Set where
    level   : work T ≡ work S → paid T ≡ paid S → low S ≤ low T → high T ≤ high S → Ahead T S
    stopped : high T ≤ low T → paid T ≤ paid S → Ahead T S

  private
    larger-up : (a b c : Nat) → a ≤ b → larger a c ≤ larger b c
    larger-up a b c l = by (a ≤ᵇ c) (tested a c) (b ≤ᵇ c) (tested b c)
      where
      up : (a : Nat) → a ≤ suc a
      up zero    = tt
      up (suc a) = up a
      by : (p : Bool) → Means a c p → (q : Bool) → Means b c q → choose p c a ≤ choose q c b
      by true  _ true  _ = ≤-refl c
      by true  _ false m = ≤-trans c (suc c) b (up c) m
      by false _ true  m = ≤-trans a b c l m
      by false _ false _ = l

    smaller-up : (a b c : Nat) → a ≤ b → smaller a c ≤ smaller b c
    smaller-up a b c l = smaller-greatest b c (smaller a c) (≤-trans (smaller a c) a b (fst fits) l) (snd fits)
      where fits = smaller-fits a c (smaller a c) (≤-refl (smaller a c))

    pays-up : (g : Nat) (W : Work) (l h p e : Nat) → p ≤ paid (go g W l h p e)
    pays-up zero    W         l h p e = ≤-refl p
    pays-up (suc g) (done s)  l h p e = ≤-refl p
    pays-up (suc g) (still W) l h p e with step W
    ... | solved-one x V = ≤-trans p (suc p) _ (up p) (pays-up g V l h (suc p) (x + e))
      where
      up : (a : Nat) → a ≤ suc a
      up zero    = tt
      up (suc a) = up a

    turn-up : (g : Nat) (S : State) → paid S ≤ paid (turn g S)
    turn-up g S = by (high S ≤ᵇ low S)
      where
      by : (c : Bool) → paid S ≤ paid (choose c S (go g (work S) (low S) (high S) (paid S) (empty S)))
      by true  = ≤-refl (paid S)
      by false = pays-up g (work S) (low S) (high S) (paid S) (empty S)

    -- The same work with the same budget
    both-go : (g : Nat) (W : Work) (l l′ h h′ p e e′ : Nat) → l ≤ l′ → h′ ≤ h → Ahead (go g W l′ h′ p e′) (go g W l h p e)
    both-go zero    W         l l′ h h′ p e e′ a b = level refl refl (larger-up l l′ (lowest W) a) (smaller-up h′ h (highest W) b)
    both-go (suc g) (done s)  l l′ h h′ p e e′ a b = level refl refl (larger-up l l′ s a) (smaller-up h′ h s b)
    both-go (suc g) (still W) l l′ h h′ p e e′ a b with step W
    ... | solved-one x V = both-go g V l l′ h h′ (suc p) (x + e) (x + e′) a b

    halt : (g : Nat) (S : State) → high S ≤ low S → turn g S ≡ S
    halt g S m = cong (λ b → choose b S (go g (work S) (low S) (high S) (paid S) (empty S))) (test-true (high S) (low S) m)

  ahead-turn : (g : Nat) (T S : State) → Ahead T S → Ahead (turn g T) (turn g S)
  ahead-turn g T S (stopped m q) = subst (λ V → Ahead V (turn g S)) (sym (halt g T m)) (stopped m (≤-trans (paid T) (paid S) (paid (turn g S)) q (turn-up g S)))
  ahead-turn g T@(state W l′ h′ p e′) S@(state _ l h _ e) (level refl refl a b) = by (h′ ≤ᵇ l′) (tested h′ l′) (h ≤ᵇ l) (tested h l)
    where
    by : (c : Bool) → Means h′ l′ c → (d : Bool) → Means h l d → Ahead (choose c T (go g W l′ h′ p e′)) (choose d S (go g W l h p e))
    by true  m true  _ = stopped m (≤-refl p)
    by true  m false _ = stopped m (pays-up g W l h p e)
    by false m true  n = ⊥-elim (never l′ (≤-trans (suc l′) h′ l′ m (≤-trans h′ h l′ b (≤-trans h l l′ n a))))
      where
      never : (a : Nat) → suc a ≤ a → ⊥
      never (suc a) q = never a q
    by false _ false _ = both-go g W l l′ h h′ p e e′ a b

  -- Whatever the budgets are, and whatever solves a turn goes on with
  never-more : (gs : List Nat) (T S : State) → Ahead T S → paid (turns gs T) ≤ paid (turns gs S)
  never-more []       T S (level _ q _ _) = ≤-same q
  never-more []       T S (stopped _ q)   = q
  never-more (g ∷ gs) T S a               = never-more gs (turn g T) (turn g S) (ahead-turn g T S a)

  -- Two beginnings with the same members
  from-the-start : (gs : List Nat) (l l′ h h′ : Nat) (ms : List Member) → l ≤ l′ → h′ ≤ h → paid (turns gs (begin l′ h′ ms)) ≤ paid (turns gs (begin l h ms))
  from-the-start gs l l′ h h′ ms a b = never-more gs (begin l′ h′ ms) (begin l h ms) (both-go 0 (next 0 ms) l l′ h h′ 0 0 0 a b)
