{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38H, the walk with known answers beside CA37G's own, for any members. `sure`: if an answer is known, the solve would find nothing. That is asked
-- only of work with a property `Fine` that lasts through the walk.
--
-- * A known answer does to the work what the solve would do (`drop-is-step`).
-- * So the walk ends where CA37G's walk ends with a credit for both the solves and the known answers that were used. CA37G pays for all of them (`as-landed`).
-- * Each solve and each known answer makes the work smaller (`drop-need`). With enough of both credits the work is done (`enough-of-both`).
-- * The walk stops only if it is done or a credit is used up (`why-stopped`).
module CA38H.Landed where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; Means ; tested)
open import CA15C.Finite using (size)
open import CA23F.Numbers using (+-suc ; +-comm ; +-assoc ; ≤-refl ; ≤-trans ; ≤-more ; ≤-plus ; ≤-same)
open import CA37G.Turns using (Finished ; need ; need-open ; onward-need ; wrap-need ; step-need) renaming (left to left-before)
open import CA37G.Walk
open import CA38G.Steps using (module One)
open import CA38H.Skip

module Landed {X : Set} (meet : X → X → Maybe (X × Nat)) (known : X → X → Bool) where
  open Walk meet
  open One meet
  open Skip meet known

  ------------------------------------------------------------------------
  -- 1. The measure. It needs no premise.

  drop-need : (W : Open) → suc (need meet (drop W)) ≤ need-open meet W
  drop-need (meeting s a m ms d rest) = ≤-trans (need meet (onward s a ms d rest)) (size ms + (choices (size ms + size d) + R)) (size ms + (choices (suc (size ms) + size d) + R))
    (onward-need meet s a ms d rest) (≤-plus (size ms) (size ms) (choices (size ms + size d) + R) (choices (suc (size ms) + size d) + R) (≤-refl (size ms))
      (≤-plus (choices (size ms + size d)) (choices (suc (size ms) + size d)) R R (one-more (size ms + size d)) (≤-refl R)))
    where
    R = choices (size rest)
    one-more : (k : Nat) → choices k ≤ choices (suc k)
    one-more k = ≤-trans (choices k) (choices k + choices k) (k + (choices k + choices k)) (≤-more (choices k) (choices k)) (subst (choices k + choices k ≤_) (+-comm (choices k + choices k) k) (≤-more (choices k + choices k) k))
  drop-need (within s a W rest) = ≤-trans (suc (need meet (wrap s a (drop W) rest))) (suc (need meet (drop W)) + choices (size rest)) (need-open meet W + choices (size rest))
    (wrap-need meet s a (drop W) rest) (≤-plus (suc (need meet (drop W))) (need-open meet W) (choices (size rest)) (choices (size rest)) (drop-need W) (≤-refl (choices (size rest))))

  enough-of-both : (g q : Nat) (W : Work) (p e z : Nat) → need meet W ≤ g → need meet W ≤ q → Finished meet (left-work (walk g q W p e z))
  enough-of-both g q (done s)  p e z a b = tt
  enough-of-both g q (still W) p e z a b = by g q a b (known-next W)
    where
    N = need-open meet W
    never : {A : Set} (V : Work) → suc (need meet V) ≤ N → N ≤ 0 → A
    never V a b = ⊥-elim (≤-trans (suc (need meet V)) N 0 a b)
    less : (V : Work) (c : Nat) → suc (need meet V) ≤ N → N ≤ suc c → need meet V ≤ c
    less V c a b = ≤-trans (suc (need meet V)) N (suc c) a b
    weaker : (V : Work) (c : Nat) → suc (need meet V) ≤ N → N ≤ c → need meet V ≤ c
    weaker V c a b = ≤-trans k (suc k) c (subst (k ≤_) (+-comm k 1) (≤-more k 1)) (≤-trans (suc k) N c a b)
      where k = need meet V
    one-step : (W : Open) → suc (need meet (after-step W)) ≤ need-open meet W
    one-step W = subst (λ V → suc (need meet V) ≤ need-open meet W) (same (step W)) (step-need meet W)
      where
      same : (r : Solved-one) → left-before meet r ≡ left r
      same (solved-one _ V) = refl
    by : (g q : Nat) → need-open meet W ≤ g → need-open meet W ≤ q → (b : Bool) → Finished meet (left-work (asked b g q W p e z))
    by g       zero    a b true  = never (drop W) (drop-need W) b
    by g       (suc q) a b true  = enough-of-both g q (drop W) p e (suc z) (weaker (drop W) g (drop-need W) a) (less (drop W) q (drop-need W) b)
    by zero    q       a b false = never (after-step W) (one-step W) a
    by (suc g) q       a b false = after-it q g (step W) (one-step W) a b
      where
      after-it : (q g : Nat) (r : Solved-one) → suc (need meet (left r)) ≤ need-open meet W → need-open meet W ≤ suc g → need-open meet W ≤ q → Finished meet (left-work (solved g q r p e z))
      after-it q g (solved-one x V) s a b = enough-of-both g q V (suc p) (x + e) z (less V g s a) (weaker V q s b)

  ------------------------------------------------------------------------
  -- 2. Why it stops

  data Stopped (g q p z : Nat) (R : Ran) : Set where
    is-done    : Finished meet (left-work R) → Stopped g q p z R
    all-solves : solves R ≡ g + p → Stopped g q p z R
    all-skips  : skips R ≡ q + z → Stopped g q p z R

  why-stopped : (g q : Nat) (W : Work) (p e z : Nat) → Stopped g q p z (walk g q W p e z)
  why-stopped g q (done s)  p e z = is-done tt
  why-stopped g q (still W) p e z = by g q (known-next W)
    where
    later : {g q p z p′ z′ g′ q′ : Nat} {R : Ran} → g′ + p′ ≡ g + p → q′ + z′ ≡ q + z → Stopped g′ q′ p′ z′ R → Stopped g q p z R
    later a b (is-done f)    = is-done f
    later a b (all-solves s) = all-solves (trans s a)
    later a b (all-skips s)  = all-skips (trans s b)
    after : (g q : Nat) (r : Solved-one) → Stopped (suc g) q p z (solved g q r p e z)
    after g q (solved-one x V) = later (+-suc g p) refl (why-stopped g q V (suc p) (x + e) z)
    by : (g q : Nat) (b : Bool) → Stopped g q p z (asked b g q W p e z)
    by g       zero    true  = all-skips refl
    by g       (suc q) true  = later refl (+-suc q z) (why-stopped g q (drop W) p e (suc z))
    by zero    q       false = all-solves refl
    by (suc g) q       false = after g q (step W)

  -- It never pays more than its credit.
  within-credit : (g q : Nat) (W : Work) (p e z : Nat) → (solves (walk g q W p e z) ≤ g + p) × (skips (walk g q W p e z) ≤ q + z)
  within-credit g q (done s)  p e z = more g p , more q z
    where
    more : (a b : Nat) → b ≤ a + b
    more a b = subst (b ≤_) (+-comm b a) (≤-more b a)
  within-credit g q (still W) p e z = by g q (known-next W)
    where
    more : (a b : Nat) → b ≤ a + b
    more a b = subst (b ≤_) (+-comm b a) (≤-more b a)
    after : (g q : Nat) (r : Solved-one) → (solves (solved g q r p e z) ≤ suc g + p) × (skips (solved g q r p e z) ≤ q + z)
    after g q (solved-one x V) = subst (solves (walk g q V (suc p) (x + e) z) ≤_) (+-suc g p) (fst S) , snd S
      where S = within-credit g q V (suc p) (x + e) z
    by : (g q : Nat) (b : Bool) → (solves (asked b g q W p e z) ≤ g + p) × (skips (asked b g q W p e z) ≤ q + z)
    by g       zero    true  = more g p , ≤-refl z
    by g       (suc q) true  = fst S , subst (skips (walk g q (drop W) p e (suc z)) ≤_) (+-suc q z) (snd S)
      where S = within-credit g q (drop W) p e (suc z)
    by zero    q       false = ≤-refl p , more q z
    by (suc g) q       false = after g q (step W)

  ------------------------------------------------------------------------
  -- 3. Beside CA37G's walk

  module Sure (Fine : Work → Set) (fine-on : (W : Open) → Fine (still W) → Fine (after-step W))
              (sure : (W : Open) → Fine (still W) → known-next W ≡ true → step W ≡ solved-one 1 (drop W)) where

    -- CA37G's walk with some credit ends with this work, and pays for the solves and the known answers, which are empty solves there.
    record Like-landed (W : Work) (p e z : Nat) (R : Ran) : Set where
      field
        credit  : Nat
        pays    : solves R + skips R ≡ credit + (p + z)
        same-as : (l h : Nat) → go credit W l h (p + z) (e + z) ≡ look (left-work R) l h (solves R + skips R) (empties R + skips R)
        fine    : Fine (left-work R)
    open Like-landed public

    private
      here : (W : Work) (p e z : Nat) → Fine W → Like-landed W p e z (ran W p e z)
      here W p e z f = record { credit = 0 ; pays = refl ; same-as = λ l h → refl ; fine = f }

    as-landed : (g q : Nat) (W : Work) (p e z : Nat) → Fine W → Like-landed W p e z (walk g q W p e z)
    as-landed g q (done s)  p e z f = here (done s) p e z f
    as-landed g q (still W) p e z f = by g q (known-next W) refl
      where
      after : (g q : Nat) (r : Solved-one) → step W ≡ r → Like-landed (still W) p e z (solved g q r p e z)
      after g q (solved-one x V) s = record
        { credit  = suc (credit L)
        ; pays    = trans (pays L) (+-suc (credit L) (p + z))
        ; same-as = λ l h → trans (go-still (credit L) W l h (p + z) (e + z)) (trans (cong (λ r → go-on (credit L) r l h (p + z) (e + z)) s)
            (trans (cong (λ k → go (credit L) V l h (suc (p + z)) k) (sym (+-assoc x e z))) (same-as L l h)))
        ; fine    = fine L }
        where L = as-landed g q V (suc p) (x + e) z (subst (λ r → Fine (left r)) s (fine-on W f))
      by : (g q : Nat) (b : Bool) → known-next W ≡ b → Like-landed (still W) p e z (asked b g q W p e z)
      by g       zero    true  k = here (still W) p e z f
      by zero    q       false k = here (still W) p e z f
      by (suc g) q       false k = after g q (step W) refl
      by g       (suc q) true  k = record
        { credit  = suc (credit L)
        ; pays    = trans (pays L) (trans (cong (credit L +_) (+-suc p z)) (+-suc (credit L) (p + z)))
        ; same-as = λ l h → trans (go-still (credit L) W l h (p + z) (e + z)) (trans (cong (λ r → go-on (credit L) r l h (p + z) (e + z)) (sure W f k))
            (trans (cong₂ (λ a b → go (credit L) (drop W) l h a b) (sym (+-suc p z)) (sym (+-suc e z))) (same-as L l h)))
        ; fine    = fine L }
        where
        cong₂ : {A B C : Set} (f : A → B → C) {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
        cong₂ f refl refl = refl
        L = as-landed g q (drop W) p e (suc z) (subst (λ r → Fine (left r)) (sure W f k) (fine-on W f))
