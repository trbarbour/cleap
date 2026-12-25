{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13D, the connection: the generated `change` of CA11H, searched with any fuel, returns
-- the interval for a coin worth 2. Only this module and the controls mention a generated program.
module CA13D.Tied where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (sound)
open import CA10F.Closed using (walk; single)
open import CA10J.Searches using (Store; Join; searchBy)
open import CA11H.Workload using (tied; tree; result)
open import CA11H.Closed using (expected; closed; only-if)
open import CA11H.Engines using (closed-by)
open import CA13D.Arithmetic using (_≤ᵇ_; tested; Means; twice; test-true)
open import CA13D.Draws
open import CA13D.Threshold
open import CA13D.General

private
  same-draw : {A : Set} (f m : Nat) (K L : Nat → Nat → Outcome A) → ((x g : Nat) → K x g ≡ L x g) → walk f m K ≡ draw f m L
  same-draw f       zero    K L h = h zero f
  same-draw zero    (suc m) K L h = refl
  same-draw (suc f) (suc m) K L h = trans (cong (λ o → join o (walk f m K)) (h (suc m) f)) (cong (join (L (suc m) f)) (same-draw f m K L h))

  same-test : {A : Set} (t k : Nat) (a : A) → only-if t k (single a) ≡ matching t k a
  same-test zero    zero    a = refl
  same-test zero    (suc k) a = refl
  same-test (suc t) zero    a = refl
  same-test (suc t) (suc k) a = same-test t k a

  same-request : (t b c fuel : Nat) → expected tied t b c fuel ≡ request 1 t b c fuel
  same-request t b c fuel = same-draw fuel b _ _ λ x f → same-draw f c _ _ λ y _ →
    trans (same-test t (x + (y + y)) (x , y)) (cong (λ n → matching t (x + n) (x , y)) (sym (twice y)))

-- The whole outcome of the search: the answers in their order, and the status by its own rule.
change-interval : (t b c fuel : Nat) → result tied t b c fuel ≡ answer 0 t b c fuel
change-interval t b c fuel = trans (closed tied t b c fuel) (trans (same-request t b c fuel) (general 0 t b c fuel))

-- The same for each of the four searches that CA10J compiles.
every-search : (s : Store) (j : Join) (t b c fuel : Nat) → searchBy s j fuel (tree tied t b c) ≡ answer 0 t b c fuel
every-search s j t b c fuel = trans (closed-by s j tied t b c fuel) (trans (same-request t b c fuel) (general 0 t b c fuel))

-- The number of answers is the count of the span, before a cut and after one.
change-count : (t b c fuel : Nat) → size (answers (result tied t b c fuel)) ≡ count (affordable 0 t b c fuel)
change-count t b c fuel = trans (cong (λ o → size (answers o)) (change-interval t b c fuel)) (counted 1 t (affordable 0 t b c fuel))

-- The rule for the status, which doesn't mention the span.
change-ends : (t b c fuel : Nat) → status (result tied t b c fuel) ≡ ended ((b + c) ≤ᵇ fuel)
change-ends t b c fuel = cong status (change-interval t b c fuel)

ends-to : (t b c fuel : Nat) → Exhausted (status (result tied t b c fuel)) → b + c ≤ fuel
ends-to t b c fuel e = by ((b + c) ≤ᵇ fuel) (tested (b + c) fuel) (subst Exhausted (change-ends t b c fuel) e)
  where
  by : (d : Bool) → Means (b + c) fuel d → Exhausted (ended d) → b + c ≤ fuel
  by true  p _ = p
  by false p ()

ends-from : (t b c fuel : Nat) → b + c ≤ fuel → Exhausted (status (result tied t b c fuel))
ends-from t b c fuel p = subst Exhausted (sym (trans (change-ends t b c fuel) (cong ended (test-true (b + c) fuel p)))) tt
