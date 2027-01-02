{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38B: CA36B's solver for the target alone, with any pair behind the test, and then with two guards. The guards are left to the decisions.
module CA38B.Solver where

open import Kics.Base
open import Kics.Bag using (sym; trans)
open import Kics.Runtime hiding (run)
open import Kics.Types using (Pairᴸ)
open import CA15E.Prune using (Hinted; erase; opens; at-most)
open import CA18B.Hints using (size; key; hinted; items)
open import CA18B.Justified using (erased)
open import CA19F.Program using (Point)
open import CA20F.Support using (support)
open import CA27B.Right using (guard-at)
open import CA35A.Settling using (the-test)
open import CA36B.Walk
open import CA38B.Two

module _ (s : Supply) (b t c : Nat) (P : Pairᴸ) where

  the-point : Point
  the-point = record (the-test s b t c) { after = P }

  with-hints : (ks : List ID) → Hinted (size ks) (Nat × Nat)
  with-hints = hinted (Point.sum the-point) t (Point.numbers the-point) P

  hints-gone : (ks : List ID) → erase (with-hints ks) ≡ guard-at t the-point
  hints-gone = erased (Point.sum the-point) (Point.supply the-point) t (Point.numbers the-point) P

  private
    -- Only application in a proof. The compiled program makes the argument once (CA20H).
    once : {A B : Set} → (A → B) → A → B
    once f x = f x

  -- `k` is the solver's budget and `m` the fuel.
  module _ (k m : Nat) (δ : Decisions) where

    made-with : (ks : List ID) → Made (size ks) (Nat × Nat)
    made-with ks = Search.start-from (size ks) (key ks) k false (λ _ → false) m δ (with-hints ks)

    solver-made : Made (size (support the-point)) (Nat × Nat)
    solver-made = made-with (support the-point)

    private
      settled-on : List ID → Outcome (Nat × Nat)
      settled-on ks = finished (at-most (opens (size ks) (key ks) δ) m) ks (made-with ks)

    ask-solver : Outcome (Nat × Nat)
    ask-solver = once settled-on (support the-point)

-- Agda compares the places. It's the generated tree.
same-tree : (s : Supply) (b t c u v u′ v′ : Nat) → guard-at t (the-point s b t c (behind-both s b c u v u′ v′)) ≡ two-at s b t c u v u′ v′
same-tree s b t c u v u′ v′ = refl

ask-two : (k m : Nat) (s : Supply) (b t c u v u′ v′ : Nat) (δ : Decisions) → Outcome (Nat × Nat)
ask-two k m s b t c u v u′ v′ = ask-solver s b t c (behind-both s b c u v u′ v′) k m
