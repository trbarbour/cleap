{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38C: two lists of answers with the same rows leave the same draws in every branch that is left. So a search has the same outcome with either,
-- at every supply and every fuel, also where it's cut.
module CA38C.Fuel where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (Outcome; search; Supply; _≤_)
open import CA33B.Draws using (Draw; fixed; ask; walk-rest)
open import CA35B.Rows using (nums)
open import CA35C.Asked
open import CA35C.Chain using (tree-at; loops)
open import CA37C.OneDraw using (left-is)
open import CA37C.Rows
open import CA38C.Needed
open import CA38C.OneDraw using (untouched)
open import CA38C.Shapes
open import CA38C.Stage

private
  offers : {P : Nat → Set} (d : Draw) → Every P (nums d) → Offers P d
  offers (fixed u) (h , _) = h
  offers (ask u d) (h , r) = h , offers d r

  nothing-goes : (l : Answers) (b : Nat) → Cut l b yes-to-all
  nothing-goes l b = cut (under 0) (under 0) (under 0)
    (λ x _ → some-same true (after l second x) _ (all (after l second x) λ y → some-same true (after l third y) _ (all (after l third y) λ z → refl)))
    (λ x y _ _ → some-same true (after l third y) _ (all (after l third y) λ z → refl))
    (λ x y z _ _ → refl)
    where
    all : {P : Nat → Set} (d : Draw) → ((u : Nat) → P u) → Every P (nums d)
    all d h = offered-all d (always h d)

module _ (l l′ : Answers) (b : Nat) (same : rows l b ≡ rows l′ b) where

  private
    open Compared l l′ b yes-to-all (nothing-goes l b) (trans (sym (rows-are l′ b)) (trans (sym same) (rows-are l b)))

    draw : (w : Which) (m : Nat) → after l w m ≡ after l′ w m → left-by l w m ≡ left-by l′ w m
    draw w m e = trans (left-is l w m) (trans e (sym (left-is l′ w m)))

    first-same : left-by l first b ≡ left-by l′ first b
    first-same = draw first b (untouched _ _ (fst good-x))

  same-expected : (t fuel : Nat) → expected l b t fuel ≡ expected l′ b t fuel
  same-expected t fuel = trans (cong (λ d → loops t d (left-by l second) (left-by l third) fuel) first-same)
    (walk-offered _ fuel (left-by l′ first b) _ _ (offers-x (offers (after l′ first b) (snd good-x))) λ x f → λ { (ey , ez) →
      trans (cong (λ d → walk-rest f d _) (draw second x (untouched _ _ ey)))
        (walk-offered _ f (left-by l′ second x) _ _ (offers-y x (offers (after l′ second x) ez)) λ y g e → cong (λ d → walk-rest g d _) (draw third y (untouched _ _ e))) })
    where
    offers-x : Offers Good-y (after l′ first b) → Offers Good-y (left-by l′ first b)
    offers-x h = subst (Offers Good-y) (sym (left-is l′ first b)) h
    offers-y : (x : Nat) → Offers Good-z (after l′ second x) → Offers Good-z (left-by l′ second x)
    offers-y x h = subst (Offers Good-z) (sym (left-is l′ second x)) h

  same-outcome : (s : Supply) (t fuel : Nat) → search fuel (names s b t l) (tree-at s b t) ≡ search fuel (names s b t l′) (tree-at s b t)
  same-outcome s t fuel = trans (derived l b t fuel s) (trans (same-expected t fuel) (sym (derived l′ b t fuel s)))

-- All lists that say a request give one outcome.
one-outcome : (l : Answers) (b : Nat) (w : Which) (v : Nat) (q q′ : Answers) → Does l b w v q → Does l b w v q′ → (s : Supply) (t fuel : Nat)
            → search fuel (names s b t (q ++ l)) (tree-at s b t) ≡ search fuel (names s b t (q′ ++ l)) (tree-at s b t)
one-outcome l b w v q q′ h h′ = same-outcome (q ++ l) (q′ ++ l) b (trans h (sym h′))
