{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38B: two guards from CA37A's table. A first pair marks one place, and each later pair one more. The result is that of CA38B.Choose, without the proofs.
module CA38B.Fast where

open import Agda.Builtin.Nat using (_==_)
open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime using (_≤_)
open import CA34A.Asked using () renaming (Said to Answers)
open import CA35B.Language
open import CA36A.Wider using (or-pair; pair-at)
open import CA37A.Select using (mark; marked)
open import CA37A.Table
open import CA37B.Rows using (sound-at)
open import CA37Q.Wide using (first-up; or-later)
open import CA38B.Choose

------------------------------------------------------------------------
-- 1. What runs

record Two : Set where
  constructor two
  field
    fst-u fst-v snd-u snd-v : Nat
    said                    : Answers

with-two : (u v u′ v′ : Nat) → Maybe Answers → Maybe Two
with-two u v u′ v′ (just l) = just (two u v u′ v′ l)
with-two u v u′ v′ nothing  = nothing

-- `T` has the first pair marked. `l`: does the second one come later? `w`: is it wanted?
second-at : Nat → Table → (u v u′ v′ : Nat) (l w : Bool) → Maybe Two
second-at b T u v u′ v′ false w     = nothing
second-at b T u v u′ v′ true  true  = nothing
second-at b T u v u′ v′ true  false = with-two u v u′ v′ (decide b (mark u′ v′ T))

module _ (H : Condition) (b : Nat) where

  seconds : Table → (u v : Nat) → Maybe Two
  seconds T u v = first-up b λ u′ → first-up u′ λ v′ → second-at b T u v u′ v′ (later u v u′ v′) (H u′ v′)

  first-at : Table → (u v : Nat) (w : Bool) → Maybe Two
  first-at T u v true  = nothing
  first-at T u v false = seconds (mark u v T) u v

  both-at : Table → Maybe Two
  both-at T = first-up b λ u → first-up u λ v → first-at T u v (H u v)

  quick-two : Maybe Two
  quick-two = both-at (table H b)

------------------------------------------------------------------------
-- 2. It is what the specification finds.

as-two : {H : Condition} {b : Nat} → Double H b → Two
as-two g = two (u g) (v g) (u′ g) (v′ g) (list (others g))

found-two : {H : Condition} {b : Nat} {P : Set} → Double H b ⊎ P → Maybe Two
found-two (inl g) = just (as-two g)
found-two (inr _) = nothing

private
  module _ {H : Condition} {b : Nat} where

    first-is : {P : Nat → Set} (m : Nat) (h : (i : Nat) → i ≤ m → Double H b ⊎ P i) (k : Nat → Maybe Two)
             → ((i : Nat) (i≤ : i ≤ m) → found-two (h i i≤) ≡ k i) → found-two (up-to m h) ≡ first-up m k
    first-is zero h k e with h 0 tt | e 0 tt
    ... | inl _ | d = d
    ... | inr _ | d = d
    first-is (suc m) h k e with h 0 tt | e 0 tt | up-to m (λ i i≤ → h (suc i) i≤) | first-is m (λ i i≤ → h (suc i) i≤) (λ i → k (suc i)) (λ i i≤ → e (suc i) i≤)
    ... | inl _ | d | _     | _ = cong (or-later m (λ i → k (suc i))) d
    ... | inr _ | d | inl _ | l = trans l (cong (or-later m (λ i → k (suc i))) d)
    ... | inr _ | d | inr _ | l = trans l (cong (or-later m (λ i → k (suc i))) d)

  none-there : (m : Nat) (k : Nat → Maybe Two) → ((i : Nat) → k i ≡ nothing) → first-up m k ≡ nothing
  none-there zero    k h = h 0
  none-there (suc m) k h = trans (cong (or-later m (λ i → k (suc i))) (h 0)) (none-there m (λ i → k (suc i)) λ i → h (suc i))

  here : (u v : Nat) → pair-at u v u v ≡ true
  here u v = trans (cong (_&& (v == v)) (sure u)) (sure v)
    where
    sure : (n : Nat) → (n == n) ≡ true
    sure zero    = refl
    sure (suc n) = sure n

  -- The table of H with one more pair
  one-marked : (H : Condition) (b u v : Nat) → H u v ≡ false → mark u v (table H b) ≡ table (or-pair u v H) b
  one-marked H b u v e = marked H (or-pair u v H) u v (sound-at H u v e) (trans (cong (_|| pair-at u v u v) e) (here u v)) b

module _ (H : Condition) (b : Nat) where

  private
    T = table H b

    -- What two pairs give, by whether the first one is wanted, and as in `second-at`
    value : (u v u′ v′ : Nat) (h l h′ : Bool) → Maybe Two
    value u v u′ v′ true  l h′ = nothing
    value u v u′ v′ false l h′ = second-at b (mark u v T) u v u′ v′ l h′

    with-names : (u v u′ v′ : Nat) (e : H u v ≡ false) (l : later u v u′ v′ ≡ true) (e′ : H u′ v′ ≡ false) (n : Named (or-both u v u′ v′ H) b ⊎ No-names (or-both u v u′ v′ H) b)
               → found-two (of-names H b u v u′ v′ e l e′ n) ≡ with-two u v u′ v′ (view (or-both u v u′ v′ H) b n)
    with-names u v u′ v′ e l e′ (inl n) = refl
    with-names u v u′ v′ e l e′ (inr k) = refl

    both-marked : (u v u′ v′ : Nat) → H u v ≡ false → later u v u′ v′ ≡ true → H u′ v′ ≡ false → mark u′ v′ (mark u v T) ≡ table (or-both u v u′ v′ H) b
    both-marked u v u′ v′ e l e′ = trans (cong (mark u′ v′) (one-marked H b u v e))
      (one-marked (or-pair u v H) b u′ v′ (trans (cong (_|| pair-at u v u′ v′) e′) (later-differs u v u′ v′ l)))

    at-two : (u v u′ v′ : Nat) (h : Bool) (e : H u v ≡ h) (l : Bool) (q : later u v u′ v′ ≡ l) (h′ : Bool) (e′ : H u′ v′ ≡ h′)
           → found-two (of-values H b u v u′ v′ h e l q h′ e′) ≡ value u v u′ v′ h l h′
    at-two u v u′ v′ true  e l     q h′    e′ = refl
    at-two u v u′ v′ false e false q h′    e′ = refl
    at-two u v u′ v′ false e true  q true  e′ = refl
    at-two u v u′ v′ false e true  q false e′ = trans (with-names u v u′ v′ e q e′ (names? K b))
      (cong (with-two u v u′ v′) (sym (trans (cong (decide b) (both-marked u v u′ v′ e q e′)) (decide-is K b))))
      where K = or-both u v u′ v′ H

  quick-two-is : quick-two H b ≡ found-two (find-two H b)
  quick-two-is = sym (first-is b _ _ λ u _ → first-is u _ _ λ v _ →
    trans (first-is b _ (λ u′ → first-up u′ λ v′ → value u v u′ v′ (H u v) (later u v u′ v′) (H u′ v′)) λ u′ _ → first-is u′ _ _ λ v′ _ → at-two u v u′ v′ (H u v) refl (later u v u′ v′) refl (H u′ v′) refl)
          (by u v (H u v)))
    where
    by : (u v : Nat) (h : Bool) → first-up b (λ u′ → first-up u′ λ v′ → value u v u′ v′ h (later u v u′ v′) (H u′ v′)) ≡ first-at H b T u v h
    by u v true  = none-there b (λ u′ → first-up u′ λ v′ → nothing) λ u′ → none-there u′ (λ v′ → nothing) λ v′ → refl
    by u v false = refl
