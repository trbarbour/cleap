{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35F, the theorems for four blocks. Whichever triple is used, the answer is that of CA33E's way with a fresh join of all four
-- (`reusing-right`), and it is the number of the union (`union-right`). The question for all four is needed in the same cases.
module CA35F.Union where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (Discrete ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; Means ; tested)
open import CA13H.Language using (Val ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA12D.Numbers using (+-zero ; +-suc)
open import CA28P.Lists using (Listing)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA30R.Ledger using (Limits ; lowest ; highest)
open import CA31E.Resume using (meets)
open import CA32P.Four using () renaming (module General to Numbers)
open import CA33E.Interval
open import CA33E.Right using (module Interval)
open import CA35F.Fourth
open import CA35F.Right
open import CA35F.Solved

private variable
  j : Nat

private
  both-ways : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
  both-ways zero    zero    _ _ = refl
  both-ways zero    (suc b) _ ()
  both-ways (suc a) zero    () _
  both-ways (suc a) (suc b) p q = cong suc (both-ways a b p q)

  ≤-trans : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
  ≤-trans zero    b       c       _ _ = tt
  ≤-trans (suc a) zero    c       () _
  ≤-trans (suc a) (suc b) zero    _ ()
  ≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q

  if-meets : (k : Limits) → meets k ≡ true → highest k ≤ lowest k
  if-meets k e = subst (Means (highest k) (lowest k)) e (tested (highest k) (lowest k))

------------------------------------------------------------------------
-- 1. For any members and numbers

private
  less-self : (m : Nat) → (m - m) ≡ 0
  less-self zero    = refl
  less-self (suc m) = less-self m

  taken-back : (u m k : Nat) → u + m ≡ k → (k - m) ≡ u
  taken-back u m k e = subst (λ v → (v - m) ≡ u) e (back u m)
    where
    back : (u m : Nat) → ((u + m) - m) ≡ u
    back u zero    = +-zero u
    back u (suc m) = trans (cong (_- suc m) (+-suc u m)) (back u m)

module General {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
               (meet : X → X → X) (meet-exact : (x y : X) (v : A) → Shows (meet x y) v ⇔ (Shows x v × Shows y v))
               (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where
  open Numbers d Shows listed meet meet-exact number number-right public using (same-number ; four ; Any-of-four)
  open Interval d Shows listed meet meet-exact number number-right using (numbers ; four-between)

  module _ (a b c e : X) where
    private
      Q = meet (meet (meet a b) c) e
      C = numbers a b c e

      All : A → Set
      All v = (Shows a v × Shows b v) × (Shows c v × Shows e v)

      split : (x y z w : X) (v : A) → Shows (meet (meet (meet x y) z) w) v ⇔ ((Shows x v × Shows y v) × (Shows z v × Shows w v))
      split x y z w v = (λ s → let xyz , sw = fst (meet-exact _ w v) s ; xy , sz = fst (meet-exact (meet x y) z v) xyz in fst (meet-exact x y v) xy , (sz , sw))
                      , λ { (xy , (sz , sw)) → snd (meet-exact _ w v) (snd (meet-exact (meet x y) z v) (snd (meet-exact x y v) xy , sz) , sw) }

      same : (x : X) → ((v : A) → Shows x v ⇔ All v) → number x ≡ number Q
      same x h = same-number x Q λ v → (λ s → snd (split a b c e v) (fst (h v) s)) , λ s → snd (h v) (fst (split a b c e v) s)

    abe-c : number (meet (meet (meet a b) e) c) ≡ number Q
    abe-c = same _ λ v → (λ s → let ab , (se , sc) = fst (split a b e c v) s in ab , (sc , se)) , λ { (ab , (sc , se)) → snd (split a b e c v) (ab , (se , sc)) }

    ace-b : number (meet (meet (meet a c) e) b) ≡ number Q
    ace-b = same _ λ v → (λ s → let (sa , sc) , (se , sb) = fst (split a c e b v) s in (sa , sb) , (sc , se)) , λ { ((sa , sb) , (sc , se)) → snd (split a c e b v) ((sa , sc) , (se , sb)) }

    bce-a : number (meet (meet (meet b c) e) a) ≡ number Q
    bce-a = same _ λ v → (λ s → let (sb , sc) , (se , sa) = fst (split b c e a v) s in (sa , sb) , (sc , se)) , λ { ((sa , sb) , (sc , se)) → snd (split b c e a v) ((sb , sc) , (se , sa)) }

    -- One number in the interval is the right one, and else the answer to the question is.
    settled-right : (us : List A) → Listing d (Any-of-four a b c e) us → union (settled C (number Q)) ≡ size us
    settled-right us U = by (meets (four-limits C)) refl
      where
      around : (q : Nat) → q ≡ number Q → union-with C q ≡ size us
      around q s = trans (cong (union-with C) s) (taken-back (size us) (all-pairs C + number Q) (without-four C) (four a b c e us U))
      by : (m : Bool) → meets (four-limits C) ≡ m → union (settled-if C (number Q) m) ≡ size us
      by false _ = around (number Q) refl
      by true  m = around (highest (four-limits C)) (both-ways _ _ (≤-trans (highest (four-limits C)) (lowest (four-limits C)) (number Q) (if-meets (four-limits C) m) (fst inside)) (snd inside))
        where
        inside = four-between a b c e

------------------------------------------------------------------------
-- 2. For blocks, with any of the four triples

module Of-blocks {j : Nat} = General (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right

-- The answers for q shared by all four
module _ (q : Nat) where
  Finds : Part j → Set
  Finds p = shared-by-four p ≡ q

  private
    chosen : (d : Bool) (p r : Part j) → Finds p → Finds r → Finds (choose d p r)
    chosen true  p r hp hr = hp
    chosen false p r hp hr = hr

    lighter-finds : (m : Part j → Nat) (p r : Part j) → Finds p → Finds r → Finds (lighter m p r)
    heavier-finds : (m : Part j → Nat) (p r : Part j) → Finds p → Finds r → Finds (heavier m p r)
    lighter-finds m p r hp hr = chosen (m p ≤ᵇ m r) p r hp hr
    heavier-finds m p r hp hr = chosen (m p ≤ᵇ m r) r p hr hp

  among-finds : (use : Use) (p r s t : Part j) → Finds p → Finds r → Finds s → Finds t → Finds (among use p r s t)
  among-finds first-three p r s t hp hr hs ht = hp
  among-finds fewest      p r s t hp hr hs ht = lighter-finds bits p _ hp (lighter-finds bits r _ hr (lighter-finds bits s t hs ht))
  among-finds most        p r s t hp hr hs ht = heavier-finds bits p _ hp (heavier-finds bits r _ hr (heavier-finds bits s t hs ht))
  among-finds least-work  p r s t hp hr hs ht = lighter-finds work p _ hp (lighter-finds work r _ hr (lighter-finds work s t hs ht))

private
  same-answer : (P : (k l m o : Nat) → Proper) {k k′ l l′ m m′ o o′ q q′ : Nat} → k ≡ k′ → l ≡ l′ → m ≡ m′ → o ≡ o′ → q ≡ q′ → settled (P k l m o) q ≡ settled (P k′ l′ m′ o′) q′
  same-answer P refl refl refl refl refl = refl

module _ (a b c e : Block j) where

  -- The number, and whether the last question was needed
  reusing-right : (use : Use) → reusing a b c e use ≡ afresh a b c e
  reusing-right use = same-answer (numbers-with a b c e)
    (number-right (joint (joint a b) c)) (number-right (joint (joint a b) e)) (number-right (joint (joint a c) e)) (number-right (joint (joint b c) e))
    (among-finds (tuples (joint (joint (joint a b) c) e)) use _ _ _ _
      (fourth-right (joint (joint a b) c) e)
      (trans (fourth-right (joint (joint a b) e) c) (Of-blocks.abe-c a b c e))
      (trans (fourth-right (joint (joint a c) e) b) (Of-blocks.ace-b a b c e))
      (trans (fourth-right (joint (joint b c) e) a) (Of-blocks.bce-a a b c e)))

  -- Each list that has the tuples of the four blocks once has this many.
  union-right : (use : Use) (us : List (Val j)) → Lists (Of-blocks.Any-of-four a b c e) us → union (reusing a b c e use) ≡ size us
  union-right use us U = trans (cong union (reusing-right use)) (Of-blocks.settled-right a b c e us U)


