{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23K, the pair of two trees by the way that the bounded test allows. If it finds them
-- apart, CA20L's product goes through the second tree once. After any other finding the pair is
-- searched as always. Both ways are right for all trees and all budgets, without a premise.
module CA23K.Bounded where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime
open import CA13A.Agreement using (encode ; decoded ; walk-decodes)
open import CA13A.Stream using (Stream ; done ; Taken ; take)
import CA13A.Stream as Reading
open import CA13I.Replay using (Trace ; trace ; traced)
open import CA20L.Priced
open import CA20L.Product using (Separate ; pair ; product ; product-right)
open import CA23K.Inspect

private variable
  A B : Set

is-apart : Finding → Bool
is-apart (apart _ _) = true
is-apart _           = false

apart-separate : (b c : Nat) (t : Tree A) (u : Tree B) → is-apart (inspect b c t u) ≡ true → Separate t u
apart-separate b c t u = go (inspect b c t u) refl
  where
  go : (v : Finding) → inspect b c t u ≡ v → is-apart v ≡ true → Separate t u
  go (apart x y)     e _ = fst (apart-means b c t u e)
  go (common _ _ _)  e ()
  go (no-looks _)    e ()
  go (no-compares _) e ()

------------------------------------------------------------------------
-- For CA20L's observers. `n` is the limit of the search, and the budgets are others.

module Run {A B X C : Set} (f : Decisions → B → X) (use : Decisions → A → Nat → X → C) (h : Worker (A × B) C) where

  by-finding : Bool → Nat → Decisions → Tree A → Tree B → Outcome C
  by-finding true  n δ t u = product f use n δ t u
  by-finding false n δ t u = walk h n [] δ (pair t u)

  bounded : (looks compares : Nat) → Nat → Decisions → Tree A → Tree B → Outcome C
  bounded b c n δ t u = by-finding (is-apart (inspect b c t u)) n δ t u

  -- `known` is what a proof has shown already, such as a yes of CA21N's check on the source.
  -- Then neither tree is looked at. Without it the test is made.
  informed : (known : Bool) → (looks compares : Nat) → Nat → Decisions → Tree A → Tree B → Outcome C
  informed true  b c n δ t u = product f use n δ t u
  informed false b c n δ t u = bounded b c n δ t u

  module _ (fits : (m : Nat) (own₁ own₂ : Decisions) (a : A) (b : B) → h m (own₂ ++ own₁) (a , b) ≡ one (use own₁ a m (f own₂ b)))
           (t : Tree A) (u : Tree B) (n : Nat) (δ : Decisions) where

    either-right : (d : Bool) → (d ≡ true → Separate t u) → by-finding d n δ t u ≡ walk h n [] δ (pair t u)
    either-right true  s = product-right f use h fits t u (s refl) n δ
    either-right false s = refl

    bounded-right : (b c : Nat) → bounded b c n δ t u ≡ walk h n [] δ (pair t u)
    bounded-right b c = either-right (is-apart (inspect b c t u)) (apart-separate b c t u)

    informed-right : (known : Bool) → (known ≡ true → Separate t u) → (b c : Nat) → informed known b c n δ t u ≡ walk h n [] δ (pair t u)
    informed-right true  s b c = either-right true s
    informed-right false s b c = bounded-right b c

------------------------------------------------------------------------
-- Pairs, and pairs with their decisions and the fuel they have left

module Pairs {A B : Set} = Run {A} {B} (λ _ b → b) (λ _ a _ b → a , b) values
module Traces {A B : Set} = Run {A} {B} (λ own b → own , b) (λ own₁ a m x → trace (a , snd x) (fst x ++ own₁) m) traces

module _ (t : Tree A) (u : Tree B) (n : Nat) (δ : Decisions) (b c : Nat) where

  bounded-search : Pairs.bounded b c n δ t u ≡ search n δ (pair t u)
  bounded-search = trans (Pairs.bounded-right (λ _ _ _ _ _ → refl) t u n δ b c) (walk-search n [] δ (pair t u))

  bounded-traced : Traces.bounded b c n δ t u ≡ traced n δ (pair t u)
  bounded-traced = trans (Traces.bounded-right (λ _ _ _ _ _ → refl) t u n δ b c) (walk-traced n δ (pair t u))

  informed-search : (known : Bool) → (known ≡ true → Separate t u) → Pairs.informed known b c n δ t u ≡ search n δ (pair t u)
  informed-search known s = trans (Pairs.informed-right (λ _ _ _ _ _ → refl) t u n δ known s b c) (walk-search n [] δ (pair t u))

  informed-traced : (known : Bool) → (known ≡ true → Separate t u) → Traces.informed known b c n δ t u ≡ traced n δ (pair t u)
  informed-traced known s = trans (Traces.informed-right (λ _ _ _ _ _ → refl) t u n δ known s b c) (walk-traced n δ (pair t u))

------------------------------------------------------------------------
-- A client that wants at most `k` pairs. The search is then CA13A's stream, which goes no
-- further than it is asked to. The product isn't lazy, and an "apart" says that both trees are
-- no larger than the looks.

streamed : Nat → Decisions → Tree A → Stream A
streamed n δ t = Reading.walk n δ t exhausted done

as-stream : Outcome A → Stream A
as-stream o = encode (answers o) (status o)

streamed-same : (n : Nat) (δ : Decisions) (t : Tree A) → streamed n δ t ≡ as-stream (search n δ t)
streamed-same n δ t = trans (sym (decoded (streamed n δ t))) (cong as-stream (walk-decodes n δ t))

first-pairs : (k b c n : Nat) → Decisions → Tree A → Tree B → Taken (A × B)
first-pairs k b c n δ t u = by (is-apart (inspect b c t u))
  module First-pairs where
  by : Bool → Taken _
  by true  = take k (as-stream (product (λ _ b → b) (λ _ a _ b → a , b) n δ t u))
  by false = take k (streamed n δ (pair t u))

first-right : (k b c n : Nat) (δ : Decisions) (t : Tree A) (u : Tree B) → first-pairs k b c n δ t u ≡ take k (as-stream (search n δ (pair t u)))
first-right k b c n δ t u = go (is-apart (inspect b c t u)) (apart-separate b c t u)
  where
  go : (d : Bool) → (d ≡ true → Separate t u) → First-pairs.by k b c n δ t u d ≡ take k (as-stream (search n δ (pair t u)))
  go true  s = cong (λ o → take k (as-stream o)) (trans (Pairs.either-right (λ _ _ _ _ _ → refl) t u n δ true s) (walk-search n [] δ (pair t u)))
  go false s = cong (take k) (streamed-same n δ (pair t u))
