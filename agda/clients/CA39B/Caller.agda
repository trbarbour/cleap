{-# OPTIONS --safe --cubical-compatible #-}

module CA39B.Caller where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime using (Supply)
open import CA15E.Assignments using (Assignment)
open import CA35B.Language using (Condition; Request; meant)
open import CA35Q.Caller using (Reply)
open import CA37A.Select using (Route; names; guard; no-route)
open import CA37Q.Caller using (Strategy)
open import CA37Q.Wide using (wide)
open import CA38B.Choose using (Double; None; find-two)
open import CA38B.Fast using (Two; found-two; quick-two; quick-two-is)
import CA38B.Caller as Old
open import CA39B.Stops using (early; impossible)

select : Condition → Nat → Maybe Two
select H b with early H b
... | true = nothing
... | false = quick-two H b

same : (H : Condition) (b : Nat) → select H b ≡ quick-two H b
same H b with early H b in e
... | false = refl
... | true = trans (none (find-two H b)) (sym (quick-two-is H b))
  where
  none : (r : Double H b ⊎ None H b) → nothing ≡ found-two r
  none (inl g) = ⊥-elim (impossible H b e g)
  none (inr _) = refl

module _ (k : Nat) (p : Assignment) (s : Supply) (σ : Strategy) where

  carry : Route → Request → (b t c fuel : Nat) → Reply
  carry no-route r b = Old.with-two-guards k p s σ (select (meant r) b) b
  carry (names l) r b = Old.carry k p s σ (names l) r b
  carry (guard u v l) r b = Old.carry k p s σ (guard u v l) r b

  ask : Request → (b t c fuel : Nat) → Reply
  ask r b = carry (wide r b) r b

  unchanged : (r : Request) (b t c fuel : Nat) → ask r b t c fuel ≡ Old.ask-by k p s σ r b t c fuel
  unchanged r b t c fuel = go (wide r b)
    where
    go : (q : Route) → carry q r b t c fuel ≡ Old.carry k p s σ q r b t c fuel
    go no-route = cong (λ a → Old.with-two-guards k p s σ a b t c fuel) (same (meant r) b)
    go (names _) = refl
    go (guard _ _ _) = refl
