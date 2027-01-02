{-# OPTIONS --safe --cubical-compatible #-}

module CA39Q.Caller where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime using (_≤_; Supply)
open import CA15E.Assignments using (Assignment)
open import CA35B.Language using (Condition; Request; meant)
open import CA35Q.Caller using (Reply)
open import CA37A.Select using (Route; names; guard; no-route)
open import CA37Q.Wide using (wide)
open import CA38B.Choose using (Double; None; find-two; u; v; u′; v′)
open import CA38B.Rows using (both-guard)
open import CA38B.Fast using (Two; found-two; quick-two; quick-two-is)
import CA38B.Caller as Old
import CA38Q.Picked as Q
open import CA39A.Count using (Guards; len)
open import CA39A.Minimum using (minimum; guards)
open import CA39A.Two using (necessary)
open import CA39B.Stops using (early)
import CA39B.Caller as B
open import CA39C.Order using (first; routes; first-route)

-- Demand no more than the first three deletions, never their coordinates.
too-many : Guards → Bool
too-many (_ ∷ _ ∷ _ ∷ _) = true
too-many _ = false

short : (gs : Guards) → len gs ≤ 2 → too-many gs ≡ false
short [] l = refl
short (_ ∷ []) l = refl
short (_ ∷ _ ∷ []) l = refl
short (_ ∷ _ ∷ _ ∷ _) ()

module _ (H : Condition) (b : Nat) where
  over = too-many (guards (minimum H b))

  fits : Double H b → over ≡ false
  fits g = short (guards (minimum H b))
    (necessary H b (u g , v g , u′ g , v′ g , both-guard H b g))

  counted : Maybe Two
  counted with over
  ... | true = nothing
  ... | false = quick-two H b

  same-counted : counted ≡ quick-two H b
  same-counted with over in e
  ... | false = refl
  ... | true = trans (none (find-two H b)) (sym (quick-two-is H b))
    where
    absurd : true ≡ false → ⊥
    absurd ()
    none : (p : Double H b ⊎ None H b) → nothing ≡ found-two p
    none (inl g) = ⊥-elim (absurd (trans (sym e) (fits g)))
    none (inr _) = refl

  select : Maybe Two
  select with early H b
  ... | true = nothing
  ... | false = counted

  same : select ≡ quick-two H b
  same = trans as-B (B.same H b)
    where
    as-B : select ≡ B.select H b
    as-B with early H b
    ... | true = refl
    ... | false = same-counted

  preferred : select ≡ first (routes H b)
  preferred = trans same (sym (first-route H b))

module _ (pick : Q.Pick) (k : Nat) (p : Assignment) (s : Supply)
         (r : Request) (b t c fuel : Nat) where
  private σ = pick b t c

  carry : Route → Reply
  carry no-route = Old.with-two-guards k p s σ (select (meant r) b) b t c fuel
  carry q@(names _) = Old.carry k p s σ q r b t c fuel
  carry q@(guard _ _ _) = Old.carry k p s σ q r b t c fuel

  ask : Reply
  ask = carry (wide r b)

  preserved : ask ≡ Q.ask pick k p s r b t c fuel
  preserved = go (wide r b)
    where
    go : (q : Route) → carry q ≡ Old.carry k p s σ q r b t c fuel
    go no-route = cong (λ a → Old.with-two-guards k p s σ a b t c fuel) (same (meant r) b)
    go (names _) = refl
    go (guard _ _ _) = refl
