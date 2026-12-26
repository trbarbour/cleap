{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19K: the repaired requests are CA18F's, for every state, quota and growth. So the
-- client's reports are too.
module CA19K.Same where

open import Kics.Base
open import Kics.Bag using (cong; trans)
open import CA14G.Machine using (module Keep)
import CA17D.Machine as C
open import CA18F.Machine
open import CA18F.Replies
open import CA18F.Same using (tries)
open import CA19K.Client
open import CA19K.Once

private variable
  A : Set

opaque
  unfolding settle

  settled : (σ : C.State A) → settle σ ≡ lift σ
  settled σ = refl

step-same : (σ : State A) → step₁ σ ≡ step σ
step-same (searching vs [] ws)               = refl
step-same (searching vs (item n t x ∷ k) ws) = settled (C.advance vs ws n t x k)
step-same (opening g vs ws i k)              = refl

tick-same : (grow : Nat → Nat) (s : Search A) → tick₁ grow s ≡ tick grow s
tick-same grow (search′ g (searching vs [] []))               = refl
tick-same grow (search′ g (searching vs [] (_ ∷ _)))          = refl
tick-same grow (search′ g σ@(searching _ (_ ∷ _) _))         = cong (search′ g) (step-same σ)
tick-same grow (search′ g (opening h vs ws i k))              = refl

ask-same : (grow : Nat → Nat) (k q : Nat) (s : Search A) → ask₁ grow k q s ≡ ask grow k q s
ask-same grow zero    q       s                                              = refl
ask-same grow (suc k) zero    s                                              = refl
ask-same grow (suc k) (suc q) s@(search′ g (searching _ [] []))              = refl
ask-same grow (suc k) (suc q) s@(search′ g (searching _ [] (_ ∷ _)))         = trans (cong (ask₁ grow (suc k) q) (tick-same grow s)) (ask-same grow (suc k) q (tick grow s))
ask-same grow (suc k) (suc q) s@(search′ g (searching _ (item _ _ x ∷ _) _)) = trans (cong (ask₁ grow (Keep.still x k) q) (tick-same grow s)) (ask-same grow (Keep.still x k) q (tick grow s))
ask-same grow (suc k) (suc q) s@(search′ g (opening _ _ _ _ _))              = trans (cong (ask₁ grow (suc k) q) (tick-same grow s)) (ask-same grow (suc k) q (tick grow s))

same-reports₁ : {B : Set} (see : Reply A → B) (grow : Nat → Nat) (qs : List (Nat × Nat)) (s : Search A)
              → Summed.once see (repaired grow A) qs s ≡ Summed.once see (tries grow A) qs s
same-reports₁ see grow []             s = refl
same-reports₁ see grow ((k , q) ∷ qs) s = trans (cong (λ r → Summed.answered see (repaired grow _) qs r) (ask-same grow k q s))
  (cong (see (reply _ (seen (asked k q s))) ∷_) (same-reports₁ see grow qs (taken (asked k q s))))
  where open Service (tries grow _)
