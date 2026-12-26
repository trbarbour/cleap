{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19K, a repair, and part of what runs. CA18F's `step` hands the three parts of
-- CA17D's next state on, one by one, and Agda's compiler unfolds that function. So the
-- compiled `step` has the transition three times, and GHC doesn't join them again: two of
-- them wait in the new state, and are done during the transfer or at the end. Here the
-- transition is the argument of a opaque function, which isn't unfolded. All
-- else is CA18F's. `CA19K.Same` proves that nothing is changed in the results.
module CA19K.Once where

open import Kics.Base
open import CA14G.Machine using (module Keep)
import CA17D.Machine as C
open import CA18F.Machine
open import CA18F.Replies

opaque
  settle : {A : Set} → C.State A → State A
  settle (C.state vs k ws) = searching vs k ws

step₁ : {A : Set} → State A → State A
step₁ (searching vs (item n t x ∷ k) ws) = settle (C.advance vs ws n t x k)
step₁ σ                                  = step σ

tick₁ : {A : Set} → (Nat → Nat) → Search A → Search A
tick₁ grow (search′ g σ@(searching _ [] (_ ∷ _))) = search′ (grow g) (raise g σ)
tick₁ grow (search′ g σ)                          = search′ g (step₁ σ)

ask₁ : {A : Set} → (Nat → Nat) → (k q : Nat) → Search A → Search A
ask₁ grow zero    q       s                                              = s
ask₁ grow (suc k) zero    s                                              = s
ask₁ grow (suc k) (suc q) s@(search′ g (searching _ [] []))              = s
ask₁ grow (suc k) (suc q) s@(search′ g (searching _ [] (_ ∷ _)))         = ask₁ grow (suc k) q (tick₁ grow s)
ask₁ grow (suc k) (suc q) s@(search′ g (searching _ (item _ _ x ∷ _) _)) = ask₁ grow (Keep.still x k) q (tick₁ grow s)
ask₁ grow (suc k) (suc q) s@(search′ g (opening _ _ _ _ _))              = ask₁ grow (suc k) q (tick₁ grow s)

repaired : (Nat → Nat) → (A : Set) → Service A
repaired grow A = record { S = Search A ; asked = ask₁ grow ; held = λ s → latest (now′ s) ; seen = λ s → phase (now′ s) ; taken = without′ }
