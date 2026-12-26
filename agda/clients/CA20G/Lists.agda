{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20G: CA17B's repaired transition against the one that it had before. The old one
-- stands here as a definition, `step₀`, with the requests built from it. They are equal by
-- computation, so whatever was proved of the old search holds of the repaired one.
module CA20G.Lists where

open import Kics.Base
open import Kics.Bag using (cong; trans)
open import CA11F.Machine using (Item; item)
open import CA14G.Machine using (module Keep)
open import CA17B.Machine

private variable
  A : Set

step₀ : State A → State A
step₀ (searching vs [] ws)               = searching vs [] ws
step₀ (searching vs (item n δ t ∷ k) ws) = lift (Keep.advance vs ws n δ t k)
step₀ (opening g vs (w ∷ ws) i k)        = open-one g vs w ws (i ∷ k)
step₀ (opening g vs []       i k)        = searching vs (i ∷ k) []

resume₀ : Nat → State A → State A
resume₀ zero    σ                         = σ
resume₀ (suc q) (searching vs [] ws)      = searching vs [] ws
resume₀ (suc q) σ@(searching _ (_ ∷ _) _) = resume₀ q (step₀ σ)
resume₀ (suc q) σ@(opening _ _ _ _ _)     = resume₀ q (step₀ σ)

tick₀ : (Nat → Nat) → Search A → Search A
tick₀ grow (search′ g σ@(searching _ [] (_ ∷ _))) = search′ (grow g) (raise g σ)
tick₀ grow (search′ g σ)                          = search′ g (step₀ σ)

ask₀ : (Nat → Nat) → (k q : Nat) → Search A → Search A
ask₀ grow zero    q       s                                              = s
ask₀ grow (suc k) zero    s                                              = s
ask₀ grow (suc k) (suc q) s@(search′ g (searching _ [] []))              = s
ask₀ grow (suc k) (suc q) s@(search′ g (searching _ [] (_ ∷ _)))         = ask₀ grow (suc k) q (tick₀ grow s)
ask₀ grow (suc k) (suc q) s@(search′ g (searching _ (item _ _ t ∷ _) _)) = ask₀ grow (Keep.still t k) q (tick₀ grow s)
ask₀ grow (suc k) (suc q) s@(search′ g (opening _ _ _ _ _))              = ask₀ grow (suc k) q (tick₀ grow s)

------------------------------------------------------------------------

step-same : (σ : State A) → step σ ≡ step₀ σ
step-same (searching vs [] ws)               = refl
step-same (searching vs (item n δ t ∷ k) ws) = refl
step-same (opening g vs (w ∷ ws) i k)        = refl
step-same (opening g vs []       i k)        = refl

tick-same : (grow : Nat → Nat) (s : Search A) → tick grow s ≡ tick₀ grow s
tick-same grow (search′ g (searching vs [] []))      = refl
tick-same grow (search′ g (searching vs [] (_ ∷ _))) = refl
tick-same grow (search′ g σ@(searching _ (_ ∷ _) _)) = cong (search′ g) (step-same σ)
tick-same grow (search′ g σ@(opening _ _ _ _ _))     = cong (search′ g) (step-same σ)

resume-same : (q : Nat) (σ : State A) → resume q σ ≡ resume₀ q σ
resume-same zero    σ                         = refl
resume-same (suc q) (searching vs [] ws)      = refl
resume-same (suc q) σ@(searching _ (_ ∷ _) _) = trans (resume-same q (step σ)) (cong (resume₀ q) (step-same σ))
resume-same (suc q) σ@(opening _ _ _ _ _)     = trans (resume-same q (step σ)) (cong (resume₀ q) (step-same σ))

-- The same state after every request, so the same answers, phase and later replies
ask-same : (grow : Nat → Nat) (k q : Nat) (s : Search A) → ask grow k q s ≡ ask₀ grow k q s
ask-same grow zero    q       s                                              = refl
ask-same grow (suc k) zero    s                                              = refl
ask-same grow (suc k) (suc q) s@(search′ g (searching _ [] []))              = refl
ask-same grow (suc k) (suc q) s@(search′ g (searching _ [] (_ ∷ _)))         = trans (ask-same grow (suc k) q (tick grow s)) (cong (ask₀ grow (suc k) q) (tick-same grow s))
ask-same grow (suc k) (suc q) s@(search′ g (searching _ (item _ _ t ∷ _) _)) = trans (ask-same grow (Keep.still t k) q (tick grow s)) (cong (ask₀ grow (Keep.still t k) q) (tick-same grow s))
ask-same grow (suc k) (suc q) s@(search′ g (opening _ _ _ _ _))              = trans (ask-same grow (suc k) q (tick grow s)) (cong (ask₀ grow (suc k) q) (tick-same grow s))
