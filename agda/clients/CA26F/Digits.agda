{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26F, the part that runs, on CA13H's store. A store defines each unknown by OLDER ones
-- or leaves it open. So the oldest member of a class is open, and all later members are signed
-- copies. With the first requested key as the oldest unknown, a solution is a number with one
-- binary digit for each open unknown, the first request most significant. No list is made and
-- no power of two is needed. No proof is here.
module CA26F.Digits where

open import Kics.Base
open import Agda.Builtin.Nat using (div-helper ; mod-helper)
open import CA13H.Language using (Val)
open import CA13H.Store using (Form ; Store ; val)
open import CA13H.Brute using (same)

private variable
  A : Set

------------------------------------------------------------------------
-- 1. Binary digits, the last one first

half : Nat → Nat
half k = div-helper 0 1 k 1

some : Nat → Bool
some zero    = false
some (suc _) = true

odd : Nat → Bool
odd k = some (mod-helper 0 1 k 1)

-- One more digit at the end
shifted : Bool → Nat → Nat
shifted false r = r + r
shifted true  r = suc (r + r)

digit : Bool → Maybe Nat → Maybe Nat
digit b nothing  = nothing
digit b (just r) = just (shifted b r)

keep : Bool → Maybe A → Maybe A
keep true  r = r
keep false r = nothing

------------------------------------------------------------------------
-- 2. The number of a solution, and the solution with a number

rank : (n : Nat) → Store n → Val n → Maybe Nat
rank zero    σ             ρ       = just 0
rank (suc n) (σ , nothing) (ρ , b) = digit b (rank n σ ρ)
rank (suc n) (σ , just h)  (ρ , b) = keep (same b (val n ρ h)) (rank n σ ρ)

with-bit : {n : Nat} → Bool → Maybe (Val n) → Maybe (Val (suc n))
with-bit b nothing  = nothing
with-bit b (just ρ) = just (ρ , b)

with-form : (n : Nat) → Form n → Maybe (Val n) → Maybe (Val (suc n))
with-form n h nothing  = nothing
with-form n h (just ρ) = just (ρ , val n ρ h)

-- A number is too large if something is left when all digits are used.
unrank : (n : Nat) → Store n → Nat → Maybe (Val n)
unrank zero    σ             zero    = just tt
unrank zero    σ             (suc _) = nothing
unrank (suc n) (σ , nothing) k       = with-bit (odd k) (unrank n σ (half k))
unrank (suc n) (σ , just h)  k       = with-form n h (unrank n σ k)

-- How many digits: the open unknowns
opens : (n : Nat) → Store n → Nat
opens zero    σ             = 0
opens (suc n) (σ , nothing) = suc (opens n σ)
opens (suc n) (σ , just _)  = opens n σ
