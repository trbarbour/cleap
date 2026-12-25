{-# OPTIONS --safe --cubical-compatible #-}

-- The rule of CA13E.Step applied to what the generator has made. The two endpoints of
-- each statement, the source term and the program, come from the registry. In a proof
-- stand: which argument is matched, the arm for zero, the way to the call, and four
-- unfoldings. No place, prefix, region or proof about identities is written.
module CA13E.Applied where

open import Kics.Base
open import Kics.Runtime
open import Kics.Types
open import Kics.Examples hiding (one)
open import Meaning.Demand hiding (join)
open import Link.Read
open import Link.Translate
open import Link.Places
open import Translated using (+ᵗ; coinᵗ; doubleᵗ)
open import CA13E.Beside
open import CA13E.Step
open import CA13E.Equations
open import CA13E.Programs

private
  a-coin : ∀ {Γ} → Aside Γ nat (call coinᴱ ε) (λ s _ → coinᴸ (left s))
  a-coin s = call⁺ s (no-args⁺ (right s)) (coinᵗ (left s))

-- A choice at the place of the step, and the call at `left (right s)`.
upTo-step : Step {Γ = ∅ ▸ nat ▸ nat ▸ nat} here nat _ _ (R ∷ L ∷ [])
upTo-step = chosen-right (λ s → suc⁺ s (var⁺ (left s) (there here))) recursive

upToᵗ : TranslatesFor steps upTo
upToᵗ = recursion upToᴸ here zero⁺ upTo-step
  (unfolds upToᴸ)

-- The call is bound and used twice. The whole side `right s` is left to `x + x`.
shared-step : Step {Γ = ∅ ▸ nat ▸ nat ▸ nat} here nat _ _ (L ∷ L ∷ [])
shared-step = bound recursive λ s →
  call⁺ s (two-args⁺ (right s) (var⁺ (left (right s)) here) (var⁺ (left (right (right s))) here)) (+ᵗ (left s))

sharedᵗ : TranslatesFor steps shared
sharedᵗ = recursion sharedᴸ here a-coin shared-step
  (unfolds sharedᴸ)

tallyᵗ : TranslatesFor steps tally
tallyᵗ = recursion tallyᴸ here zero⁺
  (in-body a-coin (in-argument₂ +ᵗ (λ s → var⁺ s here) recursive))
  (unfolds tallyᴸ)

spreadᵗ : TranslatesFor steps spread
spreadᵗ = recursion spreadᴸ here (λ s → var⁺ s (there here))
  (chosen-left (in-suc recursive) λ s → call⁺ s (two-args⁺ (right s) (var⁺ (left (right s)) (there (there (there here)))) (a-coin (left (right (right s))))) (+ᵗ (left s)))
  (unfolds spreadᴸ)

mixedᵗ : TranslatesFor steps mixed
mixedᵗ = recursion mixedᴸ here a-coin
  (in-argument₁ +ᵗ (in-argument doubleᵗ recursive) a-coin)
  (unfolds mixedᴸ)

pairingᵗ : TranslatesFor steps pairing
pairingᵗ s = suc⁺ s (zero⁺ (left s))

firstᵗ : TranslatesFor steps first
firstᵗ = recursion firstᴸ here zero⁺ (in-argument pairingᵗ (in-first recursive a-coin))
  (unfolds firstᴸ)

secondᵗ : TranslatesFor steps second
secondᵗ = recursion secondᴸ here zero⁺ (in-argument pairingᵗ (in-second a-coin recursive))
  (unfolds secondᴸ)

endsᵗ : TranslatesFor steps ends
endsᵗ = recursion endsᴸ here (λ s → choice⁺ s (zero⁺ (left s)) (suc⁺ (right s) (zero⁺ (left (right s)))))
  (chosen-right (λ s → suc⁺ s (suc⁺ (left s) (zero⁺ (left (left s))))) recursive) (unfolds endsᴸ)
