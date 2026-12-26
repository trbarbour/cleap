{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22N, generated programs with their source terms and what their callers know. The first
-- four are closed but for a plain number. The last two are open: both arguments hold choices.
module CA22N.Queries where

open import Kics.Base
open import Kics.Runtime
open import Kics.Supplies using (Below ; own ; siblings ; within)
open import Kics.Types
open import Kics.Examples using (upToᴸ ; upToᴱ)
open import Link.Translate using (Region ; _∋_ ; below)
open import Meaning.Demand hiding (join ; value)
open import Search.Programs using (numᴸ)
open import Translated using (upToᵗ)
open import CA10F.Workload using (looseᴱ ; looseᴸ ; triangleᴱ ; triangleᴸ)
open import CA10F.Linked using (looseᵗ ; triangleᵗ)
open import CA13I.Replay using (Trace ; traced)
open import CA21N.Split using (Known ; Regions ; Own ; Holds ; Foreign-to ; split)
open import CA21N.Programs using (wideᴱ ; wideᴸ ; besideᴱ ; besideᴸ ; capturedᴱ ; capturedᴸ)
open import CA21N.Certified using (Still ; no-key-in ; only-below ; wideᵗ ; besideᵗ ; capturedᵗ)
open import CA22N.Bridge

------------------------------------------------------------------------
-- One plain number

data Closed : Set where
  loose    : Closed     -- two draws of their own
  beside   : Closed     -- one argument for both fields, and here it is plain
  captured : Closed     -- the caller of `beside` draws that argument, so both fields share its keys
  triangle : Closed     -- the second draw depends on the first

source : Closed → Exp (∅ ▸ nat) (nat ⊗ nat)
source loose    = looseᴱ
source beside   = besideᴱ
source captured = capturedᴱ
source triangle = triangleᴱ

value-of : Closed → Supply → Natᴸ → Pairᴸ
value-of loose    = looseᴸ
value-of beside   = besideᴸ
value-of captured = capturedᴸ
value-of triangle = triangleᴸ

value : Closed → Nat → Pairᴸ
value q p = value-of q (left []) (numᴸ p)

-- The verdict reads the source term. The number isn't in it.
verdict : Closed → Bool
verdict q = split 0 (source q) (Still (∅ ▸ nat))

verdicts : (verdict loose ≡ true) × (verdict beside ≡ true) × (verdict captured ≡ false) × (verdict triangle ≡ false)
verdicts = refl , refl , refl , refl

plain : (p : Nat) → Holds (∅ ▸ nat) 0 tt (Still (∅ ▸ nat)) (tt , numᴸ p)
plain p = tt , λ i o → ⊥-elim (no-key-in p i o)

closed-right : (q : Closed) (p n : Nat) (δ : Decisions) → source-pairs (verdict q) n δ (value q p) ≡ search n δ (observePair (value q p))
closed-right loose    p = pairs-by-source (looseᵗ (left [])) 0 tt (Still (∅ ▸ nat)) (tt , numᴸ p) tt (plain p) (λ i ())
closed-right beside   p = pairs-by-source (besideᵗ (left [])) 0 tt (Still (∅ ▸ nat)) (tt , numᴸ p) tt (plain p) (λ i ())
closed-right captured p = pairs-by-source (capturedᵗ (left [])) 0 tt (Still (∅ ▸ nat)) (tt , numᴸ p) tt (plain p) (λ i ())
closed-right triangle p = pairs-by-source (triangleᵗ (left [])) 0 tt (Still (∅ ▸ nat)) (tt , numᴸ p) tt (plain p) (λ i ())

closed-traces : (q : Closed) (p n : Nat) (δ : Decisions) → source-traces (verdict q) n δ (value q p) ≡ traced n δ (observePair (value q p))
closed-traces loose    p = traces-by-source (looseᵗ (left [])) 0 tt (Still (∅ ▸ nat)) (tt , numᴸ p) tt (plain p) (λ i ())
closed-traces beside   p = traces-by-source (besideᵗ (left [])) 0 tt (Still (∅ ▸ nat)) (tt , numᴸ p) tt (plain p) (λ i ())
closed-traces captured p = traces-by-source (capturedᵗ (left [])) 0 tt (Still (∅ ▸ nat)) (tt , numᴸ p) tt (plain p) (λ i ())
closed-traces triangle p = traces-by-source (triangleᵗ (left [])) 0 tt (Still (∅ ▸ nat)) (tt , numᴸ p) tt (plain p) (λ i ())

------------------------------------------------------------------------
-- An open term. The caller of `wide` has drawn two numbers before. It passes one to each
-- parameter, or the same one to both. The source term is one, and what is known differs.

first-supply second-supply own-supply : Supply
first-supply  = left []
second-supply = left (right [])
own-supply    = left (right (right []))

first-draw second-draw : Nat → Natᴸ
first-draw  p = upToᴸ first-supply (numᴸ p)
second-draw p = upToᴸ second-supply (numᴸ p)

regions : Regions 2
regions = (tt , below first-supply) , below second-supply

owned : Own 2 regions
owned = (tt , λ i ()) , λ { i (inl ()) b ; i (inr a) b → siblings [] a (within (false ∷ []) (right []) i b) }

foreign : (s : Supply) → s ≡ own-supply → Foreign-to 2 regions (below s)
foreign .own-supply refl i (inl (inl ())) b
foreign .own-supply refl i (inl (inr a))  b = siblings [] a (within (false ∷ true ∷ []) (right []) i b)
foreign .own-supply refl i (inr a)        b = siblings (right []) a (within (false ∷ []) (right (right [])) i b)

Two : Ctx
Two = ∅ ▸ nat ▸ nat

apart-known same-known : Known Two 2
apart-known = (tt , ((tt , true) , false)) , ((tt , false) , true)
same-known  = (tt , ((tt , true) , false)) , ((tt , true) , false)

apart-value same-value : Nat → Pairᴸ
apart-value p = wideᴸ own-supply (first-draw p) (second-draw p)
same-value  p = wideᴸ own-supply (first-draw p) (first-draw p)

open-verdicts : (split 2 wideᴱ apart-known ≡ true) × (split 2 wideᴱ same-known ≡ false)
open-verdicts = refl , refl

apart-holds : (p : Nat) → Holds Two 2 regions apart-known ((tt , first-draw p) , second-draw p)
apart-holds p = (tt , λ i o → inl (inr (refl , only-below upToᵗ first-supply p i o))) , λ i o → inr (refl , only-below upToᵗ second-supply p i o)

same-holds : (p : Nat) → Holds Two 2 regions same-known ((tt , first-draw p) , first-draw p)
same-holds p = (tt , one) , one
  where
  one = λ i o → inl (inr (refl , only-below upToᵗ first-supply p i o))

open-apart : (p n : Nat) (δ : Decisions) → source-pairs (split 2 wideᴱ apart-known) n δ (apart-value p) ≡ search n δ (observePair (apart-value p))
open-apart p = pairs-by-source (wideᵗ own-supply) 2 regions apart-known ((tt , first-draw p) , second-draw p) owned (apart-holds p) (foreign own-supply refl)

open-same : (p n : Nat) (δ : Decisions) → source-pairs (split 2 wideᴱ same-known) n δ (same-value p) ≡ search n δ (observePair (same-value p))
open-same p = pairs-by-source (wideᵗ own-supply) 2 regions same-known ((tt , first-draw p) , first-draw p) owned (same-holds p) (foreign own-supply refl)
