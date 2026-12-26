{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23R, CA22N's generated programs with a third search below every pair. One continuation
-- is cheap, a coin. The other draws a number below the sum of the two, so it reads the keys of
-- both again and depends on both values.
module CA23R.Queries where

open import Kics.Base
open import Kics.Runtime
open import Kics.Types hiding (pair)
open import Kics.Examples using (coinᴸ ; _+ᴸ_)
open import Meaning.Demand using (nat ; _⊗_ ; ∅ ; _▸_)
open import Search.Programs using (numᴸ)
open import CA10F.Linked using (looseᵗ ; triangleᵗ)
open import CA13A.Stream using (Stream)
open import CA13I.Replay using (traced ; on-answers)
open import CA21N.Split using (Known ; split)
open import CA21N.Programs using (wideᴱ)
open import CA21N.Certified using (Still ; wideᵗ ; besideᵗ ; capturedᵗ)
open import CA22J.Sums using (underᴸ ; below-sum)
open import CA22N.Queries
open import CA23R.Routes

-- No draw of the queries starts from here, and no key of a repeated caller (CA23R.Program) is below it.
third-supply : Supply
third-supply = right (right (right (right [])))

data More : Set where
  cheap : More
  dear  : More

-- The third tree is the same at every pair. The decisions of the place say how the sum went.
third-tree : More → Pairᴸ → Tree Nat
third-tree cheap _           = observeNat (coinᴸ (left third-supply))
third-tree dear  (pairᴸ a b) = observeNat (underᴸ (left third-supply) (_+ᴸ_ (right third-supply) a b))
third-tree dear  _           = fail

then-draw : More → Pairᴸ → Nat × Nat → Tree (Nat × Nat)
then-draw m t = below-sum (third-tree m t)

------------------------------------------------------------------------
-- The clients, and that they are right. Each query brings the evidence that its verdict needs.

going : More → Bool → Check → Nat → Decisions → Pairᴸ → Stream (Nat × Nat)
going m yes c n δ t = Joined.routed (going-on (then-draw m t)) yes c n δ t

Right : Bool → Pairᴸ → Set
Right yes t = (m : More) (c : Check) (n : Nat) (δ : Decisions) → going m yes c n δ t ≡ flat (search n δ (observePair t >>=ᵀ then-draw m t))

States : Bool → Pairᴸ → Set
States yes t = (c : Check) (n : Nat) (δ : Decisions) → Joined.routed tracing yes c n δ t ≡ flat (on-answers (from-caller δ) (traced n δ (observePair t)))

closed-joined : (q : Closed) (p : Nat) → Right (verdict q) (value q p) × States (verdict q) (value q p)
closed-joined loose    p = (λ m c n δ → joined-right (looseᵗ (left [])) 0 tt (Still (∅ ▸ nat)) (tt , numᴸ p) tt (plain p) (λ i ()) c n δ (then-draw m (value loose p)))
                        , states-right (looseᵗ (left [])) 0 tt (Still (∅ ▸ nat)) (tt , numᴸ p) tt (plain p) (λ i ())
closed-joined beside   p = (λ m c n δ → joined-right (besideᵗ (left [])) 0 tt (Still (∅ ▸ nat)) (tt , numᴸ p) tt (plain p) (λ i ()) c n δ (then-draw m (value beside p)))
                        , states-right (besideᵗ (left [])) 0 tt (Still (∅ ▸ nat)) (tt , numᴸ p) tt (plain p) (λ i ())
closed-joined captured p = (λ m c n δ → joined-right (capturedᵗ (left [])) 0 tt (Still (∅ ▸ nat)) (tt , numᴸ p) tt (plain p) (λ i ()) c n δ (then-draw m (value captured p)))
                        , states-right (capturedᵗ (left [])) 0 tt (Still (∅ ▸ nat)) (tt , numᴸ p) tt (plain p) (λ i ())
closed-joined triangle p = (λ m c n δ → joined-right (triangleᵗ (left [])) 0 tt (Still (∅ ▸ nat)) (tt , numᴸ p) tt (plain p) (λ i ()) c n δ (then-draw m (value triangle p)))
                        , states-right (triangleᵗ (left [])) 0 tt (Still (∅ ▸ nat)) (tt , numᴸ p) tt (plain p) (λ i ())

-- The open term. What the caller knows of its two arguments is proved with CA22N's evidence.
open-apart-joined : (p : Nat) → Right (split 2 wideᴱ apart-known) (apart-value p) × States (split 2 wideᴱ apart-known) (apart-value p)
open-apart-joined p = (λ m c n δ → joined-right (wideᵗ own-supply) 2 regions apart-known ((tt , first-draw p) , second-draw p) owned (apart-holds p) (foreign own-supply refl) c n δ (then-draw m (apart-value p)))
                   , states-right (wideᵗ own-supply) 2 regions apart-known ((tt , first-draw p) , second-draw p) owned (apart-holds p) (foreign own-supply refl)

open-same-joined : (p : Nat) → Right (split 2 wideᴱ same-known) (same-value p) × States (split 2 wideᴱ same-known) (same-value p)
open-same-joined p = (λ m c n δ → joined-right (wideᵗ own-supply) 2 regions same-known ((tt , first-draw p) , first-draw p) owned (same-holds p) (foreign own-supply refl) c n δ (then-draw m (same-value p)))
                  , states-right (wideᵗ own-supply) 2 regions same-known ((tt , first-draw p) , first-draw p) owned (same-holds p) (foreign own-supply refl)
