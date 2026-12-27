{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29Q, closed cases, each computed by Agda, with results written by hand: the four ways
-- of a query, what each client tells, and decisions.
module CA29Q.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import Kics.Types using (Pairᴸ)
open import Kics.Examples using (upToᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import CA15E.Prune using (Told; it-is; not-known)
import CA19F.Client as Client
import CA19F.Improved as Improved
open import CA19F.Queries using (change-offer; bundle-offer; area-offer)
open import CA27B.Controls using (three; x₀)
open import CA28O.Chains using (ask-chain; change-drawn; change-chain)
open import CA29Q.Proposal

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (m : Nat) (o : Offer e f) (γ : Envᴸ Δ) where

  -- The way, what CA19F.Client, CA19F.Improved and the proposal tell with a budget of 9, and the status
  seen : Way × (Told × Told × Told) × Status
  seen = way-of (route o [] γ) , (snd (Client.ask-quick 9 m o [] γ) , snd (Improved.ask-quick 9 m o [] γ) , snd (ask-quick 9 m o [] γ)) , status (search m [] (tree o [] γ))

------------------------------------------------------------------------
-- 1. A good path. `change` with `x` up to 2 and `y` up to 1 has three keys, and nothing pays 9.
-- ONLY THE PROPOSAL TELLS THE STATUS below the price.

below-the-price : seen 2 change-offer (three 9 2 1) ≡ (path-good , (not-known , not-known , it-is cut) , cut)
below-the-price = refl

at-the-price : seen 3 change-offer (three 9 2 1) ≡ (path-good , (it-is exhausted , it-is exhausted , it-is exhausted) , exhausted)
at-the-price = refl

-- Four is paid in two ways. With fuel for two keys one is found.
four-clients : (Client.ask 9 2 change-offer [] (three 4 2 1) ≡ outcome ((2 , 1) ∷ []) cut) × (Improved.ask 9 2 change-offer [] (three 4 2 1) ≡ outcome ((2 , 1) ∷ []) cut)
             × (ask-chain change-offer [] (three 4 2 1) (change-drawn 4 2 1) (change-chain 4 2 1) 9 2 ≡ outcome ((2 , 1) ∷ []) cut) × (ask 9 2 change-offer [] (three 4 2 1) ≡ outcome ((2 , 1) ∷ []) cut)
four-clients = refl , refl , refl , refl

------------------------------------------------------------------------
-- 2. A refused path. In `bundle` the second draw goes up to the first one. The search ends, so "cut"
-- would be wrong. The status stays unknown, and `ask` settles it.

refused-path : (seen 3 bundle-offer (three 2 0 0) ≡ (path-refused , (not-known , not-known , not-known) , exhausted)) × (ask 9 3 bundle-offer [] (three 2 0 0) ≡ outcome [] exhausted)
refused-path = refl , refl

------------------------------------------------------------------------
-- 3. No hints. A product has no package, and a target that is drawn isn't known.

no-package : (seen 5 area-offer (((tt , numᴸ 4) , numᴸ 2) , numᴸ 3) ≡ (without-hints , (it-is exhausted , it-is exhausted , it-is exhausted) , exhausted))
           × (ask 9 5 area-offer [] (((tt , numᴸ 4) , numᴸ 2) , numᴸ 3) ≡ outcome ((2 , 2) ∷ []) exhausted)
no-package = refl , refl

-- The target is 2 or 1 or 0, from a key of its own.
drawn-target : Envᴸ (∅ ▸ nat ▸ nat ▸ nat)
drawn-target = ((tt , upToᴸ (true ∷ true ∷ true ∷ []) (numᴸ 1)) , numᴸ 1) , numᴸ 1

open-target : (seen 3 change-offer drawn-target ≡ (without-hints , (it-is exhausted , it-is exhausted , it-is exhausted) , exhausted))
            × (ask 9 3 change-offer [] drawn-target ≡ outcome ((1 , 0) ∷ (0 , 0) ∷ []) exhausted)
open-target = refl , refl

------------------------------------------------------------------------
-- 4. After decisions. `x₀` is the first key of `x`: `false` makes it 2, and `true` leaves 1 and 0.

at-first : Bool → Decisions
at-first b = (x₀ , b) ∷ []

-- `x` is 2, so its other key is gone, and fuel for the one key of `y` is enough.
decided-for-a-value : (ask-quick-after 9 1 (at-first false) change-offer [] (three 9 2 1) ≡ ([] , it-is exhausted)) × (search 1 (at-first false) (tree change-offer [] (three 9 2 1)) ≡ outcome [] exhausted)
decided-for-a-value = refl , refl

decided-to-go-on : (ask-after 9 1 (at-first true) change-offer [] (three 1 2 1) ≡ outcome [] cut) × (ask-after 9 2 (at-first true) change-offer [] (three 1 2 1) ≡ outcome ((1 , 0) ∷ []) exhausted)
decided-to-go-on = refl , refl

-- A decision can make a refused path good: with `x` 2, `bundle` is a chain.
now-good : (way-of (route bundle-offer [] (three 2 9 0)) ≡ path-refused) × (way-of (taken (at-first false) (route bundle-offer [] (three 2 9 0))) ≡ path-good)
now-good = refl , refl
