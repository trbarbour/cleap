{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28O, what the user of a CA19F package runs: one pruned search with the keys of
-- the sum, and no second one. Where its evidence doesn't tell the status, the status is
-- "cut" (CA27B). That is said only to a user who hands over the route's certificate: one
-- path that asks for every key of the sum. Without it the status stays unknown.
module CA28O.Use where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Assignments using (Assignment)
open import CA19F.Package using (Offer; Route; route; tree)
open import CA20F.Judge using (Verdict; it-is; unknown; Why)
open import CA20F.Use using (the-sum's)
open import CA23Q.Use using (quick-one)
open import CA24P.Package using (both-indexes)
open import CA27B.Right using (Through-route)
open import CA28O.Preset
open import CA28O.Way

private
  -- Only application in a proof. The compiled program makes the argument once (CA20H).
  once : {A B : Set} → (A → B) → A → B
  once f x = f x

-- Not knowing is "cut". By itself that is no truth: `Controls.unfounded`.
told : Verdict → Status
told (it-is s)   = s
told (unknown _) = cut

all-told : List (Nat × Nat) × Verdict → Outcome (Nat × Nat)
all-told (xs , w) = outcome xs (told w)

if-shown : {P : Set} → Decided P → Why → Verdict
if-shown (inl _) w = it-is cut
if-shown (inr _) w = unknown w

module _ (e : Assignment) (r : Route) where

  -- The path is looked at only when the status isn't known.
  tell-by : Verdict → Verdict
  tell-by (it-is s)   = it-is s
  tell-by (unknown w) = if-shown (along-route? e r) w

  all-told-by : List (Nat × Nat) × Verdict → List (Nat × Nat) × Verdict
  all-told-by (xs , w) = xs , tell-by w

module _ (k m : Nat) where

  one-search : Route → Tree (Nat × Nat) → List (Nat × Nat) × Verdict
  one-search = quick-one k m both-indexes the-sum's

  -- With a certificate. It isn't looked at, so it costs nothing.
  certified : (r : Route) → Tree (Nat × Nat) → Through-route r → Outcome (Nat × Nat)
  certified r T _ = once all-told (one-search r T)

  -- With a path that may give one
  tried : Assignment → Route → Tree (Nat × Nat) → List (Nat × Nat) × Verdict
  tried e r T = once (all-told-by e r) (one-search r T)

  module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

    ask-certified : Through-route (route o s γ) → Outcome (Nat × Nat)
    ask-certified = certified (route o s γ) (tree o s γ)

    ask-tried : Assignment → List (Nat × Nat) × Verdict
    ask-tried p = tried p (route o s γ) (tree o s γ)

    -- After some decisions. The certificate is about the query with the decisions taken.
    module _ (δ : Decisions) where

      ask-certified-after : Through-route (route-after δ (route o s γ)) → Outcome (Nat × Nat)
      ask-certified-after = certified (route-after δ (route o s γ)) (tree-after δ (tree o s γ))

      ask-tried-after : Assignment → List (Nat × Nat) × Verdict
      ask-tried-after p = tried p (route-after δ (route o s γ)) (tree-after δ (tree o s γ))
