{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29S, what the user of a CA19F package runs: CA28O's one search, where an unknown
-- status is told as "cut" to a user who hands over the witness, or a path that is one.
module CA29S.Use where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Assignments using (Assignment)
open import CA19F.Package using (Offer; Route; route; tree)
open import CA20F.Judge using (Verdict; it-is; unknown)
open import CA28O.Preset using (route-after; tree-after)
open import CA28O.Use using (one-search; all-told; if-shown)
open import CA29S.Meet

private
  -- Only application in a proof. The compiled program makes the argument once (CA20H).
  once : {A B : Set} → (A → B) → A → B
  once f x = f x

module _ (e : Assignment) (r : Route) where

  -- The path is looked at only when the status isn't known.
  tell-by : Verdict → Verdict
  tell-by (it-is s)   = it-is s
  tell-by (unknown w) = if-shown (witness-route? e r) w

  all-told-by : List (Nat × Nat) × Verdict → List (Nat × Nat) × Verdict
  all-told-by (xs , w) = xs , tell-by w

module _ (k m : Nat) where

  -- With a witness. It isn't looked at, so it costs nothing.
  certified : (r : Route) → Tree (Nat × Nat) → Witnessed r → Outcome (Nat × Nat)
  certified r T _ = once all-told (one-search k m r T)

  -- With a path that may be one
  tried : Assignment → Route → Tree (Nat × Nat) → List (Nat × Nat) × Verdict
  tried e r T = once (all-told-by e r) (one-search k m r T)

  -- After some decisions, which may be none. The witness is about the query that is left.
  module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (δ : Decisions) where

    ask-certified : Witnessed (route-after δ (route o s γ)) → Outcome (Nat × Nat)
    ask-certified = certified (route-after δ (route o s γ)) (tree-after δ (tree o s γ))

    ask-tried : Assignment → List (Nat × Nat) × Verdict
    ask-tried p = tried p (route-after δ (route o s γ)) (tree-after δ (tree o s γ))
