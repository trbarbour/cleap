{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36P, the part that runs: a caller who has the amount due as a number, and answers that are taken before the search
-- begins. The first three functions are the clients that settle, as CA35A uses them for `bundle`. Their keys are those of the
-- sum, so the amount was read in one place only, the route. The last two are CA19F.GivenAmount's, now after decisions. They count
-- the keys of all numbers, and leave out the amount. Both take the numbers with the decisions already in them.
-- An amount that was computed takes the landed way, with nothing changed.
module CA36P.Caller where

open import Kics.Base
open import Kics.Runtime hiding (run ; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx ; nat ; _⊗_ ; Exp)
open import CA15E.Assignments using (Assignment)
open import CA15E.Prune using (Told)
import CA19F.Client as Installed
open import CA19F.Package using (Offer ; checked ; ordinary ; Package ; Route ; route ; tree)
open import CA19F.Program using (at-test)
open import CA20F.Judge using (Verdict)
open import CA28O.Preset using (route-after ; tree-after ; resolve-point)
open import CA28O.Use using (tried)
open import CA31B.Settle using (whole)
open import CA31Q.Join using (joined)
open import CA34P.Target using (route-with)
open import CA35P.Skip public using (Amount ; number ; computed)
open import CA35P.Skip using (at-end ; quick-but ; whole-but)

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} where

  route-of : (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) → Amount o γ → Route
  route-of o s γ (number t) = route-with o s γ t
  route-of o s γ computed   = route o s γ

  module _ (k m : Nat) (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (a : Amount o γ) (δ : Decisions) where

    -- CA31B's client, with a path. This is the one that CA35A settles with.
    settle : Assignment → Outcome (Nat × Nat)
    settle p = whole k m p (route-after δ (route-of o s γ a)) (tree-after δ (tree o s γ))

    -- What is known before anything is settled
    first : Assignment → List (Nat × Nat) × Verdict
    first p = tried k m p (route-after δ (route-of o s γ a)) (tree-after δ (tree o s γ))

    -- CA31Q's client, which looks for a path itself, with n probes of r keys
    hunt : (n r : Nat) → Assignment → Outcome (Nat × Nat)
    hunt n r g = joined k m n r g (route-after δ (route-of o s γ a)) (tree-after δ (tree o s γ))

  module _ (k m : Nat) where

    -- CA19F.GivenAmount after decisions
    ask-after : (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) → Amount o γ → Decisions → Outcome (Nat × Nat)
    ask-after (checked p)    s γ (number (n , _)) δ =
      whole-but k m n (resolve-point δ (at-test (Package.program p) s γ)) (at-end (Package.program p) (Package.owed p) s γ)
    ask-after o@(ordinary _) s γ (number _)       δ = Installed.whole k m (route-after δ (route o s γ)) (tree-after δ (tree o s γ))
    ask-after o              s γ computed         δ = Installed.whole k m (route-after δ (route o s γ)) (tree-after δ (tree o s γ))

    quick-after : (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) → Amount o γ → Decisions → List (Nat × Nat) × Told
    quick-after (checked p)    s γ (number (n , _)) δ =
      quick-but k m n (resolve-point δ (at-test (Package.program p) s γ)) (at-end (Package.program p) (Package.owed p) s γ)
    quick-after o@(ordinary _) s γ (number _)       δ = Installed.quick k m (route-after δ (route o s γ)) (tree-after δ (tree o s γ))
    quick-after o              s γ computed         δ = Installed.quick k m (route-after δ (route o s γ)) (tree-after δ (tree o s γ))
