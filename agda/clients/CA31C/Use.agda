{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31C, what the user of a CA19F package runs. The pruned search comes first. If its
-- status isn't known, a hunt with a given number of probes looks for a witness. One that is
-- found says "cut". Otherwise nothing is said, and the original search settles the status.
--
-- CA30C's test of a path isn't used: what is found comes with its proof.
module CA31C.Use where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Assignments using (Assignment)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
open import CA19F.Program using (Point)
open import CA20F.Judge using (Verdict; it-is; unknown)
open import CA20F.Support using (support)
open import CA20F.Use using (the-sum's)
open import CA22O.Right using (same-sum-keys)
open import CA22O.Use using (sum-keys)
open import CA23Q.Use using (quick-with-one)
open import CA24P.Package using (both-indexes)
open import CA28O.Preset using (route-after; tree-after)
open import CA28O.Use using (one-search)
open import CA30Q.Desk using (settle)
open import CA31C.Look
open import CA31C.Hunt using (Reply; a-path; none; stopped)

private
  -- Only application in a proof. The compiled program makes the argument once (CA20H).
  once : {A B : Set} → (A → B) → A → B
  once f x = f x

-- The hunt is looked at only when the status isn't known. That there is no witness says
-- nothing about the status, and neither does a hunt that stopped.
module _ {X : Set} (a : Reply X) where

  tell-found : Verdict → Verdict
  tell-found (it-is s)   = it-is s
  tell-found (unknown w) = by a
    where
    by : Reply X → Verdict
    by (a-path _ _) = it-is cut
    by (none _ _)   = unknown w
    by stopped      = unknown w

  all-found : List (Nat × Nat) × Verdict → List (Nat × Nat) × Verdict
  all-found (xs , w) = xs , tell-found w

-- The solver's budget and the fuel, the number of probes, how many keys are decided at once,
-- and the guide
module _ (k m n r : Nat) (g : Assignment) where

  -- One list of keys, for the solver, for the status and for the hunt
  hunted-on : (t : Nat) (P : Point) → Σ (List ID) (λ ks → ks ≡ support P) → List (Nat × Nat) × Verdict
  hunted-on t P (ks , same) = once (all-found (look r g t P ks same [] n)) (quick-with-one k m both-indexes the-sum's t P ks)

  hunted : Route → Tree (Nat × Nat) → List (Nat × Nat) × Verdict
  hunted (hints-for t P) T = once (hunted-on t P) (sum-keys true P , same-sum-keys true P)
  hunted plain           T = one-search k m plain T

  -- After the decisions `δ`, which are taken first
  module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (δ : Decisions) where

    ask-hunted : List (Nat × Nat) × Verdict
    ask-hunted = hunted (route-after δ (route o s γ)) (tree-after δ (tree o s γ))

    -- With the original search where the status is still unknown
    settle-hunted : Outcome (Nat × Nat)
    settle-hunted = settle ask-hunted (search m δ (tree o s γ))
