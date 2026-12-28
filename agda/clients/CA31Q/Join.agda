{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31Q, what runs: one report, then a hunt with a given number of probes (CA31C), then
-- settling from the same report (CA31B). Each comes only if the one before it left the
-- status open. A hunt that found nothing, or stopped, is to CA31B a path that is refused.
module CA31Q.Join where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Assignments using (Assignment)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
open import CA19F.Program using (Point)
open import CA20F.Support using (support)
open import CA22L.Judge using (has-fuel)
open import CA22O.Right using (same-sum-keys)
open import CA22O.Use using (sum-keys; made-on)
open import CA28O.Preset using (route-after; tree-after)
open import CA28O.Way using (Decided)
open import CA31B.Settle using (settled-by)
open import CA31C.Hunt using (Reply; a-path; none; stopped; Found)
open import CA31C.Look using (look)

private
  -- Only application in a proof. The compiled program makes the argument once (CA20H).
  once : {A B : Set} → (A → B) → A → B
  once f x = f x

found? : {X : Set} (a : Reply X) → Decided (Found a)
found? (a-path _ _) = inl tt
found? (none _ _)   = inr λ ()
found? stopped      = inr λ ()

-- The solver's budget and the fuel, the number of probes, how many keys are decided at once,
-- and the guide
module _ (k m n r : Nat) (g : Assignment) where

  -- One list of keys, for the solver, for the status and for the hunt
  joined-on : (t : Nat) (P : Point) → Σ (List ID) (λ ks → ks ≡ support P) → Outcome (Nat × Nat)
  joined-on t P (ks , same) = once (settled-by (has-fuel (just ks) m) (found? (look r g t P ks same [] n))) (made-on k m true ks t P)

  joined : Route → Tree (Nat × Nat) → Outcome (Nat × Nat)
  joined (hints-for t P) T = once (joined-on t P) (sum-keys true P , same-sum-keys true P)
  joined plain           T = search m [] T

  -- After the decisions `δ`, which are taken first
  module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (δ : Decisions) where

    ask-joined : Outcome (Nat × Nat)
    ask-joined = joined (route-after δ (route o s γ)) (tree-after δ (tree o s γ))
