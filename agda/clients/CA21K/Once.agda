{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21K, what runs: CA19F's `quick` with one report. `quick` names the report in both
-- parts of its result, and the compiled program makes it for each part that is used. Here
-- the report goes to a function that takes it apart once. The ordinary route gets the
-- same treatment, for its outcome.
--
-- Such a function alone isn't always enough. This Agda writes the call of `from-outcome`
-- out, with the search in both parts again. `once` keeps the call whole, as in step CA20H.
-- It is only application in a proof. `Controls.quick-bare` is without it.
module CA21K.Once where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA13H.Language using (Var)
open import CA15E.Prune
open import CA18B.Hints using (size; key)
open import CA19F.Program using (Point; keys-of)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree; report-at)

private
  once : {A B : Set} → (A → B) → A → B
  once f x = f x

module _ {A : Set} where

  from-report : (n : Nat) → (Var n → ID) → (k : Nat) → Report n A → List A × Told
  from-report n key k (report xs w us _ _) = xs , tells w (all-ample n key k us)

  from-outcome : Outcome A → List A × Told
  from-outcome (outcome xs s) = xs , it-is s

module _ (k m : Nat) where

  quick-once : Route → Tree (Nat × Nat) → List (Nat × Nat) × Told
  quick-once (hints-for n P) T = once (from-report (size (keys-of P)) (key (keys-of P)) k) (report-at k m n P)
  quick-once plain           T = once from-outcome (search m [] T)

  -- For an offer, as CA19F's `ask-quick`
  ask-once : {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} → Offer e f → Supply → Envᴸ Δ → List (Nat × Nat) × Told
  ask-once o s γ = quick-once (route o s γ) (tree o s γ)
