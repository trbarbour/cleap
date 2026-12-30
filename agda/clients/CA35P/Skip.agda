{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35P, the part that runs: a private copy of what CA19F.Client answers, for a caller who has the amount due as
-- a number. CA34P's route keeps that number. The installed client still looked for keys in the amount, one
-- constructor after the other. Here the gathering leaves out this one argument, and goes through all others as before.
-- An amount that was computed takes the installed way, with nothing changed.
module CA35P.Skip where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx ; Ty ; Var ; here ; there ; _▸_ ; nat ; _⊗_ ; Exp)
open import CA15E.Prune using (Told)
import CA19F.Client as Installed
open import CA19F.Package using (Offer ; checked ; ordinary ; Package)
open import CA19F.Program using (Program ; draw ; test ; Point ; at-test ; keysᴱ)
open import CA18B.Hints using (keysᴺ)
open import CA21L.Distinct using (distinct-indexed)
open import CA22O.Use using (made-on)
open import CA23Q.Use using (told-late ; settled-late)
open import CA24P.Package using (without-reason)
open import CA34P.Target using (Target)

private variable
  Γ : Ctx

------------------------------------------------------------------------
-- 1. The keys of all numbers but one

-- Where a variable of the query is at the test, behind all draws
at-end : (Q : Program Γ) → Var Γ nat → (s : Supply) (γ : Envᴸ Γ) → Var (Point.scope (at-test Q s γ)) nat
at-end (draw _ _ _ Q) x s γ = at-end Q (there x) _ _
at-end (test _ _ _)   x s γ = x

keys-but : {τ : Ty} → Var Γ τ → Envᴸ Γ → List ID
keys-but (here {Γ})                (γ , _) = keysᴱ Γ γ
keys-but (there {σ = nat} x)       (γ , a) = keys-but x γ ++ keysᴺ a
keys-but (there {σ = _ ⊗ _} x)     (γ , _) = keys-but x γ

gathered-but : (P : Point) → Var (Point.scope P) nat → List ID
gathered-but P x = distinct-indexed (keys-but x (Point.numbers P))

------------------------------------------------------------------------
-- 2. The installed client's two functions, for any list of keys

module _ (k m : Nat) (t : Nat) (P : Point) where

  -- `ks` is an argument, so that it is computed once.
  quick-on : List ID → List (Nat × Nat) × Told
  quick-on ks = without-reason (told-late m (just ks) (made-on k m true ks t P))

  whole-on : List ID → Outcome (Nat × Nat)
  whole-on ks = settled-late m (just ks) (made-on k m true ks t P)

  -- The point is an argument too. The compiled program would make it, and with it all draws, once for each use.
  quick-but : Var (Point.scope P) nat → List (Nat × Nat) × Told
  quick-but x = quick-on (gathered-but P x)

  whole-but : Var (Point.scope P) nat → Outcome (Nat × Nat)
  whole-but x = whole-on (gathered-but P x)

------------------------------------------------------------------------
-- 3. What the caller asks

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} where

  -- The amount due: a number with its proof, or only what stands among the arguments
  data Amount (o : Offer e f) (γ : Envᴸ Δ) : Set where
    number   : Target o γ → Amount o γ
    computed : Amount o γ

  module _ (k m : Nat) where

    ask-quick : (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) → Amount o γ → List (Nat × Nat) × Told
    ask-quick (checked p)    s γ (number (n , _)) =
      quick-but k m n (at-test (Package.program p) s γ) (at-end (Package.program p) (Package.owed p) s γ)
    ask-quick o@(ordinary _) s γ (number _)       = Installed.ask-quick k m o s γ
    ask-quick o              s γ computed         = Installed.ask-quick k m o s γ

    ask : (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) → Amount o γ → Outcome (Nat × Nat)
    ask (checked p)    s γ (number (n , _)) =
      whole-but k m n (at-test (Package.program p) s γ) (at-end (Package.program p) (Package.owed p) s γ)
    ask o@(ordinary _) s γ (number _)       = Installed.ask k m o s γ
    ask o              s γ computed         = Installed.ask k m o s γ
