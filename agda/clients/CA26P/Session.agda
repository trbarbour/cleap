{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26P: a private handle for the client that is installed, `CA19F.Client`. One report
-- answers the quick question and the final one, any number of times and in any order.
--
-- It is CA25C's handle with the installed client's keys: those of all draws, for the solver
-- and for the status. The query, its supply and arguments, the budget and the fuel are in
-- the type. What is told has the installed type, without a reason.
module CA26P.Session where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Prune using (Told)
open import CA19F.Program using (Point)
open import CA19F.Client using (Offer; Route; hints-for; plain; route; tree; ask-quick; ask)
open import CA22O.Use using (draw-keys; made-on)
open import CA24P.Package using (without-reason)
open import CA25C.Session using (Kept; quick-of; final-of; keep-made; keep-outcome)

private
  -- Only application in a proof. The compiled program makes the argument once (CA20H).
  once : {A B : Set} → (A → B) → A → B
  once f x = f x

module _ (k m : Nat) where

  keep-keys : Nat → Point → List ID → Kept
  keep-keys t P ks = once (keep-made k m (just ks)) (made-on k m true ks t P)

  keep : Route → Tree (Nat × Nat) → Kept
  keep (hints-for t P) T = once (keep-keys t P) (draw-keys true P)
  keep plain           T = once (keep-outcome k m) (search m [] T)

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} where

  record Handle (k m : Nat) (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) : Set where
    constructor handle
    field
      results : Kept
      genuine : results ≡ keep k m (route o s γ) (tree o s γ)
  open Handle public

  open-session : (k m : Nat) (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) → Handle k m o s γ
  open-session k m o s γ = handle (keep k m (route o s γ) (tree o s γ)) refl

------------------------------------------------------------------------
-- Demands in any order

data Demand : Set where
  quickly finally : Demand

data Reply : Set where
  told       : List (Nat × Nat) × Told → Reply
  settled-as : Outcome (Nat × Nat) → Reply

quick-from : Kept → List (Nat × Nat) × Told
quick-from K = without-reason (quick-of K)

answer : Kept → Demand → Reply
answer K quickly = told (quick-from K)
answer K finally = settled-as (final-of K)

serve-kept : Kept → List Demand → List Reply
serve-kept K []       = []
serve-kept K (d ∷ ds) = answer K d ∷ serve-kept K ds

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} where

  module _ {k m : Nat} {o : Offer e f} {s : Supply} {γ : Envᴸ Δ} where

    quick-now : Handle k m o s γ → List (Nat × Nat) × Told
    quick-now h = quick-from (results h)

    final : Handle k m o s γ → Outcome (Nat × Nat)
    final h = final-of (results h)

    serve : Handle k m o s γ → List Demand → List Reply
    serve h ds = serve-kept (results h) ds

  -- The installed client, asked again for each demand
  alone : (k m : Nat) (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) → Demand → Reply
  alone k m o s γ quickly = told (ask-quick k m o s γ)
  alone k m o s γ finally = settled-as (ask k m o s γ)

  each-alone : (k m : Nat) (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) → List Demand → List Reply
  each-alone k m o s γ []       = []
  each-alone k m o s γ (d ∷ ds) = alone k m o s γ d ∷ each-alone k m o s γ ds
