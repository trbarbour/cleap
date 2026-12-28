{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32Q, what runs: CA31Q's client with CA32C's index and with a credit for the hunt.
-- One report comes first. If it leaves the status open, a hunt looks for a path with a given
-- number of probes and a credit for all of them. If the hunt finds none, or stops, or is
-- interrupted, the status is settled from the same report (CA31B).
--
-- The hunt's reply comes without a proof. CA32Q.Right proves that it is safe to use it.
module CA32Q.Join where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Assignments using (Assignment)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
open import CA19F.Program using (Point)
open import CA19G.Index using (none)
open import CA22L.Cost using (price)
open import CA22L.Judge using (has-fuel)
open import CA22O.Use using (sum-keys; made-on)
open import CA28O.Preset using (route-after; tree-after)
open import CA28O.Way using (Decided)
open import CA30B.Guard using (alone)
open import CA31B.Settle using (settled-by)
open import CA32C.Indexed using (Says; path; none; stopped; Place; place)
open import CA32Q.Metered using (hunt)

private
  -- Only application in a proof. The compiled program makes the argument once (CA20H).
  once : {A B : Set} → (A → B) → A → B
  once f x = f x

-- The line at the start: the guard, with nothing decided
start : Nat → Point → List ID → List (Place ⊤)
start t P ks = place none (alone t P) (price ks []) ∷ []

Path : Says → Set
Path (path _ _) = ⊤
Path (none _)   = ⊥
Path stopped    = ⊥

path? : (s : Says) → Decided (Path s)
path? (path _ _) = inl tt
path? (none _)   = inr λ ()
path? stopped    = inr λ ()

-- The solver's budget and the fuel, the number of probes, the credit, and the guide
module _ (k m n c : Nat) (g : Assignment) where

  -- One list of keys, for the solver, for the status and for the hunt
  capped-on : (t : Nat) (P : Point) → List ID → Outcome (Nat × Nat)
  capped-on t P ks = once (settled-by (has-fuel (just ks) m) (path? (fst (hunt g n (start t P ks) c)))) (made-on k m true ks t P)

  capped : Route → Tree (Nat × Nat) → Outcome (Nat × Nat)
  capped (hints-for t P) T = once (capped-on t P) (sum-keys true P)
  capped plain           T = search m [] T

  -- After the decisions `δ`, which are taken first
  module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (δ : Decisions) where

    ask-capped : Outcome (Nat × Nat)
    ask-capped = capped (route-after δ (route o s γ)) (tree-after δ (tree o s γ))
