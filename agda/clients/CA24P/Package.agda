{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24P: a private copy of what the user of CA19F's package sees, with CA23Q's route
-- behind it. The packages, the offers and the routes are CA19F's own. Only the functions
-- that answer are new, and `ask-quick` and `ask` have the types that they have there.
--
-- The copy has two forms. `same-keys` gives the solver CA19F's keys, those of all draws.
-- Nothing that a user sees changes. `shorter` is CA23Q's route: the solver has the keys of
-- the sum, and the evidence for the status is a choice. It can know more than CA19F, and
-- has a reason where it doesn't.
module CA24P.Package where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Prune using (Told; not-known) renaming (it-is to told-is)
open import CA18B.Hints using (size)
open import CA19F.Program using (Point)
open import CA19F.Package public using (Package; package; Offer; checked; ordinary; Route; hints-for; plain; route-for; tree; route)
open import CA20F.Judge using (Verdict; it-is; unknown)
open import CA20F.Use using (Evidence)
open import CA22L.Judge using (has-fuel)
open import CA22O.Search using (Made)
open import CA22O.Use using (Indexes; indexes; draw-keys; made-on; from-outcome)
open import CA23Q.Use using (told-late; settled-late; quick-one; whole-one; alone)

private
  -- Only application in a proof. The compiled program makes the argument once (CA20H).
  once : {A B : Set} → (A → B) → A → B
  once f x = f x

data Form : Set where
  same-keys : Form
  shorter   : Evidence → Form

-- CA19F's type has no place for a reason.
forget : Verdict → Told
forget (it-is s)   = told-is s
forget (unknown _) = not-known

without-reason : List (Nat × Nat) × Verdict → List (Nat × Nat) × Told
without-reason q = fst q , forget (snd q)

both-indexes : Indexes
both-indexes = indexes true true

module _ (k m : Nat) where

  private
    report-of : Nat → Point → (ks : List ID) → Made (size ks) (Nat × Nat)
    report-of t P ks = made-on k m true ks t P

    -- The solver's keys are counted for the status too.
    told-by : Nat → Point → List ID → List (Nat × Nat) × Verdict
    told-by t P ks = once (told-late m (just ks)) (report-of t P ks)

    settled-by : Nat → Point → List ID → Outcome (Nat × Nat)
    settled-by t P ks = once (settled-late m (just ks)) (report-of t P ks)

  -- With fuel for every key the status needs no search.
  status-by : Nat → Point → List ID → Bool → Verdict
  status-by t P ks true  = it-is exhausted
  status-by t P ks false = snd (told-by t P ks)

  private
    status-from : Nat → Point → List ID → Verdict
    status-from t P ks = status-by t P ks (has-fuel (just ks) m)

  -- The answers, and the verdict with its reason
  explained : Form → Route → Tree (Nat × Nat) → List (Nat × Nat) × Verdict
  explained same-keys   (hints-for t P) T = once (told-by t P) (draw-keys true P)
  explained same-keys   plain           T = once from-outcome (search m [] T)
  explained (shorter v) r               T = quick-one k m both-indexes v r T

  quick : Form → Route → Tree (Nat × Nat) → List (Nat × Nat) × Told
  quick c r T = once without-reason (explained c r T)

  whole : Form → Route → Tree (Nat × Nat) → Outcome (Nat × Nat)
  whole same-keys   (hints-for t P) T = once (settled-by t P) (draw-keys true P)
  whole same-keys   plain           T = search m [] T
  whole (shorter v) r               T = whole-one k m both-indexes v r T

  -- The verdict for a user who wants no answers
  status-of : Form → Route → Tree (Nat × Nat) → Verdict
  status-of same-keys   (hints-for t P) T = once (status-from t P) (draw-keys true P)
  status-of same-keys   plain           T = it-is (status (search m [] T))
  status-of (shorter v) r               T = alone k m both-indexes v r T

  module _ (c : Form) {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

    -- As in CA19F
    ask-quick : List (Nat × Nat) × Told
    ask-quick = quick c (route o s γ) (tree o s γ)

    ask : Outcome (Nat × Nat)
    ask = whole c (route o s γ) (tree o s γ)

    -- New: with the reason, and the verdict alone
    ask-explained : List (Nat × Nat) × Verdict
    ask-explained = explained c (route o s γ) (tree o s γ)

    ask-status : Verdict
    ask-status = status-of c (route o s γ) (tree o s γ)
