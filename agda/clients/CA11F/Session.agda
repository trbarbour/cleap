{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11F, what a client is given. A `Session` is a state together with the proof
-- of what it stands for, so it can't be made from another tree, fuel or start. Its
-- report has a case of its own for a pause: absence can be concluded from one case
-- only, and neither a pause nor a cut is that case.
module CA11F.Session where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA11F.Machine
open import CA11F.Meaning

record Session {A : Set} (n : Nat) (δ : Decisions) (t : Tree A) : Set where
  constructor session
  field
    now  : State A
    same : ⟦ now ⟧ ≡ search n δ t
open Session public

module _ {A : Set} {n : Nat} {δ : Decisions} {t : Tree A} where

  opened : Session n δ t
  opened = session (start n δ t) (start-means n δ t)

  -- Go on for at most `q` transitions.
  continue : Nat → Session n δ t → Session n δ t
  continue q (session σ h) = session (resume q σ) (trans (resume-means q σ) h)

  data Report : Set where
    -- Work is pending. These answers are right, and they are the beginning of the final list.
    waiting : (vs later : List A) → vs ++ later ≡ answers (search n δ t) → Report
    -- The run is over, and a path was left out for want of fuel.
    partial : (vs : List A) → outcome vs cut ≡ search n δ t → Report
    -- The run is over, and these are all.
    every   : (vs : List A) → outcome vs exhausted ≡ search n δ t → ({v : A} → v ∈ vs ≅ Derivation δ t v) → Report

  report : Session n δ t → Report
  report (session (state vs s (i ∷ k)) h) =
    waiting (onto vs []) (answers (rest (i ∷ k))) (trans (prefix (state vs s (i ∷ k))) (cong answers h))
  report (session (state vs cut [])       h) = partial (onto vs []) h
  report (session (state vs exhausted []) h) = every (onto vs []) h (λ {v} → all h)
    where
    all : {o : Outcome A} {v : A} → o ≡ search n δ t → {e : Exhausted (status o)} → v ∈ answers o ≅ Derivation δ t v
    all refl {e} = exact n δ t e

  -- In each case an answer has its derivation.
  reported-answers : Report → List A
  reported-answers (waiting vs _ _) = vs
  reported-answers (partial vs _)   = vs
  reported-answers (every vs _ _)   = vs

  derivation : (r : Report) {v : A} → v ∈ reported-answers r → Derivation δ t v
  derivation (waiting vs later h) {v} x = sound n δ t (subst (v ∈_) h (∈-++ˡ vs x))
  derivation (partial vs h)       {v} x = sound n δ t (subst (λ o → v ∈ answers o) h x)
  derivation (every vs h b)           x = to b x

  -- What the empty list means in each case.
  Absence-by : Report → Set
  Absence-by (every [] _ _) = (v : A) → Derivation δ t v → ⊥
  Absence-by _              = ⊤

  absence-by : (r : Report) → Absence-by r
  absence-by (waiting _ _ _)     = tt
  absence-by (partial _ _)       = tt
  absence-by (every [] _ b)      = λ v d → from b d
  absence-by (every (_ ∷ _) _ _) = tt
