{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29R, the theorems for the client: for every query, fuel, list of keys and evidence
-- the search from below gives the first loss of CA28B, or says with it that there is none.
module CA29R.Right where

open import Kics.Base
open import Kics.Bag using (trans)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA19F.Program using (Point)
open import CA19F.Client using (Offer; Route; hints-for; plain; route)
import CA19F.Client as Client
open import CA20F.Use using (Evidence; all-draws; priced)
open import CA28B.Limit using (longest-announced; quick-limit; quick-is-enough)
open import CA28B.Right using (known-at; falls; at-zero; stays; once-keys; told; client-loss)
import CA28B.Right as Landed
open import CA28B.Search using (First; Stays; one-answer)
import CA28B.Use as Before
open import CA29R.Search
open import CA29R.Use

private variable
  Δ : Ctx

module _ (c : Keys) (v : Evidence) (m : Nat) where

  -- Nothing changes above either limit.
  bounds : (b : Bound) (t : Nat) (P : Point) → Stays (knows-with m t P (priced v P) (keys c P)) (bound b m t P (keys c P))
  bounds heights   t P = stays m t P v (keys c P) (quick-limit P) (quick-is-enough (keys c P) (once-keys c P) m t P)
  bounds announced t P = stays m t P v (keys c P) (longest-announced (keys c P) m t P) (≤-refl (longest-announced (keys c P) m t P))

  -- The answer is right for every budget.
  doubled-right : (b : Bound) (r : Route) → First (known-at c v m r) (doubled b c v m r)
  doubled-right b plain           = λ k → refl
  doubled-right b (hints-for t P) = double-right _ (falls m t P v (keys c P)) (bound b m t P (keys c P)) (bounds b t P) (at-zero m t P v (keys c P))

  -- So it is the answer of asking one budget after the other, and of halving.
  same-first-loss : (b : Bound) (w : Before.Way) (r : Route) → doubled b c v m r ≡ Before.first-loss w c v m r
  same-first-loss b w r = one-answer (known-at c v m r) _ _ (doubled-right b r) (Landed.loss-right c v m w r)

  no-budget-twice : (b : Bound) (r : Route) → Distinct (budgets b c v m r)
  no-budget-twice b plain           = tt
  no-budget-twice b (hints-for t P) = tried-distinct _ (bound b m t P (keys c P))

  -- Neither budget 0 nor one above the limit
  budgets-within : (b : Bound) (t : Nat) (P : Point) → Each (λ k → (1 ≤ k) × (k ≤ bound b m t P (keys c P))) (budgets b c v m (hints-for t P))
  budgets-within b t P = tried-within _ (bound b m t P (keys c P))

  -- With a loss at j nothing from 2 j on is tried, whichever limit there is.
  only-small : (b : Bound) (r : Route) (j : Nat) → doubled b c v m r ≡ from j → Each (λ k → suc k ≤ (j + j)) (budgets b c v m r)
  only-small b plain           j ()
  only-small b (hints-for t P) j e = tried-small _ (falls m t P v (keys c P)) j (there (doubled-right b (hints-for t P)) e) (bound b m t P (keys c P)) (at-zero m t P v (keys c P))
    where
    there : {a : Loss} → First (known-at c v m (hints-for t P)) a → a ≡ from j → First (known-at c v m (hints-for t P)) (from j)
    there h refl = h

-- The budgets are those of the installed client.
client-doubled : (m : Nat) {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (b : Bound)
               → First (λ k → told (snd (Client.ask-quick k m o s γ))) (doubled b draws all-draws m (route o s γ))
client-doubled m o s γ b = moved (same-first-loss draws all-draws m b Before.one-by-one (route o s γ)) (client-loss m o s γ Before.one-by-one)
  where
  moved : {a z : Loss} {g : Nat → Bool} → a ≡ z → First g z → First g a
  moved refl h = h
