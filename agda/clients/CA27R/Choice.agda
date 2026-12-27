{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27R, the ordinary product or the limited one, chosen before any record is made. The
-- choice reads the source term and what the caller says of the variables, by CA26M's criterion. It
-- sees no tree, no fuel and no decision. Each product gives what the search gives, so the
-- choice can cost time and memory, and never an answer.
module CA27R.Choice where

open import Kics.Base
open import Kics.Runtime
open import Kics.Types using (Pairᴸ ; pairᴸ ; choiceᴾ ; failᴾ ; observeNat)
open import Kics.Bag using (cong)
open import Meaning.Demand using (Ctx ; Ty ; ∅ ; Exp)
open import CA13A.Agreement using (walk-decodes)
open import CA13A.Stream using (Stream ; done ; walk ; decode)
open import CA13I.Replay using (Trace ; traced)
open import CA20L.Product using (pair)
open import CA26M.Forecast using (Forecast ; shared-first ; shared-only ; unknown ; forecast)
open import CA26M.Order using (Shapes)
open import CA26N.Flow using (in-flow ; flow-decoded)
open import CA26N.Scoped using (module Limited-pairs ; module Limited-traces ; limited-search ; limited-traced)

private variable
  A B : Set

data Product : Set where
  ordinary limited : Product

-- What a caller makes of each forecast
Policy : Set
Policy = Forecast → Product

-- The one to use. Records serve twice only if something can come after the shared draws. What to do
-- where the criterion doesn't know is up to the caller.
where-it-pays : Product → Policy
where-it-pays p shared-first = limited
where-it-pays p shared-only  = ordinary
where-it-pays p unknown      = p

------------------------------------------------------------------------
-- The products, with room for `l` entries in each record

pairs : Product → (l n : Nat) → Decisions → Tree A → Tree B → Outcome (A × B)
pairs ordinary l n δ t u = search n δ (pair t u)
pairs limited  l n δ t u = Limited-pairs.in-scope l n δ t u

with-states : Product → (l n : Nat) → Decisions → Tree A → Tree B → Outcome (Trace (A × B))
with-states ordinary l n δ t u = traced n δ (pair t u)
with-states limited  l n δ t u = Limited-traces.in-scope l n δ t u

in-turn : Product → (l n : Nat) → Decisions → Tree A → Tree B → Stream (A × B)
in-turn ordinary l n δ t u = walk n δ (pair t u) exhausted done
in-turn limited  l n δ t u = in-flow l n δ t u

-- The entries that are made, those of abandoned records too
entries : Product → (l n : Nat) → Decisions → Tree A → Tree B → Nat
entries ordinary l n δ t u = 0
entries limited  l n δ t u = Limited-pairs.in-scope-cost l n δ t u

module _ (p : Product) (l n : Nat) (δ : Decisions) (t : Tree A) (u : Tree B) where

  pairs-search : pairs p l n δ t u ≡ search n δ (pair t u)
  pairs-search = by p
    where
    by : (p : Product) → pairs p l n δ t u ≡ search n δ (pair t u)
    by ordinary = refl
    by limited  = limited-search l t u n δ

  states-search : with-states p l n δ t u ≡ traced n δ (pair t u)
  states-search = by p
    where
    by : (p : Product) → with-states p l n δ t u ≡ traced n δ (pair t u)
    by ordinary = refl
    by limited  = limited-traced l t u n δ

  in-turn-search : decode (in-turn p l n δ t u) ≡ search n δ (pair t u)
  in-turn-search = by p
    where
    by : (p : Product) → decode (in-turn p l n δ t u) ≡ search n δ (pair t u)
    by ordinary = walk-decodes n δ (pair t u)
    by limited  = flow-decoded l t u n δ

------------------------------------------------------------------------
-- For a program: its term `e`, what is said of the variables, and the pair that it gives

fields : Pairᴸ → Tree Nat × Tree Nat
fields (pairᴸ a b)     = observeNat a , observeNat b
fields (choiceᴾ i l r) = fail , fail
fields failᴾ           = fail , fail

whole : Pairᴸ → Tree (Nat × Nat)
whole v = pair (fst (fields v)) (snd (fields v))

module Chosen (policy : Policy) {Γ : Ctx} {τ : Ty} (e : Exp Γ τ) (ss : Shapes ∅ Γ) where

  choice-made : Product
  choice-made = policy (forecast e ss)

  chosen-pairs : (l n : Nat) → Decisions → Pairᴸ → Outcome (Nat × Nat)
  chosen-pairs l n δ v = pairs choice-made l n δ (fst (fields v)) (snd (fields v))

  chosen-states : (l n : Nat) → Decisions → Pairᴸ → Outcome (Trace (Nat × Nat))
  chosen-states l n δ v = with-states choice-made l n δ (fst (fields v)) (snd (fields v))

  chosen-in-turn : (l n : Nat) → Decisions → Pairᴸ → Stream (Nat × Nat)
  chosen-in-turn l n δ v = in-turn choice-made l n δ (fst (fields v)) (snd (fields v))

  -- Ordered answers and status, and with them each pair's decisions and spare fuel. No premise: the term
  -- needn't be the program's, and the caller may say anything of the variables.
  module _ (l n : Nat) (δ : Decisions) (v : Pairᴸ) where
    chosen-search : chosen-pairs l n δ v ≡ search n δ (whole v)
    chosen-search = pairs-search choice-made l n δ (fst (fields v)) (snd (fields v))

    chosen-traced : chosen-states l n δ v ≡ traced n δ (whole v)
    chosen-traced = states-search choice-made l n δ (fst (fields v)) (snd (fields v))

    chosen-decoded : decode (chosen-in-turn l n δ v) ≡ search n δ (whole v)
    chosen-decoded = in-turn-search choice-made l n δ (fst (fields v)) (snd (fields v))
