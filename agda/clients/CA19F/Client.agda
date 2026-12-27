{-# OPTIONS --safe --cubical-compatible #-}

-- What the user of a package runs. The names and types are those of CA19F.Package, and so
-- are the values (CA19F.ClientRight). Behind them is CA23Q's route: one search, indexed
-- keys, and one test for all skipped subtrees.
--
-- CA19F.Package keeps its own functions, because the steps from CA20F to CA23Q are built
-- on them, and their theorems speak of them.
--
-- CA19F.Improved has the same names and types. It tells the status more often.
module CA19F.Client where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Prune using (Told)
open import CA19F.Package public hiding (quick; whole; ask-quick; ask)
import CA24P.Package as Copy

module _ (k m : Nat) where

  quick : Route → Tree (Nat × Nat) → List (Nat × Nat) × Told
  quick = Copy.quick k m Copy.same-keys

  whole : Route → Tree (Nat × Nat) → Outcome (Nat × Nat)
  whole = Copy.whole k m Copy.same-keys

  module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

    ask-quick : List (Nat × Nat) × Told
    ask-quick = quick (route o s γ) (tree o s γ)

    ask : Outcome (Nat × Nat)
    ask = whole (route o s γ) (tree o s γ)
