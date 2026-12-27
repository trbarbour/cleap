{-# OPTIONS --safe --cubical-compatible #-}

-- CA19F.Client with the improved key list. The names and types are the same, so a user
-- changes to it by the import. It stands beside CA19F.Client, which stays the default.
--
--   ask-quick k m o s γ   the same answers, and every status that CA19F.Client tells. It can
--                         tell more: a draw that the sum doesn't read needs no fuel here
--   ask k m o s γ         the same outcome, without a second search if the status is known
--
-- The solver gets the keys of the numbers in the sum, behind the first key of all draws, and
-- the status is judged by the sum's keys. Without that first key a status could get lost
-- (steps CA25A and CA26B). What is proved of this is in CA19F.ImprovedRight.
module CA19F.Improved where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Prune using (Told)
open import CA19F.Package public hiding (quick; whole; ask-quick; ask)
open import CA20F.Use using (the-sum's)
open import CA24P.Package using (without-reason; both-indexes)
open import CA27O.Use using (by-index; quick-from; whole-from)

private
  -- Only application in a proof. The compiled program makes the argument once (CA20H).
  once : {A B : Set} → (A → B) → A → B
  once f x = f x

module _ (k m : Nat) where

  -- The verdict has a reason if it isn't known. With this evidence it is always the fuel, so
  -- the user doesn't get it.
  quick : Route → Tree (Nat × Nat) → List (Nat × Nat) × Told
  quick r T = once without-reason (quick-from k m by-index both-indexes the-sum's r T)

  whole : Route → Tree (Nat × Nat) → Outcome (Nat × Nat)
  whole = whole-from k m by-index both-indexes the-sum's

  module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

    ask-quick : List (Nat × Nat) × Told
    ask-quick = quick (route o s γ) (tree o s γ)

    ask : Outcome (Nat × Nat)
    ask = whole (route o s γ) (tree o s γ)
