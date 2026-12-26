{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24O, saved searches with a limit on replay. A text is opened by Saved.Opening's own
-- `open-text`, with a credit that the caller chooses. After that all replays together, over
-- all moves, are paid from this one credit (CA23D.Limited). The text says nothing of it and
-- isn't changed.
--
-- Four things that a client could mix up are apart:
--
--   refused r        by the text, before any search (Opened)
--   suspended        the number isn't reached yet, and there is credit to go on
--   out-of-credit    it isn't reached, and there is none. This says nothing of the number
--   no-such-number   the search ended before the number
module CA24O.Opening where

open import Kics.Base
open import CA11J.RoundsStores using (Keeping)
open import CA22B.Text using (Symbol)
open import CA22M.Client using (checking; ready; refused)
open import CA23D.Limited using (Client; client; Standing; replaying; ready; refused; Event; Shown; Step; _costing_then_; step)
open import Saved.Header using (First; Refusal; save)
open import Saved.Opening as S using (Queries; owner-of; open-text; refused; opened; _with-first_)

private variable
  A : Set

-- CA22M's client, and what it may spend. A client that was refused has no number any more.
with-credit : (credit : Nat) → CA22M.Client.Client A → Client A
with-credit C (checking h T r x) = client T C (replaying h r x)
with-credit C (ready h T x)      = client T C (ready h x)
with-credit C refused            = client 0 C refused

module _ (Q : Queries) where
  open Queries Q

  data Funded (q : Query) : Set where
    _from-first_ : Client Answer → (first : Nat) → Funded q

  -- No record, for the reason given at CA23D.Limited.Step.
  data Stepped (q : Query) : Set where
    _costing_and_ : Shown Answer → Nat → Funded q → Stepped q

  data Opened (q : Query) : Set where
    refused : Refusal → Opened q
    opened  : Funded q → Opened q

  fund : {q : Query} → (credit : Nat) → S.Running Q q → Funded q
  fund C (c with-first first) = with-credit C c from-first first

  -- What SAVED says of the text, and its search with the credit.
  funded : {q : Query} → (credit : Nat) → S.Opened Q q → Opened q
  funded C (refused why) = refused why
  funded C (opened r)    = opened (fund C r)

  open-funded : (credit limit : Nat) → First → (q : Query) → Keeping → List Symbol → Opened q
  open-funded C limit w q h text = funded C (open-text Q limit w q h text)

  handle : {q : Query} → Event → Funded q → Stepped q
  handle {q} e (c from-first first) = by (step tree first q e c)
    where
    by : Step Answer → Stepped q
    by (o costing n then c) = o costing n and (c from-first first)

  -- As in Saved.Opening: nothing during a replay or after a refusal. The credit isn't stored.
  text-of : {q : Query} → Funded q → Maybe (List Symbol)
  text-of {q} (client T _ (ready _ _)       from-first first) = just (save (owner-of Q q) first T)
  text-of     (client _ _ (replaying _ _ _) from-first _)     = nothing
  text-of     (client _ _ refused           from-first _)     = nothing
