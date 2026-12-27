{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27I, the part that runs: an opening of CA25T whose whole output is bounded. `room` is how
-- many symbols may still be sent. All counts: the replies as they are written (`wire`), the
-- notices, and the text to store at the end.
--
-- The room for that text is never given away. A command is only taken if a notice would fit beside
-- it, and a reply is only sent if it does, beside the text of the position after it. If a
-- reply doesn't fit, the notice is sent in its place (`withheld`), and then
--
--   after a page   the search is the one from before it. No answer was seen, and none is
--                  passed: the page can be asked for again, or a smaller one;
--   otherwise      the search goes on. Its work was made and stays charged, and it has no answers.
--
-- If not even a notice fits, the command isn't taken (`shut`), and the text is all that comes.
-- The credit for replays is CA25T's, and isn't touched by any of this.
--
-- `confirmed` says that the search has been ready. Then its number is one of the search, and stays so
-- during a later replay, also if that is never finished. So the text can be sent at any time.
-- Before that the caller's own text still stands, and nothing is sent.
module CA27I.Bounded where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_; _<_)
open import CA11F.Machine using (length)
open import CA22B.Text using (Symbol)
open import CA11J.RoundsStores using (Keeping)
open import CA23D.Limited using (Event; work; page; move-to; Client; client; Standing; replaying; ready; refused)
open import CA24A.Declining using (Seen)
open import CA24O.Opening as O using (Funded; _from-first_; open-funded)
open import CA25T.Opening as T using (_charging_and_)
open import Saved.Header using (First; Refusal; save)
open import Saved.Opening using (Queries; owner-of)

module _ (Q : Queries) where
  open Queries Q

  -- The number and the first limit, written as Saved writes them.
  position : {q : Query} → Funded Q q → List Symbol
  position {q} (client T _ _ from-first first) = save (owner-of Q q) first T

  is-ready : {q : Query} → Funded Q q → Bool
  is-ready (client _ _ (ready _ _)       from-first _) = true
  is-ready (client _ _ (replaying _ _ _) from-first _) = false
  is-ready (client _ _ refused           from-first _) = false

  either : Bool → Bool → Bool
  either true  _ = true
  either false b = b

  infixl 19 _with-room_confirmed_
  data Bounded (q : Query) : Set where
    _with-room_confirmed_ : Funded Q q → (room : Nat) → (seen-ready : Bool) → Bounded q

  -- To look at this is to look at the mark too. If the mark were left for later it would keep
  -- the search that it was read from, and all of the tree that is walked over after it.
  marked : {q : Query} → Funded Q q → (room : Nat) → Bool → Bounded q
  marked r R true  = r with-room R confirmed true
  marked r R false = r with-room R confirmed false

  data Opened (q : Query) : Set where
    refused : Refusal → Opened q
    no-room : (needed : Nat) → Opened q        -- not even for the text that was given
    opened  : Bounded q → Opened q

  if-fits : {q : Query} → (short : Bool) → (room : Nat) → Funded Q q → Opened q
  if-fits true  R r = no-room (length (position r))
  if-fits false R r = opened (marked r R (is-ready r))

  bounded : {q : Query} → (room : Nat) → O.Opened Q q → Opened q
  bounded R (O.refused why) = refused why
  bounded R (O.opened r)    = if-fits (R < length (position r)) R r

  open-bounded : (credit room limit : Nat) → First → (q : Query) → Keeping → List Symbol → Opened q
  open-bounded C R limit w q h text = bounded R (open-funded Q C limit w q h text)

  data Reply : Set where
    given    : Seen Answer → Reply
    withheld : Reply

  -- The search to come back to when the reply is withheld, if there is one, or else the one after
  -- the event.
  behind : {q : Query} → Maybe (Funded Q q) → (after : Funded Q q) → Funded Q q
  behind (just r) r′ = r
  behind nothing  r′ = r′

  module Sending (wire : Seen Answer → List Symbol) (notice : List Symbol) where

    -- No record, for the reason given at CA23D.Limited.Step.
    data Sent (q : Query) : Set where
      shut           : Bounded q → Sent q       -- as it was
      _charging_and_ : Reply → Nat → Bounded q → Sent q

    written : Reply → List Symbol
    written (given o) = wire o
    written withheld  = notice

    settle : {q : Query} → (short : Bool) → Maybe (Funded Q q) → (room : Nat) → Bool → Seen Answer → Nat → (after : Funded Q q) → Sent q
    settle false m R k o n r′ = given o charging n and marked r′ (R - length (wire o)) (either k (is-ready r′))
    settle true  m R k o n r′ = withheld charging n and marked (behind m r′) (R - length notice) (either k (is-ready (behind m r′)))

    taken : {q : Query} → Maybe (Funded Q q) → (room : Nat) → Bool → T.Handled Q q → Sent q
    taken m R k (o charging n and r′) = settle (R < length (wire o) + length (position r′)) m R k o n r′

    -- Only for a page is the search before it kept. One clause for each event, so that a compiled
    -- replay doesn't hold the search that it is to replace, and with it all of the tree that it
    -- walks over: a test on the event as an argument of `taken` was moved behind the replay.
    unless : {q : Query} → (closed : Bool) → Event → Funded Q q → (room : Nat) → Bool → Sent q
    unless true  e             r R k = shut (r with-room R confirmed k)
    unless false e@(page _)    r R k = taken (just r) R k (T.handle Q e r)
    unless false e@(work _)    r R k = taken nothing  R k (T.handle Q e r)
    unless false e@(move-to _) r R k = taken nothing  R k (T.handle Q e r)

    handle : {q : Query} → Event → Bounded q → Sent q
    handle e (r with-room R confirmed k) = unless (R < length notice + length (position r)) e r R k

    -- The text to store.
    last-text : {q : Query} → Bounded q → List Symbol
    last-text (r with-room _ confirmed true)  = position r
    last-text (r with-room _ confirmed false) = []

    -- What is replied to each event, as soon as it is there, and what is charged.
    see      : {q : Query} → List Event → Bounded q → List (Reply × Nat)
    see-then : {q : Query} → List Event → Sent q → List (Reply × Nat)
    see []       b = []
    see (e ∷ es) b = see-then es (handle e b)
    see-then es (shut _)             = []
    see-then es (o charging n and b) = (o , n) ∷ see es b

    -- All that is sent, symbol for symbol. The last is the text.
    output      : {q : Query} → List Event → Bounded q → List Symbol
    output-then : {q : Query} → List Event → Sent q → List Symbol
    output []       b = last-text b
    output (e ∷ es) b = output-then es (handle e b)
    output-then es (shut b)             = last-text b
    output-then es (o charging n and b) = written o ++ output es b
