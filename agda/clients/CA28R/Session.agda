{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28R, the part that runs: Saved.Funded's opening with three numbers, given once each.
--
--   credit      transitions that are made again, up to the search's number. Saved.Funded's;
--   allowance   new transitions, tried for pages. The rule is CA26H's;
--   room        symbols that are sent, the text to store included. The rule is CA27I's.
--
-- The new case is a page that was made and doesn't fit. A notice is sent in its place, and
--
--   its answers     are not passed: the search and its text are those from before the page;
--   its work        stays charged to the allowance, since it was done;
--   the room        pays for the notice only.
--
-- So a caller can ask for it again, or for less, and none of the three numbers is ever overdrawn.
--
-- This is for one search and one client. Searches that share their numbers aren't treated.
module CA28R.Session where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_; _<_)
open import CA11F.Machine using (length)
open import CA11J.RoundsStores using (Keeping)
open import CA22B.Text using (Symbol)
open import CA26H.Paged as P using (within-pages; clipped; wanted-by)
open import CA27I.Bounded as B using (Bounded; _with-room_confirmed_)
open import Saved.Funded as F using (Event; work; page; move-to; Seen; passed; declined; Funded; _charging_and_)
open import Saved.Header using (First; Refusal)
open import Saved.Opening using (Queries)

-- What an event shows: what Saved.Funded shows, and `out-of-pages` for a page that the allowance
-- ended.
data Shows (A : Set) : Set where
  shown    : P.Seen A → Shows A
  declined : (needed left : Nat) → Shows A

module _ {A : Set} where

  -- P transitions of the allowance were left when the event came.
  named : (P : Nat) → Event → Seen A → Shows A
  named P e (passed o)     = shown (P.judged (clipped P e) (wanted-by e) o)
  named P e (declined T C) = declined T C

  -- The new work of a step, from the number before it.
  tried : (T : Nat) → Seen A → Nat
  tried T (passed o)     = P.gone T o
  tried T (declined _ _) = 0

module _ (Q : Queries) where
  open Queries Q

  -- CA27I's state, with the allowance that is left.
  infixl 18 _with-pages_
  data Session (q : Query) : Set where
    _with-pages_ : Bounded Q q → (allowance : Nat) → Session q

  data Reply : Set where
    given    : Shows Answer → Reply
    withheld : Reply

  -- Why nothing was opened. This is sent too.
  data Closed : Set where
    refused : Refusal → Closed
    no-room : (needed : Nat) → Closed

  data Opened (q : Query) : Set where
    closed : Closed → Opened q
    opened : Session q → Opened q

  with-allowance : {q : Query} → (P : Nat) → B.Opened Q q → Opened q
  with-allowance P (B.refused why) = closed (refused why)
  with-allowance P (B.no-room n)   = closed (no-room n)
  with-allowance P (B.opened b)    = opened (b with-pages P)

  open-session : (credit allowance room limit : Nat) → First → (q : Query) → Keeping → List Symbol → Opened q
  open-session C P R limit w q h text = with-allowance P (B.open-bounded Q C R limit w q h text)

  module Sending (frame : Shows Answer → List Symbol) (notice : List Symbol) where

    -- What is said, the transitions made again, the new ones that were tried, and the session
    -- afterwards. No record, for the reason given at CA23D.Limited.Step.
    data Sent (q : Query) : Set where
      shut             : Session q → Sent q       -- not taken, and nothing has changed
      _again_new_then_ : Reply → (replayed attempted : Nat) → Session q → Sent q

    -- `short`: the reply doesn't fit beside the text for the position after it. The work is
    -- charged either way.
    settle : {q : Query} → (short : Bool) → Maybe (Funded Q q) → (room : Nat) → Bool → (P : Nat) → Shows Answer → (n m : Nat) → (after : Funded Q q) → Sent q
    settle false old R k P o n m r′ = given o again n new m then (B.marked Q r′ (R - length (frame o)) (B.either Q k (B.is-ready Q r′)) with-pages (P - m))
    settle true  old R k P o n m r′ = withheld again n new m then (B.marked Q (B.behind Q old r′) (R - length notice) (B.either Q k (B.is-ready Q (B.behind Q old r′))) with-pages (P - m))

    -- `count` says how many new transitions a reply stands for.
    taken : {q : Query} → (count : Seen Answer → Nat) → Event → Maybe (Funded Q q) → (room : Nat) → Bool → (P : Nat) → F.Handled Q q → Sent q
    taken count e old R k P (o charging n and r′) = settle (R < length (frame (named P e o)) + length (B.position Q r′)) old R k P (named P e o) n (count o) r′

    -- As at CA27I: only for a page is the search from before it kept, and there is one clause for
    -- each event, so that a replay doesn't hold what it replaces.
    unless : {q : Query} → (closed : Bool) → Event → Funded Q q → (room : Nat) → Bool → (P : Nat) → Sent q
    unless true  e             r R k P = shut (r with-room R confirmed k with-pages P)
    unless false e@(page _)    r R k P = taken (tried (P.number-of Q r)) e (just r) R k P (F.handle Q (within-pages P e) r)
    unless false e@(work _)    r R k P = taken (λ _ → 0) e nothing R k P (F.handle Q e r)
    unless false e@(move-to _) r R k P = taken (λ _ → 0) e nothing R k P (F.handle Q e r)

    handle : {q : Query} → Event → Session q → Sent q
    handle e (r with-room R confirmed k with-pages P) = unless (R < length notice + length (B.position Q r)) e r R k P

    last-text : {q : Query} → Session q → List Symbol
    last-text (b with-pages _) = B.Sending.last-text Q (λ _ → []) notice b

    Line : Set
    Line = Reply × (Nat × Nat)

    see      : {q : Query} → List Event → Session q → List Line
    see-then : {q : Query} → List Event → Sent q → List Line
    see []       s = []
    see (e ∷ es) s = see-then es (handle e s)
    see-then es (shut _)                = []
    see-then es (o again n new m then s) = (o , (n , m)) ∷ see es s

    written : Reply → List Symbol
    written (given o) = frame o
    written withheld  = notice

    -- All that is sent, symbol for symbol. The last is the text.
    output      : {q : Query} → List Event → Session q → List Symbol
    output-then : {q : Query} → List Event → Sent q → List Symbol
    output []       s = last-text s
    output (e ∷ es) s = output-then es (handle e s)
    output-then es (shut s)                = last-text s
    output-then es (o again _ new _ then s) = written o ++ output es s

  -- With the opening. A refusal is a reply like the others, and needs room like them. If there is
  -- none, nothing is sent.
  module Whole (frame : Shows Answer → List Symbol) (notice : List Symbol) (closing : Closed → List Symbol) where
    open Sending frame notice

    if-room : (short : Bool) → List Symbol → List Symbol
    if-room true  s = []
    if-room false s = s

    all-output : {q : Query} → (room : Nat) → List Event → Opened q → List Symbol
    all-output R es (closed why) = if-room (R < length (closing why)) (closing why)
    all-output R es (opened s)   = output es s
