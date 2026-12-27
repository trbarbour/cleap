{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29K, the part that runs: CA27Q's desk, which many saved searches share, with a bound on
-- all that it sends (CA28R has one for a single search). `room` is how many symbols may still be
-- sent. All counts: replies, notices, and what is said of each search at the end.
--
-- When the commands or the room run out, every open search still gets its last frame: the text at its
-- number, or that the number is wrong. The room for these is owed, and nobody else can use it.
-- It isn't stored. It is what the open searches need at their numbers, which grow. So
--
--   a command   is only taken if a notice fits beside what is owed. If not, no command could be
--               answered any more, so all open searches get their last frames now (`out-of-room`);
--   a reply     is only sent if it fits beside what is owed after the command. If not, the notice
--               is sent in its place (`withheld`). Then a page or an opening hasn't taken place: no
--               number has changed, and no name was given. Anything else has taken place.
--               Whatever was tried is charged, also the new transitions of the page, and
--               the symbols read for the opening.
--
-- The desk always reserves replays (CA26Q). Without that some last frames would only say that a
-- number wasn't reached.
module CA29K.Room where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_; _<_)
open import CA11F.Machine using (length)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (work; page; move-to)
open import CA25I.Desk using (Held; held; Command; open-text; tell; text-of; close)
import CA26Q.Desk as D
open D using (reserving)
open import CA27Q.Shared as S using (its-text; wrong-number; seen_replaying_adding_reading_leaving_; _with-pages_)
open import Saved.Header using (save)
open import Saved.Opening using (Queries; owner-of)

larger : Nat → Nat → Nat
larger a b = by (a < b)
  where
  by : Bool → Nat
  by true  = b
  by false = a

module _ (Q : Queries) where
  open Queries Q

  data Shows : Set where
    passed      : S.Seen Q → Shows      -- CA27Q's words
    withheld    : Shows
    out-of-room : Shows                 -- no command is taken after it, and the last frames follow

  infixl 18 _with-room_
  data Desk : Set where
    _with-room_ : S.Desk Q → (room : Nat) → Desk

  -- What is shown, the transitions made again, the new ones that were tried, the symbols read.
  Line : Set
  Line = Shows × (Nat × (Nat × Nat))

  data Caller : Set where
    done : Caller
    ask  : Command Q → (Shows → Caller) → Caller

  says : List (Command Q) → Caller
  says []       = done
  says (c ∷ cs) = ask c λ _ → says cs

  table-of : S.Desk Q → D.Table Q
  table-of (D.desk _ _ _ _ hs with-pages _) = hs

  -- The desk from before a command, which pays for what was tried.
  charged : S.Desk Q → (new symbols : Nat) → S.Desk Q
  charged (D.desk C I S N hs with-pages P) a i = D.desk C (I - i) S N hs with-pages (P - a)

  -- How the words of the desk are written, the notice, and the word for `out-of-room`.
  module Sending (wire : S.Seen Q → List Symbol) (notice full : List Symbol) where
    open S.Serving Q reserving using () renaming (serve-one to serve-inner; at-the-cap to settle-all)

    written : Shows → List Symbol
    written (passed o)  = wire o
    written withheld    = notice
    written out-of-room = full

    sent : List Line → List Symbol
    sent []             = []
    sent ((o , _) ∷ ls) = written o ++ sent ls

    -- For the line that announces the last frames.
    for-end : Nat
    for-end = larger (length (wire (S.passed D.out-of-commands))) (length full)

    -- For the last frame of a search. Which it will be isn't known before its replay.
    for-one : Nat → Held Q → Nat
    for-one n (held q first T _) = larger (length (wire (S.at-the-end n (its-text (save (owner-of Q q) first T))))) (length (wire (S.at-the-end n wrong-number)))

    owed : D.Table Q → Nat
    owed []             = for-end
    owed ((n , x) ∷ hs) = for-one n x + owed hs

    data Served : Set where
      shut : S.Desk Q → Served             -- the command wasn't taken
      _again_new_reading_then_ : Shows → (replayed attempted symbols : Nat) → Desk → Served

    -- `short`: the reply doesn't fit. The desk to come back to is there for pages and openings.
    settle : (short : Bool) → Maybe (S.Desk Q) → (room : Nat) → S.Served Q → Served
    settle false old        R (seen o replaying n adding a reading i leaving d) = passed o again n new a reading i then (d with-room (R - length (wire o)))
    settle true  (just d′) R (seen o replaying n adding a reading i leaving d) = withheld again n new a reading i then (charged d′ a i with-room (R - length notice))
    settle true  nothing    R (seen o replaying n adding a reading i leaving d) = withheld again n new a reading i then (d with-room (R - length notice))

    taken : Maybe (S.Desk Q) → (room : Nat) → S.Served Q → Served
    taken old R s@(seen o replaying _ adding _ reading _ leaving d) = settle (R < length (wire o) + owed (table-of d)) old R s

    -- One clause for each command, so that a replay doesn't hold the search that it replaces
    -- (CA27I.Bounded).
    unless : (closed : Bool) → Command Q → S.Desk Q → (room : Nat) → Served
    unless true  c                        d R = shut d
    unless false c@(tell _ (page _))      d R = taken (just d) R (serve-inner c d)
    unless false c@(tell _ (work _))      d R = taken nothing  R (serve-inner c d)
    unless false c@(tell _ (move-to _))   d R = taken nothing  R (serve-inner c d)
    unless false c@(open-text _ _ _ _ _)  d R = taken (just d) R (serve-inner c d)
    unless false c@(text-of _)            d R = taken nothing  R (serve-inner c d)
    unless false c@(close _)              d R = taken nothing  R (serve-inner c d)

    serve-one : Command Q → Desk → Served
    serve-one c (d with-room R) = unless (R < length notice + owed (table-of d)) c d R

    as-lines : List (S.Line Q) → List Line
    as-lines []              = []
    as-lines ((o , ns) ∷ ls) = (passed o , ns) ∷ as-lines ls

    -- The last frames, after a word that says why. Each replay is paid from its reservation.
    closing : Shows → S.Desk Q → List Line
    closing why (D.desk C _ _ _ hs with-pages _) = (why , (0 , (0 , 0))) ∷ as-lines (settle-all C hs)

    -- As at CA27Q, whoever says that all is done gets no last frames.
    serve      : (commands : Nat) → Caller → Desk → List Line
    serve-then : (commands : Nat) → (Shows → Caller) → Served → List Line
    serve m       done      d              = []
    serve zero    (ask _ _) (d with-room _) = closing (passed (S.passed D.out-of-commands)) d
    serve (suc m) (ask c k) d              = serve-then m k (serve-one c d)
    serve-then m k (shut d)                          = closing out-of-room d
    serve-then m k (o again n new a reading i then d) = (o , (n , (a , i))) ∷ serve m (k o) d

    -- A desk whose room doesn't hold even the line for the end isn't opened. A notice says so,
    -- and if that doesn't fit either, nothing is sent.
    data Start : Set where
      too-small : (room : Nat) → Start
      started   : Desk → Start

    if-room : (short : Bool) → List Line
    if-room true  = []
    if-room false = (withheld , (0 , (0 , 0))) ∷ []

    start : (credit allowance room input slots : Nat) → Start
    start C P R I S = by (R < for-end)
      where
      by : Bool → Start
      by true  = too-small R
      by false = started (S.opening-desk Q C P I S with-room R)

    all-lines : (commands : Nat) → Caller → Start → List Line
    all-lines m k (too-small R) = if-room (R < length notice)
    all-lines m k (started d)   = serve m k d
