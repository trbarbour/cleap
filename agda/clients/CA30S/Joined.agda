{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30S, the part that runs: CA30M's desk, whose large pages don't keep the search from before
-- them, with CA30L's two sums, so that no command scans the open searches.
--
-- What is new is only the page of a search that is ready. Before it is made, the desk to come back to
-- gets sums of its own. They are those after the move that leads there: the same room is owed, and the
-- replay is set aside. If the page isn't sent, the desk goes on with them. All else is CA30L's.
module CA30S.Joined where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (work; page; move-to)
open import CA25I.Desk using (Command; open-text; tell; text-of; close)
import CA26Q.Desk as D
open D using (reserving)
open import CA27Q.Shared as S using ()
open import Saved.Opening using (Queries)
open import CA29K.Room using (Shows; passed; out-of-room; Line; Caller; done; ask; table-of)
open import CA30L.Kept as L using (Sums; owing; at-once; Desk; _with-room_owing_and_)
open import CA30M.Returning as M using (When-short; keep-it; refuse-it; Way-back; comes-to; not-paid; no-page)

module Joined (Q : Queries) (σ : When-short) (wire : S.Seen Q → List Symbol) (notice full : List Symbol) where
  open L.Keeping Q wire notice full public using (module Scan; Served; shut; _again_new_reading_then_; Old; nothing-else; as-before; more; before-it; after-it; settle; judged; taken; begun; Start; too-small; started; start; sums-of; at-end)
  module Pages = M.Returning Q σ wire notice full
  open S.Serving Q reserving using () renaming (serve-one to serve-inner)

  -- The sums of the desk to come back to, from those without the search. They are matched, and so are
  -- worked out, before the page is made.
  returning : Nat → Request → S.Desk Q → (room : Nat) → (rest back : Sums) → S.Desk Q → Served
  returning n r d R rest@(owing _ _) back@(owing _ _) d′ = taken (tell n (page r)) (as-before d′ back) R rest (serve-inner (tell n (page r)) d)

  page-with : Way-back Q → When-short → Nat → Request → S.Desk Q → (room : Nat) → (w rest : Sums) → Served
  page-with (comes-to d′)  _         n r d R w rest = returning n r d R rest (at-once (more n (D.at Q n (table-of Q d′)) rest)) d′
  page-with no-page        _         n r d R w rest = begun (tell n (page r)) d R w rest
  page-with (not-paid _ _) keep-it   n r d R w rest = begun (tell n (page r)) d R w rest
  page-with (not-paid T C) refuse-it n r d R w rest = judged (as-before d w) R (Pages.declined T C d) w

  unless : (closed : Bool) → Command Q → S.Desk Q → (room : Nat) → Sums → Served
  unless true  c                       d R w = shut d
  unless false c@(tell n (page r))     d R w = page-with (Pages.way-back n d) σ n r d R w (at-once (before-it c (table-of Q d) w))
  unless false c@(tell _ (work _))     d R w = begun c d R w (at-once (before-it c (table-of Q d) w))
  unless false c@(tell _ (move-to _))  d R w = begun c d R w (at-once (before-it c (table-of Q d) w))
  unless false c@(open-text _ _ _ _ _) d R w = begun c d R w (at-once (before-it c (table-of Q d) w))
  unless false c@(text-of _)           d R w = begun c d R w (at-once (before-it c (table-of Q d) w))
  unless false c@(close _)             d R w = begun c d R w (at-once (before-it c (table-of Q d) w))

  serve-one : Command Q → Desk Q → Served
  serve-one c (d with-room R owing f and s) = unless (R < length notice + f) c d R (owing f s)

  -- As at both desks, with the same last frames.
  serve      : (commands : Nat) → Caller Q → Desk Q → List (Line Q)
  serve-then : (commands : Nat) → (Shows Q → Caller Q) → Served → List (Line Q)
  serve m       done      d                          = []
  serve zero    (ask _ _) (d with-room _ owing _ and _) = Scan.closing (passed (S.passed D.out-of-commands)) d
  serve (suc m) (ask c k) d                          = serve-then m k (serve-one c d)
  serve-then m k (shut d)                          = Scan.closing out-of-room d
  serve-then m k (o again n new a reading i then d) = (o , (n , (a , i))) ∷ serve m (k o) d

  all-lines : (commands : Nat) → Caller Q → Start → List (Line Q)
  all-lines m k (too-small R) = Scan.if-room (R < length notice)
  all-lines m k (started d)   = serve m k d

  -- The sums after each command and each last frame, as CA30L gives them.
  books      : (commands : Nat) → Caller Q → Desk Q → List Sums
  books-then : (commands : Nat) → (Shows Q → Caller Q) → Desk Q → Served → List Sums
  books m       done      d = []
  books zero    (ask _ _) d = at-end d
  books (suc m) (ask c k) d = books-then m k d (serve-one c d)
  books-then m k d (shut _)                           = at-end d
  books-then m k d (o again _ new _ reading _ then d′) = sums-of d′ ∷ books m (k o) d′
