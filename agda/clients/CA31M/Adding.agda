{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31M, the part that runs: CA30S's desk, which works out the part of a search a third time before
-- the page of a ready one, for the desk to come back to. Here that part isn't worked out. The search is
-- at T, and at the desk to come back to it has to be replayed. So its last frame is as long as before, and
-- T more is set aside. The sums to come back to are those from before the page, with T added to the replays.
--
-- At most two parts are worked out for any command. All else is CA30S's.
module CA31M.Adding where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (ready; replaying; work; page; move-to) renaming (refused to is-refused)
open import CA25I.Desk using (Held; held; Command; open-text; tell; text-of; close)
import CA26Q.Desk as D
open D using (reserving)
open import CA27Q.Shared as S using (_with-pages_)
open import Saved.Opening using (Queries)
open import CA29K.Room using (Shows; passed; out-of-room; Line; Caller; done; ask; table-of)
open import CA30L.Kept using (Sums; owing; at-once; Desk; _with-room_owing_and_)
open import CA30M.Returning as M using (When-short; keep-it; refuse-it)
open import CA30S.Joined as J using ()

-- T more is set aside.
set-aside-too : Nat → Sums → Sums
set-aside-too T (owing f a) = owing f (T + a)

module Adding (Q : Queries) (σ : When-short) (wire : S.Seen Q → List Symbol) (notice full : List Symbol) where
  open J.Joined Q σ wire notice full public using (module Scan; module Pages; Served; shut; _again_new_reading_then_; as-before; before-it; judged; begun; returning; Start; too-small; started; start; sums-of; at-end)
  open S.Serving Q reserving using () renaming (serve-one to serve-inner)

  -- As at CA30M's desk, with the number that is set aside.
  data Way-back : Set where
    setting-aside_comes-to_ : (number : Nat) → S.Desk Q → Way-back
    not-paid                : (number free : Nat) → Way-back
    no-page                 : Way-back

  from-there : Nat → M.Way-back Q → Way-back
  from-there T (M.comes-to d)    = setting-aside T comes-to d
  from-there T (M.not-paid T′ C) = not-paid T′ C
  from-there T M.no-page         = no-page

  way-at : Nat → S.Desk Q → (free : Nat) → Maybe (Held Q) → Way-back
  way-at n d C (just (held _ _ T (ready h _)))     = if-short (C < T)
    where
    if-short : Bool → Way-back
    if-short true  = not-paid T C
    if-short false = from-there T (Pages.set-aside (serve-inner (tell n (move-to h)) d))
  way-at n d C (just (held _ _ _ (replaying _ _ _))) = no-page
  way-at n d C (just (held _ _ _ is-refused))        = no-page
  way-at n d C nothing                               = no-page

  way-back : Nat → S.Desk Q → Way-back
  way-back n d@(D.desk C _ _ _ hs with-pages _) = way-at n d C (D.at Q n hs)

  page-with : Way-back → When-short → Nat → Request → S.Desk Q → (room : Nat) → (w rest : Sums) → Served
  page-with (setting-aside T comes-to d′) _         n r d R w rest = returning n r d R rest (at-once (set-aside-too T w)) d′
  page-with no-page                       _         n r d R w rest = begun (tell n (page r)) d R w rest
  page-with (not-paid _ _)                keep-it   n r d R w rest = begun (tell n (page r)) d R w rest
  page-with (not-paid T C)                refuse-it n r d R w rest = judged (as-before d w) R (Pages.declined T C d) w

  unless : (closed : Bool) → Command Q → S.Desk Q → (room : Nat) → Sums → Served
  unless true  c                       d R w = shut d
  unless false c@(tell n (page r))     d R w = page-with (way-back n d) σ n r d R w (at-once (before-it c (table-of Q d) w))
  unless false c@(tell _ (work _))     d R w = begun c d R w (at-once (before-it c (table-of Q d) w))
  unless false c@(tell _ (move-to _))  d R w = begun c d R w (at-once (before-it c (table-of Q d) w))
  unless false c@(open-text _ _ _ _ _) d R w = begun c d R w (at-once (before-it c (table-of Q d) w))
  unless false c@(text-of _)           d R w = begun c d R w (at-once (before-it c (table-of Q d) w))
  unless false c@(close _)             d R w = begun c d R w (at-once (before-it c (table-of Q d) w))

  serve-one : Command Q → Desk Q → Served
  serve-one c (d with-room R owing f and s) = unless (R < length notice + f) c d R (owing f s)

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
