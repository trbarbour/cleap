{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30L, the part that runs: CA29K's desk with two sums that are kept, and not computed for each
-- command from all open searches. `frames` is the room owed for all that is said at the end, and
-- `asides` the replays that are set aside.
--
-- A command changes one search at most. So its part is taken out before the command, and what it needs
-- then is put back in after it:
--
--   a page, a replay, a move   the part of that search is replaced;
--   closing                    it is taken out;
--   opening                    a part is put in, if the search was opened. A text that is refused
--                              changes nothing;
--   a page or an opening that is withheld   both sums are those from before;
--   the text that is asked for, or a name that nobody has   nothing changes.
--
-- So for a command at most two parts are worked out. The table is still searched for the name. Both
-- sums are worked out at once. A sum that waits would hold the table, with an old session in it.
module CA30L.Kept where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_; _<_)
open import CA11F.Machine using (length)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (work; page; move-to)
open import CA25I.Desk using (Held; held; Command; open-text; tell; text-of; close)
import CA26Q.Desk as D
open D using (reserving; aside-for)
open import CA27Q.Shared as S using (seen_replaying_adding_reading_leaving_; _with-pages_)
open import Saved.Opening using (Queries)
open import CA29K.Room as Room using (Shows; passed; withheld; out-of-room; Line; Caller; done; ask; table-of; charged)

data Sums : Set where
  owing : (frames asides : Nat) → Sums

-- Whoever matches on this has both numbers worked out.
at-once : Sums → Sums
at-once (owing zero    zero)    = owing zero zero
at-once (owing zero    (suc a)) = owing zero (suc a)
at-once (owing (suc f) zero)    = owing (suc f) zero
at-once (owing (suc f) (suc a)) = owing (suc f) (suc a)

module _ (Q : Queries) where
  open Queries Q

  infixl 18 _with-room_owing_and_
  data Desk : Set where
    _with-room_owing_and_ : S.Desk Q → (room frames asides : Nat) → Desk

  module Keeping (wire : S.Seen Q → List Symbol) (notice full : List Symbol) where
    module Scan = Room.Sending Q wire notice full
    open S.Serving Q reserving using () renaming (serve-one to serve-inner)

    -- A part, out of the sums and into them.
    less more : Nat → Maybe (Held Q) → Sums → Sums
    less n nothing                w           = w
    less n (just x@(held _ _ _ z)) (owing f a) = owing (f - Scan.for-one n x) (a - aside-for reserving z)
    more n nothing                w           = w
    more n (just x@(held _ _ _ z)) (owing f a) = owing (Scan.for-one n x + f) (aside-for reserving z + a)

    -- The sums without the search that a command is for, and with it again.
    before-it : Command Q → D.Table Q → Sums → Sums
    before-it (tell n _)            hs w = less n (D.at Q n hs) w
    before-it (close n)             hs w = less n (D.at Q n hs) w
    before-it (open-text _ _ _ _ _) hs w = w
    before-it (text-of _)           hs w = w

    after-it : Command Q → S.Seen Q → D.Table Q → Sums → Sums
    after-it (tell n _)            _                     hs w = more n (D.at Q n hs) w
    after-it (close _)             _                     hs w = w
    after-it (open-text _ _ _ _ _) (S.passed (D.opened n _)) hs w = more n (D.at Q n hs) w
    after-it (open-text _ _ _ _ _) _                     hs w = w
    after-it (text-of _)           _                     hs w = w

    data Served : Set where
      shut : S.Desk Q → Served
      _again_new_reading_then_ : Shows Q → (replayed attempted symbols : Nat) → Desk → Served

    -- What there is to come back to, if the command can be withheld.
    data Old : Set where
      nothing-else : Old
      as-before    : S.Desk Q → Sums → Old

    settle : (short : Bool) → Old → (room : Nat) → S.Served Q → Sums → Served
    settle false _                        R (seen o replaying n adding a reading i leaving d) (owing f s) = passed o again n new a reading i then (d with-room (R - length (wire o)) owing f and s)
    settle true  (as-before d′ (owing f s)) R (seen o replaying n adding a reading i leaving d) _           = withheld again n new a reading i then (charged Q d′ a i with-room (R - length notice) owing f and s)
    settle true  nothing-else             R (seen o replaying n adding a reading i leaving d) (owing f s) = withheld again n new a reading i then (d with-room (R - length notice) owing f and s)

    judged : Old → (room : Nat) → S.Served Q → Sums → Served
    judged old R s@(seen o replaying _ adding _ reading _ leaving _) w@(owing f _) = settle (R < length (wire o) + f) old R s w

    taken : Command Q → Old → (room : Nat) → Sums → S.Served Q → Served
    taken c old R w s@(seen o replaying _ adding _ reading _ leaving d) = judged old R s (at-once (after-it c o (table-of Q d) w))

    -- The sums without the search are matched before anything is made. As at CA29K, one clause for each
    -- command, so that a replay doesn't hold what it replaces.
    begun : Command Q → S.Desk Q → (room : Nat) → (before rest : Sums) → Served
    begun c@(tell _ (page _))     d R w (owing f s) = taken c (as-before d w) R (owing f s) (serve-inner c d)
    begun c@(tell _ (work _))     d R w (owing f s) = taken c nothing-else R (owing f s) (serve-inner c d)
    begun c@(tell _ (move-to _))  d R w (owing f s) = taken c nothing-else R (owing f s) (serve-inner c d)
    begun c@(open-text _ _ _ _ _) d R w (owing f s) = taken c (as-before d w) R (owing f s) (serve-inner c d)
    begun c@(text-of _)           d R w (owing f s) = taken c nothing-else R (owing f s) (serve-inner c d)
    begun c@(close _)             d R w (owing f s) = taken c nothing-else R (owing f s) (serve-inner c d)

    unless : (closed : Bool) → Command Q → S.Desk Q → (room : Nat) → Sums → Served
    unless true  c d R w = shut d
    unless false c d R w = begun c d R w (at-once (before-it c (table-of Q d) w))

    serve-one : Command Q → Desk → Served
    serve-one c (d with-room R owing f and s) = unless (R < length notice + f) c d R (owing f s)

    -- As at CA29K, with the same last frames.
    serve      : (commands : Nat) → Caller Q → Desk → List (Line Q)
    serve-then : (commands : Nat) → (Shows Q → Caller Q) → Served → List (Line Q)
    serve m       done      d                          = []
    serve zero    (ask _ _) (d with-room _ owing _ and _) = Scan.closing (passed (S.passed D.out-of-commands)) d
    serve (suc m) (ask c k) d                          = serve-then m k (serve-one c d)
    serve-then m k (shut d)                          = Scan.closing out-of-room d
    serve-then m k (o again n new a reading i then d) = (o , (n , (a , i))) ∷ serve m (k o) d

    data Start : Set where
      too-small : (room : Nat) → Start
      started   : Desk → Start

    -- No search is open yet.
    start : (credit allowance room input slots : Nat) → Start
    start C P R I S = by (R < Scan.for-end)
      where
      by : Bool → Start
      by true  = too-small R
      by false = started (S.opening-desk Q C P I S with-room R owing Scan.for-end and 0)

    all-lines : (commands : Nat) → Caller Q → Start → List (Line Q)
    all-lines m k (too-small R) = Scan.if-room (R < length notice)
    all-lines m k (started d)   = serve m k d

    -- The sums after each command, for a comparison from outside.
    sums-of : Desk → Sums
    sums-of (_ with-room _ owing f and s) = owing f s

    -- And at the end: when the first word is out, and after each last frame.
    delivering : Sums → D.Table Q → List Sums
    delivering w []             = w ∷ []
    delivering w ((n , x) ∷ hs) = w ∷ delivering (at-once (less n (just x) w)) hs

    at-end : Desk → List Sums
    at-end (d with-room _ owing f and s) = delivering (owing (f - Scan.for-end) s) (table-of Q d)

    books      : (commands : Nat) → Caller Q → Desk → List Sums
    books-then : (commands : Nat) → (Shows Q → Caller Q) → Desk → Served → List Sums
    books m       done      d = []
    books zero    (ask _ _) d = at-end d
    books (suc m) (ask c k) d = books-then m k d (serve-one c d)
    books-then m k d (shut _)                          = at-end d
    books-then m k d (o again _ new _ reading _ then d′) = sums-of d′ ∷ books m (k o) d′
