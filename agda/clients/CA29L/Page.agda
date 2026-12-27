{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29L, the part that runs: other ways to make a page of CA28R's session, whose reply is sent
-- as a whole or not at all. CA28R keeps the search from before the page until it knows that the reply
-- fits. That search is the beginning of all that the page walks over, so a large page is
-- kept in memory as a whole.
--
--   `in-chunks`     makes the page by smaller ones. It can stand for the page in any of the others;
--   `returning`     doesn't keep the search. If the reply doesn't fit, it opens a new one at the
--                   same number, which has to be replayed, as after a move;
--   `measuring`     makes the page twice. The first time it is made from a new search, only to see
--                   whether the reply fits. The search itself isn't touched before that is known.
--
-- The last two need as much credit as the number has. `returning` spends it only after a page that
-- didn't fit, and `measuring` for every page. Without it `returning` keeps the search as
-- CA28R does, and `measuring` declines the page.
module CA29L.Page where

open import Kics.Base
open import Kics.Runtime using (Status; cut)
open import Agda.Builtin.Nat using (_-_; _<_; div-helper)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (Keeping)
open import CA21D.Checking using (smaller)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (client; ready; begun)
open import CA24O.Opening using (_from-first_)
open import CA26H.Paged as P using (within-pages)
open import CA27I.Bounded as B using (_with-room_confirmed_)
open import Saved.Funded as F using (Event; work; page; passed; declined; answered; Funded; _charging_and_)
open import Saved.Opening using (Queries)
open import CA28R.Session

-- By the builtin division: an allowance can be a number that no program counts to.
half : Nat → Nat
half n = div-helper 0 1 n 1

private
  onto : {A : Set} → List A → List A → List A
  onto []       ws = ws
  onto (v ∷ vs) ws = onto vs (v ∷ ws)

module _ (Q : Queries) where
  open Queries Q

  -- How a page is made: with its quota already cut down to the allowance.
  Making : Set
  Making = {q : Query} → Event → Funded Q q → F.Handled Q q

  ----------------------------------------------------------------------
  -- By smaller pages

  -- At most n more pages of c + 1 transitions each, with the answers so far, the last first. It ends
  -- as the whole page does: with all answers, all of the quota, or the search.
  chunks    : {q : Query} → (c n k quota : Nat) → List Answer → Funded Q q → F.Handled Q q
  chunks-on : {q : Query} → (c n k quota T : Nat) → List Answer → F.Handled Q q → F.Handled Q q
  chunks c n k quota vs r@(client T _ _ from-first _) = chunks-on c n k quota T vs (F.handle Q (page (k answers-within smaller quota (suc c))) r)
  chunks-on c n k quota T vs (passed (answered ws T′ st) charging m and r) = by n st (k - length ws) (quota - (T′ - T))
    where
    all : List Answer
    all = onto ws vs
    by : Nat → Status → Nat → Nat → F.Handled Q _
    by (suc n) cut (suc k) (suc quota) = chunks c n (suc k) (suc quota) all r
    by _       _   _       _           = passed (answered (onto all []) T′ st) charging m and r
  chunks-on c n k quota T vs h = h

  in-chunks : (size : Nat) → Making
  in-chunks c e@(page (k answers-within quota)) r = chunks c quota k quota [] r
  in-chunks c e                                 r = F.handle Q e r

  module _ (frame : Shows Answer → List Symbol) (notice : List Symbol) where
    open Sending Q frame notice

    is-short : {q : Query} → (room : Nat) → Shows Answer → Funded Q q → Bool
    is-short R o r = R < length (frame o) + length (B.position Q r)

    ----------------------------------------------------------------------
    -- CA28R's way, with the page made as one likes

    keeping : Making → {q : Query} → Event → Session Q q → Sent q
    keeping make {q} e@(page _) s@(r with-room R confirmed k with-pages P) = by (R < length notice + length (B.position Q r))
      where
      by : Bool → Sent q
      by true  = shut s
      by false = taken (tried (P.number-of Q r)) e (just r) R k P (make (within-pages P e) r)
    keeping make e s = handle e s

    ----------------------------------------------------------------------
    -- The search isn't kept, and may have to be replayed

    -- `k` says whether the search was ready before. It is now, so its text can be sent at any time.
    back-at : {q : Query} → Keeping → (T C first R : Nat) → Bool → (P : Nat) → Session Q q
    back-at {q} h T C first R k P = B.marked Q (begun tree first q h T C from-first first) R (B.either Q k true) with-pages P

    returned : {q : Query} → (short : Bool) → Keeping → (T C first R : Nat) → Bool → (P : Nat) → Shows Answer → (n m : Nat) → Funded Q q → Sent q
    returned false h T C first R k P o n m r = given o again n new m then (B.marked Q r (R - length (frame o)) (B.either Q k (B.is-ready Q r)) with-pages (P - m))
    returned true  h T C first R k P o n m r = withheld again n new m then back-at h T C first (R - length notice) k (P - m)

    sent-or-returned : {q : Query} → Event → Keeping → (T C first R : Nat) → Bool → (P : Nat) → F.Handled Q q → Sent q
    sent-or-returned e h T C first R k P (o charging n and r) = returned (is-short R (named P e o) r) h T C first R k P (named P e o) n (tried T o) r

    returning : Making → {q : Query} → Event → Session Q q → Sent q
    returning make {q} e@(page _) s@(r@(client T C (ready h _) from-first first) with-room R confirmed k with-pages P) = by (R < length notice + length (B.position Q r)) (C < T)
      where
      by : (closed dear : Bool) → Sent q
      by true  _     = shut s
      by false true  = keeping make e s
      by false false = sent-or-returned e h T C first R k P (make (within-pages P e) r)
    returning make e s = handle e s

    ----------------------------------------------------------------------
    -- Twice

    -- A page may use half of the allowance, so that there is always enough for the second time.
    -- What the first time shows is only measured.
    measured : {q : Query} → Keeping → (T first : Nat) → Event → F.Handled Q q
    measured {q} h T first e = by (F.handle Q (work T) (begun tree first q h T T from-first first))
      where
      by : F.Handled Q q → F.Handled Q q
      by (_ charging _ and r) = F.handle Q e r

    second : {q : Query} → Event → (T R P first-time : Nat) → F.Handled Q q → Sent q
    second e T R P m (o charging _ and r) = given (named (half P) e o) again T new (m + tried T o) then (B.marked Q r (R - length (frame (named (half P) e o))) true with-pages (P - (m + tried T o)))

    -- `H` is the page made from the search itself. If the reply doesn't fit, it is never looked at,
    -- and a compiled client doesn't make it.
    decided : {q : Query} → Event → (T R P : Nat) → Funded Q q → (H : F.Handled Q q) → (short : Bool) → (first-time : Nat) → Sent q
    decided e T R P r H true  m = withheld again T new m then (r with-room (R - length notice) confirmed true with-pages (P - m))
    decided e T R P r H false m = second e T R P m H

    judge : {q : Query} → Event → (T R P : Nat) → Funded Q q → (H first-time : F.Handled Q q) → Sent q
    judge e T R P r H (o charging _ and r₁) = decided e T R P r H (is-short R (named (half P) e o) r₁) (tried T o)

    twice : {q : Query} → Keeping → Event → (T first R P : Nat) → Funded Q q → Sent q
    twice h e T first R P r = judge e T R P r (F.handle Q (within-pages (half P) e) r) (measured h T first (within-pages (half P) e))

    measuring : {q : Query} → Event → Session Q q → Sent q
    measuring {q} e@(page _) s@(r@(client T C z@(ready h _) from-first first) with-room R confirmed k with-pages P) = by (R < length notice + length (B.position Q r)) (C < T)
      where
      by : (closed dear : Bool) → Sent q
      by true  _     = shut s
      by false true  = taken (λ _ → 0) e (just r) R k P (declined T C charging 0 and r)
      by false false = twice h e T first R P (client T (C - T) z from-first first)
    measuring e s = handle e s
