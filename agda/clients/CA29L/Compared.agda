{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29L, two clients that are wrong, for the small cases and the refused files.
--
--   `hasty`   decides after the first chunk. If the reply so far doesn't fit beside the text for its
--             number, the page is given up. But a later number can have a shorter text, so the whole
--             page may fit;
--   `once`    makes the page twice, and charges the new transitions of one time.
module CA29L.Compared where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA11J.Rounds using (_answers-within_)
open import CA21D.Checking using (smaller)
open import CA22B.Text using (Symbol)
open import CA26H.Paged using (within-pages)
open import CA27I.Bounded using (_with-room_confirmed_)
open import Saved.Funded as F using (Event; page; _charging_and_)
open import Saved.Opening using (Queries)
open import CA28R.Session
open import CA29L.Page

module _ (Q : Queries) (frame : Shows (Queries.Answer Q) → List Symbol) (notice : List Symbol) where
  open Queries Q
  open Sending Q frame notice

  hasty : (chunk : Nat) → {q : Query} → Event → Session Q q → Sent q
  hasty c {q} e@(page (k answers-within n)) s@(r with-room R confirmed _ with-pages P) = by (F.handle Q (within-pages P first-chunk) r)
    where
    first-chunk : Event
    first-chunk = page (k answers-within smaller n (suc c))
    by : F.Handled Q q → Sent q
    by (o charging _ and r′) with is-short Q frame notice R (named P e o) r′
    ... | true  = handle first-chunk s
    ... | false = keeping Q frame notice (in-chunks Q c) e s
  hasty c e s = handle e s

  -- What was measured, in half of the allowance, is taken from it once.
  once : {q : Query} → Event → Session Q q → Sent q
  once {q} e@(page _) s@(_ with-pages P) = by (measuring Q frame notice e s) (handle e (quota P s))
    where
    quota : Nat → Session Q q → Session Q q
    quota P (b with-pages _) = b with-pages half P
    by : Sent q → Sent q → Sent q
    by (given o again n new _ then (b with-pages _)) (_ again _ new m then _) = given o again n new m then (b with-pages (P - m))
    by x _ = x
  once e s = handle e s
