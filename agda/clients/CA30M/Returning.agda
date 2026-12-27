{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30M, the part that runs: CA29K's desk, whose large pages don't keep the search from before
-- them (CA29L.Page.returning, for one search). If the reply then doesn't fit, the search has to be
-- replayed up to its number. Here others share the credit, so that replay is set aside first, from
-- what is free. What is set aside for other searches isn't free, so no page can use it.
--
--   a page   of a search that is ready at T, with T free: first a desk to come back to is made. It is
--            the one after a move of this search to its own store. T is set aside there, and nothing
--            of the old search is in it. Then the page is made. If its reply fits, all is as at
--            CA29K's desk, and the T are free again. If not, the notice is sent, and the desk to come
--            back to pays for what was tried;
--   with less than T free   either the old search is kept, as at CA29K's desk, or the page is declined
--            before anything is made of it (`When-short`);
--   all else is served as there.
--
-- One replay set aside is enough for both that it may have to pay for. Before it is made it is what
-- the last frame needs. After it the search is ready, and its last frame needs none.
module CA30M.Returning where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_; _<_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (ready; replaying; work; page; move-to) renaming (refused to is-refused)
open import CA24A.Declining as G using ()
open import CA25I.Desk using (Held; held; Command; open-text; tell; text-of; close)
import CA26Q.Desk as D
open D using (reserving)
open import CA27Q.Shared as S using (seen_replaying_adding_reading_leaving_; _with-pages_)
open import Saved.Opening using (Queries)
open import CA29K.Room

data When-short : Set where
  keep-it refuse-it : When-short

module _ (Q : Queries) where
  open Queries Q

  -- What there is to come back to.
  data Way-back : Set where
    comes-to : S.Desk Q → Way-back              -- this desk, which holds nothing of the search
    not-paid : (number free : Nat) → Way-back   -- a replay isn't covered
    no-page  : Way-back                         -- the search isn't ready, or not there

  module Returning (σ : When-short) (wire : S.Seen Q → List Symbol) (notice full : List Symbol) where
    open Sending Q wire notice full public using (Served; shut; _again_new_reading_then_; owed; closing; taken; for-end; Start; too-small; started; start; if-room; sent; written)
    open Sending Q wire notice full using (unless)
    open S.Serving Q reserving using () renaming (serve-one to serve-inner)

    -- All of the desk is made before the page. What waited would hold the old search.
    set-aside : S.Served Q → Way-back
    set-aside (seen _ replaying _ adding _ reading _ leaving (D.desk C I S N hs with-pages P)) = comes-to (D.desk C I S N hs with-pages P)

    way-back : Nat → S.Desk Q → Way-back
    way-back n d@(D.desk C _ _ _ hs with-pages _) = by (D.at Q n hs)
      where
      by : Maybe (Held Q) → Way-back
      by (just (held _ _ T (ready h _))) = if-short (C < T)
        where
        if-short : Bool → Way-back
        if-short true  = not-paid T C
        if-short false = set-aside (serve-inner (tell n (move-to h)) d)
      by (just (held _ _ _ (replaying _ _ _))) = no-page
      by (just (held _ _ _ is-refused))        = no-page
      by nothing                               = no-page

    declined : (number free : Nat) → S.Desk Q → S.Served Q
    declined T C d = seen S.passed (D.told (G.declined T C)) replaying 0 adding 0 reading 0 leaving d

    page-with : Way-back → When-short → Nat → Request → S.Desk Q → (room : Nat) → Served
    page-with (comes-to d′)  _         n r d R = taken (just d′) R (serve-inner (tell n (page r)) d)
    page-with no-page        _         n r d R = taken (just d) R (serve-inner (tell n (page r)) d)
    page-with (not-paid _ _) keep-it   n r d R = taken (just d) R (serve-inner (tell n (page r)) d)
    page-with (not-paid T C) refuse-it n r d R = taken (just d) R (declined T C d)

    unless′ : (closed : Bool) → Command Q → S.Desk Q → (room : Nat) → Served
    unless′ true  c                       d R = shut d
    unless′ false (tell n (page r))       d R = page-with (way-back n d) σ n r d R
    unless′ false c@(tell _ (work _))     d R = unless false c d R
    unless′ false c@(tell _ (move-to _))  d R = unless false c d R
    unless′ false c@(open-text _ _ _ _ _) d R = unless false c d R
    unless′ false c@(text-of _)           d R = unless false c d R
    unless′ false c@(close _)             d R = unless false c d R

    serve-one : Command Q → Desk Q → Served
    serve-one c (d with-room R) = unless′ (R < length notice + owed (table-of Q d)) c d R

    -- As at CA29K, with the same last frames.
    serve      : (commands : Nat) → Caller Q → Desk Q → List (Line Q)
    serve-then : (commands : Nat) → (Shows Q → Caller Q) → Served → List (Line Q)
    serve m       done      d              = []
    serve zero    (ask _ _) (d with-room _) = closing (passed (S.passed D.out-of-commands)) d
    serve (suc m) (ask c k) d              = serve-then m k (serve-one c d)
    serve-then m k (shut d)                          = closing out-of-room d
    serve-then m k (o again n new a reading i then d) = (o , (n , (a , i))) ∷ serve m (k o) d

    all-lines : (commands : Nat) → Caller Q → Start → List (Line Q)
    all-lines m k (too-small R) = if-room (R < length notice)
    all-lines m k (started d)   = serve m k d
