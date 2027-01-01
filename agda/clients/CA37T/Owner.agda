{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37T, one owner of a stored search while the application changes its release. It joins the
-- owner of CA37J and the releases of CA37I. Each command says which release performs it:
--
--   the old release, which knows no envelope. It gets the text only from `hand-over`;
--   a later one, which has a policy.
--
-- A release that doesn't open the text says why, and the owner stays as it was.
--
-- `restart` begins again in another process, from any text of this search and the last number that
-- is on the screen. The number says where the screen ends. The text says which search it is, and in
-- which layout. So it may be older than the screen, or newer.
module CA37T.Owner where

open import Kics.Base
open import CA22B.Text using (Symbol)
open import CA22M.Exact using (calls)
open import CA35I.Whole using (pages; last-number; lines-in; text-in)
open import CA36I.Layouts
open import CA36I.Envelope
open import CA37I.Handing
open import CA37J.Owner using (Held; nothing-yet; holding; Allowance; Command; command; allowed; is-latest)
open import Saved.Header using (First; as-stored; exactly; Admitted; refused; admitted; Owner; admit; save)
open import Saved.Opening using (owner-of)
open import Saved.Replies using (Reply; reply; begin; go-on)

data Release : Set where
  the-old : Release
  later   : Policy → Release

module _ (R : Row-queries) (q : Row-queries.Query R) (first : Nat) (old : Layout) where
  private Q = queries-of R

  -- The layout is that of the rows. The text is as it has to be stored.
  data Done : Set where
    shows      : Layout → Reply Q → Maybe (List Symbol) → Held → Done
    not-opened : Unopened → Done
    not-latest : Done

  next : Held → Reply Q → Maybe (List Symbol) → Held
  next was          r nothing  = was
  next nothing-yet   r (just t) = holding t (last-number 0 (lines-in r))
  next (holding _ n) r (just t) = holding t (last-number n (lines-in r))

  keeping : Held → Layout → Reply Q → Maybe (List Symbol) → Done
  keeping was l r t = shows l r t (next was r t)

  with-envelope : {P : Policy} → Held → Answered P Q → Done
  with-envelope was (unopened why)   = not-opened why
  with-envelope was (written-in l r) = keeping was l r (seal-if l (text-in r))

  without-envelope : Held → Reply Q → Done
  without-envelope was r = keeping was old r (text-in r)

  by-old : Held → Command → Nat → Handed → Done
  by-old was (command h limit a _ rs) n (handed t) = without-envelope was (reply Q (go-on h limit as-stored q t (calls (allowed a n) ++ pages rs)))
  by-old was _                        n (held why) = not-opened why

  if-latest : Bool → Release → Command → (text : List Symbol) → Nat → Done
  if-latest false _         _                          text n = not-latest
  if-latest true  the-old   c                          text n = by-old (holding text n) c n (hand-over old text)
  if-latest true  (later P) (command h limit a _ rs)   text n = with-envelope (holding text n) (answer-in P (go-on h limit as-stored q text (calls (allowed a n) ++ pages rs)))

  perform : Held → Release → Command → Done
  perform nothing-yet     _         (command h limit a (just _) rs) = not-latest
  perform nothing-yet     the-old   (command h limit a nothing  rs) = without-envelope nothing-yet (reply Q (begin h first q (pages rs)))
  perform nothing-yet     (later P) (command h limit a nothing  rs) = with-envelope nothing-yet (answer-in P (begin h first q (pages rs)))
  perform (holding text n) v        c                               = if-latest (is-latest Q q first (Command.believed c) text) v c text n

  held-after : Held → Done → Held
  held-after _   (shows _ _ _ now) = now
  held-after was _                 = was

  ----------------------------------------------------------------------
  -- In another process

  place : Nat → List Symbol
  place n = save (owner-of Q q) first n

  restart : (limit : Nat) → (text : List Symbol) → (shown : Nat) → Maybe Held
  restart limit text shown = by (look text)
    module Restart where
    if-ours : Admitted → List Symbol → Maybe Held
    if-ours (admitted _ _) t = just (holding t shown)
    if-ours (refused _)    _ = nothing
    by : Seen → Maybe Held
    by untagged     = if-ours (admit limit (exactly first) (owner-of Q q) text) (place shown)
    by (sealed l t) = if-ours (admit limit (exactly first) (owner-of Q q) t) (seal l (place shown))
    by _            = nothing
