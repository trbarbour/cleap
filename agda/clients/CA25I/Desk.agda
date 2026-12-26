{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25I, the part that runs: a desk where stored searches are opened, any number of
-- them, one after another or side by side. It has two allowances for all of them together:
--
--   credit   the transitions that all replays may make (CA23D charges them)
--   input    the symbols that may be read from all texts
--
-- They belong to the desk, and not to an opening. So a text that is opened again, one that
-- is refused and one that is abandoned are all paid from the same two numbers. Each text
-- has its own limit on its length besides (Saved.Header).
--
-- A desk that was given away twice would be paid twice: Agda has no type that forbids to use
-- a value again. So a caller never gets one. It is a `Caller`, which gives a command and goes
-- on with what it sees, and `serve` alone hands the desk from each command to the next.
module CA25I.Desk where

open import Kics.Base
open import Kics.Runtime using (Tree)
open import Agda.Builtin.Nat using (_-_; _<_)
open import CA11J.RoundsStores using (Keeping)
open import CA21D.Checking using (smaller)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (Client; client; Standing; replaying; ready; refused; Event; Shown; Step; _costing_then_; step; begun)
open import Saved.Header using (First; Refusal; Admitted; refused; admitted; admit; save; within)
open import Saved.Opening using (Queries; owner-of)

private variable
  A : Set

module _ (Q : Queries) where
  open Queries Q

  -- A search that was opened. It has no credit of its own.
  data Held : Set where
    held : (q : Query) (first number : Nat) → Standing Answer → Held

  data Command : Set where
    open-text : (limit : Nat) → First → Query → Keeping → List Symbol → Command
    tell      : (place : Nat) → Event → Command
    text-of   : (place : Nat) → Command
    close     : (place : Nat) → Command

  data Seen : Set where
    refused      : Refusal → Seen                  -- the text, by Saved
    out-of-input : Seen                            -- the text is longer than what may still be read
    opened       : (place number : Nat) → Seen
    told         : Shown Answer → Seen             -- CA23D's four verdicts, and pages
    its-text     : List Symbol → Seen
    no-text      : Seen                            -- its number isn't reached
    closed       : Seen
    nobody       : Seen                            -- nothing is open at that place

  -- The places keep their numbers when others are closed.
  data Desk : Set where
    desk : (credit input : Nat) → List (Maybe Held) → Desk

  -- What is seen, the transitions charged, the symbols charged, and the desk afterwards. No
  -- record, for the reason given at CA23D.Limited.Step.
  data Served : Set where
    seen_replaying_reading_leaving_ : Seen → Nat → Nat → Desk → Served

  at : Nat → List (Maybe A) → Maybe A
  at _       []       = nothing
  at zero    (x ∷ xs) = x
  at (suc n) (x ∷ xs) = at n xs

  -- The place itself, with those before it (the nearest first) and those after it. While the search
  -- at a place works, the desk must not hold on to its old session: that one keeps the beginning
  -- of the search, and so all that is made of it. When it did, a replay had 165 MB of live
  -- data, and now it has less than one (REPORT-CA25I, section 6).
  data Found : Set where
    nowhere : Found
    found   : (before : List (Maybe Held)) → Held → (behind : List (Maybe Held)) → Found

  look-up : (before : List (Maybe Held)) → Nat → List (Maybe Held) → Found
  look-up before _       []             = nowhere
  look-up before zero    (nothing ∷ hs) = nowhere
  look-up before zero    (just x ∷ hs)  = found before x hs
  look-up before (suc n) (x ∷ hs)       = look-up (x ∷ before) n hs

  back-to : (before hs : List (Maybe Held)) → List (Maybe Held)
  back-to []           hs = hs
  back-to (x ∷ before) hs = back-to before (x ∷ hs)

  count : List A → Nat
  count []       = 0
  count (_ ∷ xs) = suc (count xs)

  -- Why a text that is too long wasn't read: the caller's limit, or the input that is left.
  too-long : (limit input : Nat) → Seen
  too-long limit input = by (input < limit)
    where
    by : Bool → Seen
    by true  = out-of-input
    by false = refused Refusal.too-long

  judged : Query → Keeping → (C I : Nat) → List (Maybe Held) → (symbols : Nat) → Admitted → Served
  judged q h C I hs n (refused why)      = seen refused why replaying 0 reading n leaving desk C (I - n) hs
  judged q h C I hs n (admitted first T) = by (begun tree first q h T C)
    where
    by : Client Answer → Served
    by (client _ _ z) = seen opened (count hs) T replaying 0 reading n leaving desk C (I - n) (hs ++ just (held q first T z) ∷ [])

  answered-by : (before : List (Maybe Held)) (q : Query) (first I : Nat) → List (Maybe Held) → Step Answer → Served
  answered-by before q first I behind (o costing n then client T C z) = seen told o replaying n reading 0 leaving desk C I (back-to before (just (held q first T z) ∷ behind))

  told-at : Event → (C I : Nat) → List (Maybe Held) → Found → Served
  told-at e C I hs nowhere                                  = seen nobody replaying 0 reading 0 leaving desk C I hs
  told-at e C I hs (found before (held q first T z) behind) = answered-by before q first I behind (step tree first q e (client T C z))

  closed-at : (C I : Nat) → List (Maybe Held) → Found → Served
  closed-at C I hs nowhere                 = seen nobody replaying 0 reading 0 leaving desk C I hs
  closed-at C I hs (found before _ behind) = seen closed replaying 0 reading 0 leaving desk C I (back-to before (nothing ∷ behind))

  text-at : Desk → Maybe Held → Served
  text-at d (just (held q first T (ready _ _))) = seen its-text (save (owner-of Q q) first T) replaying 0 reading 0 leaving d
  text-at d (just _)                            = seen no-text replaying 0 reading 0 leaving d
  text-at d nothing                             = seen nobody replaying 0 reading 0 leaving d

  -- At most `most` symbols are read. One more is only looked for.
  opened-by : (most : Nat) (fits : Bool) (limit : Nat) → First → Query → Keeping → List Symbol → (C I : Nat) → List (Maybe Held) → Served
  opened-by most true  limit w q h text C I hs = judged q h C I hs (count text) (admit most w (owner-of Q q) text)
  opened-by most false limit w q h text C I hs = seen too-long limit I replaying 0 reading most leaving desk C (I - most) hs

  serve-one : Command → Desk → Served
  serve-one (open-text limit w q h text) (desk C I hs) = opened-by (smaller limit I) (within (smaller limit I) text) limit w q h text C I hs
  serve-one (tell place e) (desk C I hs)      = told-at e C I hs (look-up [] place hs)
  serve-one (text-of place) d@(desk _ _ hs)   = text-at d (at place hs)
  serve-one (close place) (desk C I hs)       = closed-at C I hs (look-up [] place hs)

  ----------------------------------------------------------------------
  -- Callers

  data Caller : Set where
    done : Caller
    ask  : Command → (Seen → Caller) → Caller

  -- One that has made up its mind.
  says : List Command → Caller
  says []       = done
  says (c ∷ cs) = ask c λ _ → says cs

  Line : Set
  Line = Seen × (Nat × Nat)

  -- What is seen for each command with its two charges, as soon as it is there.
  serve      : Caller → Desk → List Line
  serve-then : (Seen → Caller) → Served → List Line
  serve done      d = []
  serve (ask c k) d = serve-then k (serve-one c d)
  serve-then k (seen o replaying n reading m leaving d) = (o , (n , m)) ∷ serve (k o) d

  opening-desk : (credit input : Nat) → Desk
  opening-desk C I = desk C I []
