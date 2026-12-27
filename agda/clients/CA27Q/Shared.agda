{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27Q, the part that runs: CA26Q's desk, where replays are paid from one credit and may have
-- a part of it set aside, with one more allowance, which all open searches share: for the new
-- transitions of their pages (CA26H, for one search). Neither pays for the other.
--
-- The desk itself is CA26Q's, unchanged. A page is asked of it with its own quota or with what is
-- left of the allowance, whichever is smaller, and all other commands as they are.
--
-- The commands are limited too, and here lies the difficulty. The last one can be a page, a move
-- or an opening, and then none is left to ask for the text, or to come back to the number. So
-- the end of the commands has an answer of its own: each search that is open is settled, with
-- one line for each. What is missing is replayed, from what was set aside for just that, and
-- its text is given. No command has to be kept back, and the caller doesn't have to count them.
module CA27Q.Shared where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_; _<_)
open import CA11J.Rounds using (Request; _answers-within_)
open import CA21D.Checking using (smaller)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (Client; client; Standing; replaying; ready; refused; work; page; move-to)
open import CA24A.Declining as G using (Guarded; _charging_leaving_)
open import CA25I.Desk using (Held; held; Command; open-text; tell; text-of; close)
open import CA25J.Frugal using (safely)
open import CA26H.Paged as H using (gone; clipped)
import CA26Q.Desk as D
open D using (Policy; funded)
open import Saved.Header using (save)
open import Saved.Opening using (Queries; owner-of)

-- A page may make so many transitions when P are left for all.
cut-to : (P : Nat) → Request → Request
cut-to P (k answers-within q) = k answers-within smaller q P

module _ (Q : Queries) where
  open Queries Q

  -- How a search was left when there were no more commands.
  data Last : Set where
    its-text     : List Symbol → Last       -- it is at its number
    wrong-number : Last                     -- it was over before the number of its text
    unpaid       : (missing : Nat) → Last   -- not with a reservation

  data Seen : Set where
    passed       : D.Seen Q → Seen
    out-of-pages : List Answer → (number : Nat) → Seen      -- as in CA26H: not all that was asked for
    at-the-end   : (name : Nat) → Last → Seen

  infixl 19 _with-pages_
  data Desk : Set where
    _with-pages_ : D.Desk Q → (allowance : Nat) → Desk

  -- What is seen, the transitions made again, the new ones, and the symbols read.
  data Served : Set where
    seen_replaying_adding_reading_leaving_ : Seen → (again new symbols : Nat) → Desk → Served

  Line : Set
  Line = Seen × (Nat × (Nat × Nat))

  number-in : Maybe (Held Q) → Nat
  number-in (just (held _ _ T _)) = T
  number-in nothing               = 0

  number-at : Nat → D.Desk Q → Nat
  number-at n (D.desk _ _ _ _ hs) = number-in (D.at Q n hs)

  called : H.Seen Answer → Seen
  called (H.passed o)          = passed (D.told (G.passed o))
  called (H.out-of-pages vs T) = out-of-pages vs T

  -- The answer to a page. All but the search's own words is passed on.
  judged : (P : Nat) → Request → D.Seen Q → Seen
  judged P r@(k answers-within _) (D.told (G.passed o)) = called (H.judged (clipped P (page r)) k o)
  judged P r o = passed o

  -- The new work: how far the number went.
  added : (before : Nat) → D.Seen Q → Nat
  added T (D.told (G.passed o)) = gone T o
  added T _                     = 0

  settle : (P T : Nat) → Request → D.Served Q → Served
  settle P T r (D.seen o replaying n reading i leaving d) = seen judged P r o replaying n adding added T o reading i leaving (d with-pages (P - added T o))

  pass : (P : Nat) → D.Served Q → Served
  pass P (D.seen o replaying n reading i leaving d) = seen passed o replaying n adding 0 reading i leaving (d with-pages P)

  module Serving (ρ : Policy) where
    open D.Serving Q ρ using () renaming (serve-one to serve-inner)

    -- The number is looked at before the page is made. If it waited, it would hold the table, and
    -- so the old session, while the page goes on.
    page-for : Nat → Request → (P number : Nat) → D.Desk Q → Served
    page-for n r P zero    d = settle P zero r (serve-inner (tell n (page (cut-to P r))) d)
    page-for n r P (suc T) d = settle P (suc T) r (serve-inner (tell n (page (cut-to P r))) d)

    serve-one : Command Q → Desk → Served
    serve-one (tell n (page r))              (d with-pages P) = page-for n r P (number-at n d) d
    serve-one c@(tell _ (work _))            (d with-pages P) = pass P (serve-inner c d)
    serve-one c@(tell _ (move-to _))         (d with-pages P) = pass P (serve-inner c d)
    serve-one c@(open-text _ _ _ _ _)        (d with-pages P) = pass P (serve-inner c d)
    serve-one c@(text-of _)                  (d with-pages P) = pass P (serve-inner c d)
    serve-one c@(close _)                    (d with-pages P) = pass P (serve-inner c d)

    ----------------------------------------------------------------------
    -- The end of the commands

    last-of : Query → (first number : Nat) → Standing Answer → Last
    last-of q first T (ready _ _)       = its-text (save (owner-of Q q) first T)
    last-of q first T refused           = wrong-number
    last-of q first T (replaying _ r _) = unpaid (suc r)

    -- One call for all that is missing, with the free credit C and its own part.
    settled : Query → (first T C : Nat) → Standing Answer → Guarded Answer
    settled q first T C z@(replaying _ r _) = safely tree first q (work (suc r)) (funded ρ T C z)
    settled q first T C z@(ready _ _)       = safely tree first q (work 0) (funded ρ T C z)
    settled q first T C z@refused           = safely tree first q (work 0) (funded ρ T C z)

    at-the-cap : (C : Nat) → D.Table Q → List Line
    then-on    : Nat → Query → (first : Nat) → D.Table Q → Guarded Answer → List Line
    at-the-cap C []                           = []
    at-the-cap C ((n , held q first T z) ∷ hs) = then-on n q first hs (settled q first T C z)
    then-on n q first hs (_ charging m leaving client T C z) = (at-the-end n (last-of q first T z) , (m , (0 , 0))) ∷ at-the-cap C hs

  ----------------------------------------------------------------------
  -- Callers, as in CA26Q

  data Caller : Set where
    done : Caller
    ask  : Command Q → (Seen → Caller) → Caller

  says : List (Command Q) → Caller
  says []       = done
  says (c ∷ cs) = ask c λ _ → says cs

  closing : Policy → Desk → List Line
  closing ρ (D.desk C _ _ _ hs with-pages _) = (passed D.out-of-commands , (0 , (0 , 0))) ∷ Serving.at-the-cap ρ C hs

  -- Whoever asks for more than there are commands gets the texts of all that is open. Whoever
  -- has said that all is done doesn't.
  serve      : Policy → (commands : Nat) → Caller → Desk → List Line
  serve-then : Policy → (commands : Nat) → (Seen → Caller) → Served → List Line
  serve ρ m       done      d = []
  serve ρ zero    (ask _ _) d = closing ρ d
  serve ρ (suc m) (ask c k) d = serve-then ρ m k (Serving.serve-one ρ c d)
  serve-then ρ m k (seen o replaying n adding a reading i leaving d) = (o , (n , (a , i))) ∷ serve ρ m (k o) d

  opening-desk : (credit allowance input slots : Nat) → Desk
  opening-desk C P I S = D.opening-desk Q C I S with-pages P
