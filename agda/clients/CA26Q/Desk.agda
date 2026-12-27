{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26Q, the part that runs: CA25I's desk, where many stored searches share one credit for
-- replay and one input, with CA25J's client for each of them. So a replay keeps no answer,
-- and a move that isn't covered is declined. There are two more limits, on the searches that are
-- open at a time (`slots`) and on the commands, whatever these do.
--
-- With a shared credit, a guard alone promises little. It sees that the credit covers a move, and
-- then another search spends that credit. So there are two policies:
--
--   sharing     nothing is set aside. A search may still lose what the guard promised;
--   reserving   an opened text, and a move, set aside just what their replay will need. No other
--               search can spend that. It isn't stored: it is always what is missing, so there
--               is no second number that could be wrong. A replay is paid from it. What is left
--               over goes back when the search is closed, refused, or moves again.
--
-- A search is served with the free credit and its own part, and by CA25J's client as it is.
module CA26Q.Desk where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_; _<_; _==_)
open import CA11J.RoundsStores using (Keeping)
open import CA21D.Checking using (smaller)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (Client; client; Standing; replaying; ready; refused; Event; begun)
open import CA24A.Declining as G using (Guarded; _charging_leaving_)
open import CA25I.Desk using (Held; held; Command; open-text; tell; text-of; close; count)
open import CA25J.Frugal using (safely)
open import Saved.Header using (First; Refusal; Admitted; refused; admitted; admit; save; within)
open import Saved.Opening using (Queries; owner-of)

data Policy : Set where
  sharing reserving : Policy

module _ {A : Set} where

  -- What is set aside for a search. r + 1 transitions are missing.
  aside-for : Policy → Standing A → Nat
  aside-for reserving (replaying _ r _) = suc r
  aside-for reserving (ready _ _)       = 0
  aside-for reserving refused           = 0
  aside-for sharing   _                 = 0

  -- A client with the free credit and what is set aside for it. It is matched here, and not by
  -- a sum that waits: that one would hold on to the session while the replay goes on.
  funded : Policy → (T C : Nat) → Standing A → Client A
  funded reserving T C z@(replaying _ r _) = client T (C + suc r) z
  funded reserving T C z@(ready _ _)       = client T C z
  funded reserving T C z@refused           = client T C z
  funded sharing   T C z                   = client T C z

module _ (Q : Queries) where
  open Queries Q

  data Seen : Set where
    refused      : Refusal → Seen                  -- the text, by Saved
    out-of-input : Seen                            -- the text is longer than what may still be read
    no-slot      : Seen                            -- too many are open. The text wasn't looked at
    unfunded     : (number free : Nat) → Seen      -- the text is right, and its replay isn't covered
    opened       : (name number : Nat) → Seen
    told         : G.Seen Answer → Seen            -- CA24A's verdicts, `declined` included
    its-text     : List Symbol → Seen
    no-text      : Seen                            -- its number isn't reached
    closed       : Seen
    nobody       : Seen                            -- no open search has that name
    out-of-commands : Seen                         -- and nothing is served after it

  -- Those that are open. A name is given once and never again, so an old one can't come to
  -- mean another search, though the slots are used again.
  Table : Set
  Table = List (Nat × Held Q)

  data Desk : Set where
    desk : (credit input slots : Nat) → (next-name : Nat) → Table → Desk

  data Served : Set where
    seen_replaying_reading_leaving_ : Seen → Nat → Nat → Desk → Served

  -- As in CA25I: the search is taken out of the table before it works.
  data Found : Set where
    nowhere : Found
    found   : (before : Table) → Held Q → (behind : Table) → Found

  look-up : (before : Table) → Nat → Table → Found
  look-up before n []             = nowhere
  look-up before n ((m , x) ∷ hs) = by (m == n)
    where
    by : Bool → Found
    by true  = found before x hs
    by false = look-up ((m , x) ∷ before) n hs

  back-to : (before hs : Table) → Table
  back-to []           hs = hs
  back-to (x ∷ before) hs = back-to before (x ∷ hs)

  at : Nat → Table → Maybe (Held Q)
  at n []             = nothing
  at n ((m , x) ∷ hs) = by (m == n)
    where
    by : Bool → Maybe (Held Q)
    by true  = just x
    by false = at n hs

  too-long : (limit input : Nat) → Seen
  too-long limit input = by (input < limit)
    where
    by : Bool → Seen
    by true  = out-of-input
    by false = refused Refusal.too-long

  module Serving (ρ : Policy) where

    -- The desk, when C is free or set aside for this search.
    leaving-with : Held Q → (C I S N : Nat) → Nat → (before behind : Table) → Desk
    leaving-with x@(held _ _ _ z) C I S N n before behind = by ρ z
      where
      hs = back-to before ((n , x) ∷ behind)
      by : Policy → Standing Answer → Desk
      by reserving (replaying _ r _) = desk (C - suc r) I S N hs
      by reserving (ready _ _)       = desk C I S N hs
      by reserving refused           = desk C I S N hs
      by sharing   _                 = desk C I S N hs

    -- A slot is known to be free: S + 1 were.
    entered : Query → (first : Nat) → (short : Bool) → Client Answer → (C I S N n : Nat) → Table → Served
    entered q first true  (client T _ _) C I S N n hs = seen unfunded T C replaying 0 reading n leaving desk C (I - n) (suc S) N hs
    entered q first false (client T _ z) C I S N n hs = seen opened N T replaying 0 reading n leaving leaving-with (held q first T z) C (I - n) S (suc N) N [] hs

    judged : Query → Keeping → (C I S N : Nat) → Table → (symbols : Nat) → Admitted → Served
    judged q h C I S N hs n (refused why)      = seen refused why replaying 0 reading n leaving desk C (I - n) (suc S) N hs
    judged q h C I S N hs n (admitted first T) = entered q first (C < T) (begun tree first q h T C) C I S N n hs

    opened-by : (most : Nat) (fits : Bool) (limit : Nat) → First → Query → Keeping → List Symbol → (C I S N : Nat) → Table → Served
    opened-by most true  limit w q h text C I S N hs = judged q h C I S N hs (count Q text) (admit most w (owner-of Q q) text)
    opened-by most false limit w q h text C I S N hs = seen too-long limit I replaying 0 reading most leaving desk C (I - most) (suc S) N hs

    answered-by : (before : Table) (q : Query) (first I S N n : Nat) → Table → Guarded Answer → Served
    answered-by before q first I S N n behind (o charging m leaving client T C z) = seen told o replaying m reading 0 leaving leaving-with (held q first T z) C I S N n before behind

    told-at : Event → (C I S N n : Nat) → Table → Found → Served
    told-at e C I S N n hs nowhere                                  = seen nobody replaying 0 reading 0 leaving desk C I S N hs
    told-at e C I S N n hs (found before (held q first T z) behind) = answered-by before q first I S N n behind (safely tree first q e (funded ρ T C z))

    closed-at : (C I S N : Nat) → Table → Found → Served
    closed-at C I S N hs nowhere                              = seen nobody replaying 0 reading 0 leaving desk C I S N hs
    closed-at C I S N hs (found before (held _ _ _ z) behind) = seen closed replaying 0 reading 0 leaving desk (C + aside-for ρ z) I (suc S) N (back-to before behind)

    text-at : Desk → Maybe (Held Q) → Served
    text-at d (just (held q first T (ready _ _))) = seen its-text (save (owner-of Q q) first T) replaying 0 reading 0 leaving d
    text-at d (just _)                            = seen no-text replaying 0 reading 0 leaving d
    text-at d nothing                             = seen nobody replaying 0 reading 0 leaving d

    serve-one : Command Q → Desk → Served
    serve-one (open-text limit w q h text) d@(desk C I zero N hs)  = seen no-slot replaying 0 reading 0 leaving d
    serve-one (open-text limit w q h text) (desk C I (suc S) N hs) = opened-by (smaller limit I) (within (smaller limit I) text) limit w q h text C I S N hs
    serve-one (tell n e)  (desk C I S N hs)     = told-at e C I S N n hs (look-up [] n hs)
    serve-one (text-of n) d@(desk _ _ _ _ hs)   = text-at d (at n hs)
    serve-one (close n)   (desk C I S N hs)     = closed-at C I S N hs (look-up [] n hs)

  ----------------------------------------------------------------------
  -- Callers. As in CA25I they never get the desk, so it is used once.

  data Caller : Set where
    done : Caller
    ask  : Command Q → (Seen → Caller) → Caller

  says : List (Command Q) → Caller
  says []       = done
  says (c ∷ cs) = ask c λ _ → says cs

  Line : Set
  Line = Seen × (Nat × Nat)

  -- Each command costs one, also one that is of no use.
  serve      : Policy → (commands : Nat) → Caller → Desk → List Line
  serve-then : Policy → (commands : Nat) → (Seen → Caller) → Served → List Line
  serve ρ m       done      d = []
  serve ρ zero    (ask c k) d = (out-of-commands , (0 , 0)) ∷ []
  serve ρ (suc m) (ask c k) d = serve-then ρ m k (Serving.serve-one ρ c d)
  serve-then ρ m k (seen o replaying n reading i leaving d) = (o , (n , i)) ∷ serve ρ m (k o) d

  opening-desk : (credit input slots : Nat) → Desk
  opening-desk C I S = desk C I S 0 []
