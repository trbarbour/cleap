{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29K, three desks that are wrong on purpose. They differ from `Room` only in what they
-- keep free for the last frames, or in what a notice costs.
--
--   `first-come`   keeps nothing for the open searches, only for the word that ends all;
--   `as-it-was`    keeps what they needed before the command. A number that grows needs more;
--   `refunding`    pays a page back that it didn't send. The allowance bounds nothing then.
module CA29K.Compared where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_)
open import CA11F.Machine using (length)
open import CA22B.Text using (Symbol)
open import CA25I.Desk using (Command)
import CA26Q.Desk as D
open D using (reserving)
open import CA27Q.Shared as S using (seen_replaying_adding_reading_leaving_; _with-pages_)
open import Saved.Opening using (Queries)
open import CA29K.Room

module Wrong (Q : Queries) (wire : S.Seen Q → List Symbol) (notice full : List Symbol) where
  open Sending Q wire notice full

  -- `owing` says what is kept free, from the desks before and after a command.
  keeping : (owing : (before after : S.Desk Q) → Nat) → Command Q → Desk Q → Served
  keeping owing c (d with-room R) = by (R < length notice + owing d d)
    where
    reply : S.Served Q → Served
    reply s@(seen o replaying _ adding _ reading _ leaving d′) = settle (R < length (wire o) + owing d d′) (just d) R s
    by : Bool → Served
    by true  = shut d
    by false = reply (S.Serving.serve-one Q reserving c d)

  first-come as-it-was refunding : Command Q → Desk Q → Served
  first-come = keeping λ _ _ → for-end
  as-it-was  = keeping λ d _ → owed (table-of Q d)
  refunding c d@((_ with-pages P) with-room _) = by (serve-one c d)
    where
    by : Served → Served
    by (withheld again n new a reading i then (d with-pages _ with-room R)) = withheld again n new a reading i then (d with-pages P with-room R)
    by t                                                                = t

  serve-by      : (Command Q → Desk Q → Served) → (commands : Nat) → Caller Q → Desk Q → List (Line Q)
  serve-by-then : (Command Q → Desk Q → Served) → (commands : Nat) → (Shows Q → Caller Q) → Served → List (Line Q)
  serve-by f m       done      d              = []
  serve-by f zero    (ask _ _) (d with-room _) = closing (passed (S.passed D.out-of-commands)) d
  serve-by f (suc m) (ask c k) d              = serve-by-then f m k (f c d)
  serve-by-then f m k (shut d)                          = closing out-of-room d
  serve-by-then f m k (o again n new a reading i then d) = (o , (n , (a , i))) ∷ serve-by f m (k o) d
