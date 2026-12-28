{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30S, two desks that are wrong on purpose. They differ from `Joined` only in the sums that they go
-- on with after a page that isn't sent.
--
--   `stale`    the sums from before the page. They have forgotten the replay that is set aside now;
--   `ahead`    the sums that the page would have led to.
module CA30S.Compared where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_)
open import CA11F.Machine using (length)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (page)
open import CA25I.Desk using (Command; tell)
import CA26Q.Desk as D
open D using (reserving)
open import CA27Q.Shared as S using (seen_replaying_adding_reading_leaving_)
open import Saved.Opening using (Queries)
open import CA29K.Room using (Shows; passed; withheld; out-of-room; Line; Caller; done; ask; table-of)
open import CA30L.Kept using (Sums; Desk; _with-room_owing_and_; owing)
open import CA30M.Returning using (When-short)
open import CA30S.Joined

module Wrong (Q : Queries) (σ : When-short) (wire : S.Seen Q → List Symbol) (notice full : List Symbol) where
  open Joined Q σ wire notice full

  -- After a notice for a page, with other sums.
  going-on : (Command Q → Desk Q → Sums) → Command Q → Desk Q → Served
  going-on sums c@(tell _ (page _)) d = by (serve-one c d)
    where
    with-sums : Desk Q → Sums → Desk Q
    with-sums (d with-room R owing _ and _) (owing f s) = d with-room R owing f and s
    by : Served → Served
    by (withheld again n new a reading i then d′) = withheld again n new a reading i then with-sums d′ (sums c d)
    by t                                          = t
  going-on sums c d = serve-one c d

  stale ahead : Command Q → Desk Q → Served
  stale = going-on λ _ d → sums-of d
  ahead = going-on after
    where
    after : Command Q → Desk Q → Sums
    after c (d with-room _ owing f and s) = by (S.Serving.serve-one Q reserving c d)
      where
      by : S.Served Q → Sums
      by (seen o replaying _ adding _ reading _ leaving d′) = after-it c o (table-of Q d′) (before-it c (table-of Q d) (owing f s))

  module _ (f : Command Q → Desk Q → Served) where
    serve-by      : (commands : Nat) → Caller Q → Desk Q → List (Line Q)
    serve-by-then : (commands : Nat) → (Shows Q → Caller Q) → Served → List (Line Q)
    serve-by m       done      d                          = []
    serve-by zero    (ask _ _) (d with-room _ owing _ and _) = Scan.closing (passed (S.passed D.out-of-commands)) d
    serve-by (suc m) (ask c k) d                          = serve-by-then m k (f c d)
    serve-by-then m k (shut d)                          = Scan.closing out-of-room d
    serve-by-then m k (o again n new a reading i then d) = (o , (n , (a , i))) ∷ serve-by m (k o) d

    books-by      : (commands : Nat) → Caller Q → Desk Q → List Sums
    books-by-then : (commands : Nat) → (Shows Q → Caller Q) → Desk Q → Served → List Sums
    books-by m       done      d = []
    books-by zero    (ask _ _) d = at-end d
    books-by (suc m) (ask c k) d = books-by-then m k d (f c d)
    books-by-then m k d (shut _)                           = at-end d
    books-by-then m k d (o again _ new _ reading _ then d′) = sums-of d′ ∷ books-by m (k o) d′
