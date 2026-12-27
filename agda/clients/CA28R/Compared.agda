{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28R, two clients that are wrong on purpose. They differ from `Session` only after a page
-- that doesn't fit.
--
--   `refunding`   pays its work back. Nothing is lost for the caller, but the allowance no
--                 longer says how much work can be made;
--   `passing`     charges it, and goes on from the end of the page. Its answers are lost.
module CA28R.Compared where

open import Kics.Base
open import CA22B.Text using (Symbol)
open import CA27I.Bounded using (Bounded; _with-room_confirmed_; marked; either; is-ready)
open import Saved.Funded as F using (Event; page; _charging_and_)
open import CA26H.Paged using (within-pages)
open import Saved.Opening using (Queries)
open import CA28R.Session

module _ (Q : Queries) (frame : Shows (Queries.Answer Q) → List Symbol) (notice : List Symbol) where
  open Queries Q
  open Sending Q frame notice

  refunding : {q : Query} → Event → Session Q q → Sent q
  refunding e s@(_ with-pages P) = by (handle e s)
    where
    by : Sent _ → Sent _
    by (withheld again n new m then (b with-pages _)) = withheld again n new m then (b with-pages P)
    by x                                            = x

  passing : {q : Query} → Event → Session Q q → Sent q
  passing {q} e s@(r with-room _ confirmed _ with-pages P) = by (handle e s)
    where
    over : Bounded Q q → F.Handled Q q → Bounded Q q
    over (_ with-room R confirmed k) (_ charging _ and r′) = marked Q r′ R (either Q k (is-ready Q r′))
    by : Sent q → Sent q
    by (withheld again n new m then (b with-pages P′)) = withheld again n new m then (over b (F.handle Q (within-pages P e) r) with-pages P′)
    by x                                             = x

  see-by      : ({q : Query} → Event → Session Q q → Sent q) → {q : Query} → List Event → Session Q q → List Line
  see-by-then : ({q : Query} → Event → Session Q q → Sent q) → {q : Query} → List Event → Sent q → List Line
  see-by f []       s = []
  see-by f (e ∷ es) s = see-by-then f es (f e s)
  see-by-then f es (shut _)                = []
  see-by-then f es (o again n new m then s) = (o , (n , m)) ∷ see-by f es s

  output-by      : ({q : Query} → Event → Session Q q → Sent q) → {q : Query} → List Event → Session Q q → List Symbol
  output-by-then : ({q : Query} → Event → Session Q q → Sent q) → {q : Query} → List Event → Sent q → List Symbol
  output-by f []       s = last-text s
  output-by f (e ∷ es) s = output-by-then f es (f e s)
  output-by-then f es (shut s)                = last-text s
  output-by-then f es (o again _ new _ then s) = written o ++ output-by f es s
