{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31M, two desks that are wrong on purpose. They differ from `Adding` only in the sums that they go
-- on with after a page that isn't sent, if a replay was set aside for it.
--
--   `twice`       the number is added twice, once for coming back and once for the last frame;
--   `onto-rest`   it is added to the sums without the search. Its last frame isn't owed any more.
module CA31M.Compared where

open import Kics.Base
open import CA11F.Machine using (length)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (page)
open import CA25I.Desk using (Command; tell)
import CA26Q.Desk as D
open import CA27Q.Shared as S using ()
open import Saved.Opening using (Queries)
open import CA29K.Room using (Shows; passed; withheld; out-of-room; Line; Caller; done; ask; table-of)
open import CA30L.Kept using (Sums; Desk; _with-room_owing_and_; owing)
open import CA30M.Returning using (When-short)
open import CA31M.Adding

module Wrong (Q : Queries) (σ : When-short) (wire : S.Seen Q → List Symbol) (notice full : List Symbol) where
  open Adding Q σ wire notice full

  going-on : (Nat → (before rest : Sums) → Sums) → Command Q → Desk Q → Served
  going-on sums c@(tell n (page _)) dₛ@(d with-room _ owing f and s) = by (way-back n d) (serve-one c dₛ)
    where
    with-sums : Desk Q → Sums → Desk Q
    with-sums (d with-room R owing _ and _) (owing f s) = d with-room R owing f and s
    by : Way-back → Served → Served
    by (setting-aside T comes-to _) (withheld again n new a reading i then d′) = withheld again n new a reading i then with-sums d′ (sums T (owing f s) (before-it c (table-of Q d) (owing f s)))
    by _                            t                                          = t
  going-on sums c d = serve-one c d

  twice onto-rest : Command Q → Desk Q → Served
  twice     = going-on λ T w rest → set-aside-too T (set-aside-too T w)
  onto-rest = going-on λ T w rest → set-aside-too T rest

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
