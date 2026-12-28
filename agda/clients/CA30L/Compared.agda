{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30L, two desks that are wrong on purpose. They differ from `Kept` only in which sums they go on
-- with. Nothing scans the open searches again, so a mistake stays.
--
--   `unnoticed`    a page or a move leaves the sums as they were. A number that grows needs more;
--   `unreturned`   after a page or an opening that is withheld, the sums are those of the desk that it
--                  would have led to.
module CA30L.Compared where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_)
open import CA11F.Machine using (length)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (work; page; move-to)
open import CA25I.Desk using (Command; open-text; tell; text-of; close)
import CA26Q.Desk as D
open D using (reserving)
open import CA27Q.Shared as S using (seen_replaying_adding_reading_leaving_)
open import Saved.Opening using (Queries)
open import CA29K.Room using (Shows; passed; out-of-room; Line; Caller; done; ask; table-of)
open import CA30L.Kept

module Wrong (Q : Queries) (wire : S.Seen Q → List Symbol) (notice full : List Symbol) where
  open Keeping Q wire notice full

  module _ (sent back : Command Q → (before after : Sums) → Sums) where
    wrongly : Command Q → Desk Q → Served
    wrongly c (d with-room R owing f and s) = by (R < length notice + f)
      where
      w = owing f s
      old : Command Q → Sums → Old
      old (tell _ (page _))     w′ = as-before d (back c w w′)
      old (open-text _ _ _ _ _) w′ = as-before d (back c w w′)
      old _                     w′ = nothing-else
      reply : S.Served Q → Served
      reply t@(seen o replaying _ adding _ reading _ leaving d′) = with-sums (after-it c o (table-of Q d′) (before-it c (table-of Q d) w))
        where
        with-sums : Sums → Served
        with-sums w′ = judged (old c w′) R t (sent c w w′)
      by : Bool → Served
      by true  = shut d
      by false = reply (S.Serving.serve-one Q reserving c d)

  unnoticed unreturned : Command Q → Desk Q → Served
  unnoticed = wrongly stays (λ _ w w′ → w)
    where
    stays : Command Q → (before after : Sums) → Sums
    stays (tell _ _) w w′ = w
    stays _          w w′ = w′
  unreturned = wrongly (λ _ w w′ → w′) (λ _ w w′ → w′)

  serve-by      : (Command Q → Desk Q → Served) → (commands : Nat) → Caller Q → Desk Q → List (Line Q)
  serve-by-then : (Command Q → Desk Q → Served) → (commands : Nat) → (Shows Q → Caller Q) → Served → List (Line Q)
  serve-by f m       done      d                          = []
  serve-by f zero    (ask _ _) (d with-room _ owing _ and _) = Scan.closing (passed (S.passed D.out-of-commands)) d
  serve-by f (suc m) (ask c k) d                          = serve-by-then f m k (f c d)
  serve-by-then f m k (shut d)                          = Scan.closing out-of-room d
  serve-by-then f m k (o again n new a reading i then d) = (o , (n , (a , i))) ∷ serve-by f m (k o) d
