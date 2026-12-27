{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27I, two clients that are wrong on purpose. Both count their output.
--
--   `skipping`  when a page doesn't fit, it sends the notice and goes on from the end of the page.
--               The text at the end is then for a place after answers that nobody saw, and can
--               be longer than the room that was kept for it;
--   `greedy`    it sends a reply as soon as that fits, and thinks of the text at the end. Then
--               there may be no room for it, and the place is lost.
module CA27I.Compared where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_; _<_)
open import CA11F.Machine using (length)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (Event)
open import CA24A.Declining using (Seen)
open import CA24O.Opening using (Funded)
open import CA25T.Opening as T using (_charging_and_)
open import Saved.Opening using (Queries)
open import CA27I.Bounded

module _ (Q : Queries) (wire : Seen (Queries.Answer Q) → List Symbol) (notice : List Symbol) where

  skipping : {q : Queries.Query Q} → List Event → Bounded Q q → List Symbol
  skipping []       b                          = Sending.last-text Q wire notice b
  skipping {q} (e ∷ es) (r with-room R confirmed k) = if-closed (R < length notice + length (position Q r))
    where
    if-short : Bool → Seen (Queries.Answer Q) → Funded Q q → List Symbol
    if-short false o r′ = wire o ++ skipping es (marked Q r′ (R - length (wire o)) (either Q k (is-ready Q r′)))
    if-short true  o r′ = notice ++ skipping es (marked Q r′ (R - length notice) (either Q k (is-ready Q r′)))
    by : T.Handled Q q → List Symbol
    by (o charging _ and r′) = if-short (R < length (wire o) + length (position Q r′)) o r′
    if-closed : Bool → List Symbol
    if-closed true  = Sending.last-text Q wire notice (r with-room R confirmed k)
    if-closed false = by (T.handle Q e r)

  greedy : {q : Queries.Query Q} → List Event → Bounded Q q → List Symbol
  greedy [] b@(_ with-room R confirmed _) = if-short (R < length (Sending.last-text Q wire notice b))
    where
    if-short : Bool → List Symbol
    if-short true  = []
    if-short false = Sending.last-text Q wire notice b
  greedy {q} (e ∷ es) (r with-room R confirmed k) = by (T.handle Q e r)
    where
    if-short : Bool → Seen (Queries.Answer Q) → Funded Q q → List Symbol
    if-short false o r′ = wire o ++ greedy es (marked Q r′ (R - length (wire o)) (either Q k (is-ready Q r′)))
    if-short true  o r′ = greedy [] (r with-room R confirmed k)
    by : T.Handled Q q → List Symbol
    by (o charging _ and r′) = if-short (R < length (wire o)) o r′
