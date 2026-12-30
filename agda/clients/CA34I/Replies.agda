{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34I, requests and replies as data, for the saved searches of any `Queries`. No text is
-- read or written here (CA34I.Driver does that), so what is proved of a reply (CA34I.Right)
-- doesn't depend on how it is written.
module CA34I.Replies where

open import Kics.Base
open import CA11J.RoundsStores using (Keeping)
open import CA22B.Text using (Symbol)
open import CA22M.Client using (Event; Shown)
open import Saved.Header using (First; Refusal; Admitted; admit)
open import Saved.Opening

module _ (Q : Queries) where
  open Queries Q

  data Asked : Set where
    begin : Keeping → (first : Nat) → Query → List Event → Asked
    go-on : Keeping → (limit : Nat) → First → Query → List Symbol → List Event → Asked
    judge : (limit : Nat) → First → Query → List Symbol → Asked        -- only the verdict on a text

  -- What each event shows, and then the text to store. One list, so that the search is run once.
  data Told : Set where
    ends-with : Maybe (List Symbol) → Told
    _then_    : Shown Answer → Told → Told

  data Reply : Set where
    refused : Refusal → Reply
    told    : Told → Reply
    judged  : Admitted → Reply

  run-on      : {q : Query} → List Event → Running Q q → Told
  run-on-from : {q : Query} → List Event → Stepped Q q → Told
  run-on []       r = ends-with (text-of Q r)
  run-on (e ∷ es) r = run-on-from es (handle Q e r)
  run-on-from es (o and r) = o then run-on es r

  opened-as : {q : Query} → List Event → Opened Q q → Reply
  opened-as es (refused r) = refused r
  opened-as es (opened r)  = told (run-on es r)

  reply : Asked → Reply
  reply (begin h first q es)     = told (run-on es (from-the-start Q q first h))
  reply (go-on h limit w q s es) = opened-as es (open-text Q limit w q h s)
  reply (judge limit w q s)      = judged (admit limit w (owner-of Q q) s)
