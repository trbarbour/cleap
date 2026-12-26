{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11J, the search by rounds with its work reported. Tim chose this on 26 December.
-- `more-counted-in` gives the answers and the session of CA11J.RoundsStores.more-in, for
-- either store, and the number of transitions that the request made. A client that adds
-- these numbers up can put its search away and keep nothing but the sum: `resume-at` gives
-- the session back. No proof is here; CA11J.RoundsCountedCertified has what holds.
--
-- The request is CA20I's and CA21A's. It is beside `more`, which stays as it was. A
-- reply is a record with a name for each part. Match on it, or pass it to a function.
--
-- Add the transitions, and never the quotas. A request often stops before its quota, and a
-- sum of quotas skips answers.
module CA11J.RoundsCounted where

open import Kics.Base
open import Kics.Runtime using (Tree)
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (Keeping; list; compressed; SessionIn; by-rounds-in)
open import CA21A.Counting public using (ReplyIn; reply-in; answers-in; left-in; transitions-in; uncounted-in; more-counted-in; serve-counted-in)

-- What a transition is, and in which order they come. Whoever stores a number stores this
-- with it, and refuses a number with another. Raise it with any change that lets a request
-- make other transitions, or the same ones in another order: CA11J.RoundsCountedControls
-- has numbers that break then.
counting-version : Nat
counting-version = 1

-- The session after so many transitions, on any store, whichever counted them. All are made
-- again, and the old answers are dropped. It is opaque for the reason given at
-- CA11J.Rounds.more: a session is a record too.
--
-- For a number of the client's own. Here nothing refuses one that is too large. It gives a
-- search that is over. A number also belongs to its tree and its first limit, and nothing in
-- it says which.
opaque
  resume-at : {A : Set} (h : Keeping) (first : Nat) → Tree A → (transitions : Nat) → SessionIn h A
  resume-at h first t T = left-in (more-counted-in h (T answers-within T) (by-rounds-in h first t))
