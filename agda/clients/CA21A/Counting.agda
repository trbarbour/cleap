{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21A, the part that runs: CA11J's request on the compressed store, which also says
-- how many transitions of the search it made. No proof is here; CA21A.Exact has them.
--
-- It is CA20I's way: the search carries what is left of its quota, and stops with it. So
-- `ask-countedᶜ` is CA17D's `ask`, clause by clause, and returns that rest beside the
-- search. It never looks into a store, so it reads and makes as many as `ask` does.
--
-- Then both stores have one interface, chosen by name as in CA11J.RoundsStores. With the
-- list the request is CA20I's own.
module CA21A.Counting where

open import Kics.Base
open import Kics.Runtime
open import Agda.Builtin.Nat using (_-_)
open import CA11F.Machine using (onto)
open import CA14G.Machine using (module Keep)
open import CA11J.Rounds
open import CA11J.RoundsStores hiding (serve-on)
open import CA20I.Counting using (Reply; reply; more-counted)
import CA17D.Machine as C

-- Where a request stopped, and the part of its quota that it didn't need.
record Stoppedᶜ (A : Set) : Set where
  constructor _with-restᶜ_
  field
    stoppedᶜ : C.Search A
    restᶜ    : Nat
open Stoppedᶜ public

ask-countedᶜ : {A : Set} → (k q : Nat) → C.Search A → Stoppedᶜ A
ask-countedᶜ zero    q       s                                              = s with-restᶜ q
ask-countedᶜ (suc k) zero    s                                              = s with-restᶜ zero
ask-countedᶜ (suc k) (suc q) s@(C.search′ g (C.state vs [] []))             = s with-restᶜ suc q
ask-countedᶜ (suc k) (suc q) (C.search′ g (C.state vs [] ws@(_ ∷ _)))       = ask-countedᶜ (suc k) q (C.search′ (by-one g) (C.state vs (C.opened g ws []) []))
ask-countedᶜ (suc k) (suc q) (C.search′ g (C.state vs (C.item n t x ∷ p) ws)) = ask-countedᶜ (Keep.still x k) q (C.search′ g (C.advance vs ws n t x p))

------------------------------------------------------------------------
-- One interface for both stores

-- The answers and the session that `more-in` gives, and the number of transitions.
record ReplyIn (h : Keeping) (A : Set) : Set where
  constructor reply-in
  field
    answers-in     : List A
    left-in        : SessionIn h A
    transitions-in : Nat
open ReplyIn public

-- The reply that `more-in` gives.
uncounted-in : {h : Keeping} {A : Set} → ReplyIn h A → List A × SessionIn h A
uncounted-in (reply-in vs x n) = vs , x

counted-fromᶜ : {A : Set} → Nat → Stoppedᶜ A → ReplyIn compressed A
counted-fromᶜ quota (C.search′ _ (C.state vs ps ws) with-restᶜ rest) = reply-in (onto vs []) (sessionᶜ ps ws) (quota - rest)

-- Opaque for the reason given at CA11J.Rounds.more, and with the same rule for clients:
-- match on the result, or pass it to a function.
opaque
  more-countedᶜ : {A : Set} → Request → Sessionᶜ A → ReplyIn compressed A
  more-countedᶜ (k answers-within quota) x = counted-fromᶜ quota (ask-countedᶜ k quota (resumedᶜ x))

-- CA20I's reply in this step's record. It must be opaque too. It takes a record apart and
-- builds another, so Agda unfolds it in a client's `with`, and then each of the three
-- parts has a call of `more-counted` of its own. That the call inside is opaque doesn't
-- help (CA21A.Program.unfolded-list).
opaque
  from-list : {A : Set} → Reply A → ReplyIn list A
  from-list (reply vs s n) = reply-in vs s n

more-counted-in : {A : Set} (h : Keeping) → Request → SessionIn h A → ReplyIn h A
more-counted-in list       r x = from-list (more-counted r x)
more-counted-in compressed r x = more-countedᶜ r x

-- Several requests, with the transitions of all of them.
serve-counted-in    : {A : Set} (h : Keeping) → List Request → SessionIn h A → ReplyIn h A
serve-counted-in-on : {A : Set} (h : Keeping) → List Request → ReplyIn h A → ReplyIn h A
together-in         : {h : Keeping} {A : Set} → List A → Nat → ReplyIn h A → ReplyIn h A
serve-counted-in h []       x = reply-in [] x zero
serve-counted-in h (r ∷ rs) x = serve-counted-in-on h rs (more-counted-in h r x)
serve-counted-in-on h rs (reply-in vs x n) = together-in vs n (serve-counted-in h rs x)
together-in vs n (reply-in ws x m) = reply-in (vs ++ ws) x (n + m)
