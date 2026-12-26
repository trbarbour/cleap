{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20I, the part that runs: CA11J's request, which also says how many transitions of
-- the search it made. No proof is here; CA20I.Exact has what holds of it.
--
-- The search already carries what is left of the quota, and stops with it. So nothing has
-- to be counted: `ask-counted` is CA14G's `ask`, clause by clause, and returns the rest of
-- the quota beside the search. The number of transitions is the quota without that rest.
-- An additional counter would also do, but a compiled program would build it as a chain of
-- unevaluated additions, one for each transition, until somebody reads the number.
module CA20I.Counting where

open import Kics.Base
open import Kics.Runtime
open import Agda.Builtin.Nat using (_-_)
open import CA14G.Machine using (item; onto; module Keep)
open import CA11J.Rounds
open Keep using (Search; search′; state; still; advance; opened)

-- Where a request stopped, and the part of its quota that it didn't need.
record Stopped (A : Set) : Set where
  constructor _with-unspent_
  field
    stopped : Search A
    unspent : Nat
open Stopped public

ask-counted : {A : Set} → (k q : Nat) → Search A → Stopped A
ask-counted zero    q       s                                        = s with-unspent q
ask-counted (suc k) zero    s                                        = s with-unspent zero
ask-counted (suc k) (suc q) s@(search′ g (state vs [] []))           = s with-unspent suc q
ask-counted (suc k) (suc q) (search′ g (state vs [] ws@(_ ∷ _)))     = ask-counted (suc k) q (search′ (by-one g) (state vs (opened g ws []) []))
ask-counted (suc k) (suc q) (search′ g (state vs (item n δ t ∷ p) ws)) = ask-counted (still t k) q (search′ g (advance vs ws n δ t p))

-- What a client gets: the answers and the session that `more` gives, and one number.
-- A transition takes one open subtree a step further, or opens a round (CA14G.Machine).
record Reply (A : Set) : Set where
  constructor reply
  field
    answers-given : List A
    left-over     : Session A
    transitions   : Nat
open Reply public

-- The reply that `more` gives.
uncounted : {A : Set} → Reply A → List A × Session A
uncounted (reply vs s n) = vs , s

counted-from : {A : Set} → Nat → Stopped A → Reply A
counted-from quota (search′ _ (state vs ps ws) with-unspent rest) = reply (onto vs []) (session ps ws) (quota - rest)

-- Opaque for the same reason as `more`, and with the same rule for clients: match on the
-- result, or pass it to a function. A `let` that uses two parts can run the search twice.
opaque
  more-counted : {A : Set} → Request → Session A → Reply A
  more-counted (k answers-within quota) s = counted-from quota (ask-counted k quota (resumed s))

-- Several requests, as CA11J's `serve`, with the transitions of all of them.
serve-counted    : {A : Set} → List Request → Session A → Reply A
serve-counted-on : {A : Set} → List Request → Reply A → Reply A
together         : {A : Set} → List A → Nat → Reply A → Reply A
serve-counted []       s = reply [] s zero
serve-counted (r ∷ rs) s = serve-counted-on rs (more-counted r s)
serve-counted-on rs (reply vs s n) = together vs n (serve-counted rs s)
together vs n (reply ws s m) = reply (vs ++ ws) s (n + m)
