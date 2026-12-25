{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17F, clients of one request. Each uses the answers, the search that is left,
-- both, or nothing of the result. They take it apart in five ways:
--
--   match    `with` and a pattern, as most clients of the study do
--   named    the result goes to a function as its argument
--   local    `let`, and the names of the fields
--   inner    a name in a `where`, and the names of the fields
--   apart    as `local`, but each part goes to a function of its own
--
-- The text is written out for each form of the request. A module with the request as its
-- parameter would hide from Agda what it could unfold, and that is what is studied.
module CA17F.Clients where

open import Kics.Base
open import Kics.Runtime
open import CA11F.Machine using (length)
open import CA14G.Machine using (module Keep)
open import CA17F.Requests
open Keep

private variable
  A : Set

-- What a client reports: how many answers, and how much is pending and how much waits.
of-got : List A → List Nat
of-got vs = length vs ∷ []

of-rest : Search A → List Nat
of-rest (search′ g (state vs k ws)) = length k ∷ length ws ∷ []

of-both : List A → Search A → List Nat
of-both vs (search′ g (state _ k ws)) = length vs ∷ length k ∷ length ws ∷ []

got-of rest-of both-of none-of : Reply A → List Nat
got-of  (reply vs r) = of-got vs
rest-of (reply vs r) = of-rest r
both-of (reply vs r) = of-both vs r
none-of (reply vs r) = []

got-of′ rest-of′ both-of′ none-of′ : Firm A → List Nat
got-of′  (firm vs r) = of-got vs
rest-of′ (firm vs r) = of-rest r
both-of′ (firm vs r) = of-both vs r
none-of′ (firm vs r) = []

------------------------------------------------------------------------
module Plain where

  match-got match-rest match-both match-none : (k q : Nat) → Search A → List Nat
  match-got k q s with plain k q s
  ... | reply vs r = of-got vs
  match-rest k q s with plain k q s
  ... | reply vs r = of-rest r
  match-both k q s with plain k q s
  ... | reply vs r = of-both vs r
  match-none k q s with plain k q s
  ... | reply vs r = []

  named-got named-rest named-both named-none : (k q : Nat) → Search A → List Nat
  named-got k q s = got-of (plain k q s)
  named-rest k q s = rest-of (plain k q s)
  named-both k q s = both-of (plain k q s)
  named-none k q s = none-of (plain k q s)

  local-got local-rest local-both local-none : (k q : Nat) → Search A → List Nat
  local-got k q s = let r = plain k q s in of-got (got r)
  local-rest k q s = let r = plain k q s in of-rest (rest r)
  local-both k q s = let r = plain k q s in of-both (got r) (rest r)
  local-none k q s = let r = plain k q s in []

  inner-got inner-rest inner-both inner-none : (k q : Nat) → Search A → List Nat
  inner-got k q s = of-got (got r)
    where r = plain k q s
  inner-rest k q s = of-rest (rest r)
    where r = plain k q s
  inner-both k q s = of-both (got r) (rest r)
    where r = plain k q s
  inner-none k q s = []
    where r = plain k q s

  apart-both : (k q : Nat) → Search A → List Nat
  apart-both k q s = let r = plain k q s in length (got r) ∷ of-rest (rest r)

------------------------------------------------------------------------
module Fixed where

  match-got match-rest match-both match-none : (k q : Nat) → Search A → List Nat
  match-got k q s with fixed k q s
  ... | firm vs r = of-got vs
  match-rest k q s with fixed k q s
  ... | firm vs r = of-rest r
  match-both k q s with fixed k q s
  ... | firm vs r = of-both vs r
  match-none k q s with fixed k q s
  ... | firm vs r = []

  named-got named-rest named-both named-none : (k q : Nat) → Search A → List Nat
  named-got k q s = got-of′ (fixed k q s)
  named-rest k q s = rest-of′ (fixed k q s)
  named-both k q s = both-of′ (fixed k q s)
  named-none k q s = none-of′ (fixed k q s)

  local-got local-rest local-both local-none : (k q : Nat) → Search A → List Nat
  local-got k q s = let r = fixed k q s in of-got (got′ r)
  local-rest k q s = let r = fixed k q s in of-rest (rest′ r)
  local-both k q s = let r = fixed k q s in of-both (got′ r) (rest′ r)
  local-none k q s = let r = fixed k q s in []

  inner-got inner-rest inner-both inner-none : (k q : Nat) → Search A → List Nat
  inner-got k q s = of-got (got′ r)
    where r = fixed k q s
  inner-rest k q s = of-rest (rest′ r)
    where r = fixed k q s
  inner-both k q s = of-both (got′ r) (rest′ r)
    where r = fixed k q s
  inner-none k q s = []
    where r = fixed k q s

  apart-both : (k q : Nat) → Search A → List Nat
  apart-both k q s = let r = fixed k q s in length (got′ r) ∷ of-rest (rest′ r)

------------------------------------------------------------------------
module Sealed where

  match-got match-rest match-both match-none : (k q : Nat) → Search A → List Nat
  match-got k q s with sealed k q s
  ... | reply vs r = of-got vs
  match-rest k q s with sealed k q s
  ... | reply vs r = of-rest r
  match-both k q s with sealed k q s
  ... | reply vs r = of-both vs r
  match-none k q s with sealed k q s
  ... | reply vs r = []

  named-got named-rest named-both named-none : (k q : Nat) → Search A → List Nat
  named-got k q s = got-of (sealed k q s)
  named-rest k q s = rest-of (sealed k q s)
  named-both k q s = both-of (sealed k q s)
  named-none k q s = none-of (sealed k q s)

  local-got local-rest local-both local-none : (k q : Nat) → Search A → List Nat
  local-got k q s = let r = sealed k q s in of-got (got r)
  local-rest k q s = let r = sealed k q s in of-rest (rest r)
  local-both k q s = let r = sealed k q s in of-both (got r) (rest r)
  local-none k q s = let r = sealed k q s in []

  inner-got inner-rest inner-both inner-none : (k q : Nat) → Search A → List Nat
  inner-got k q s = of-got (got r)
    where r = sealed k q s
  inner-rest k q s = of-rest (rest r)
    where r = sealed k q s
  inner-both k q s = of-both (got r) (rest r)
    where r = sealed k q s
  inner-none k q s = []
    where r = sealed k q s

  apart-both : (k q : Nat) → Search A → List Nat
  apart-both k q s = let r = sealed k q s in length (got r) ∷ of-rest (rest r)

------------------------------------------------------------------------
module Boxed where

  match-got match-rest match-both match-none : (k q : Nat) → Search A → List Nat
  match-got k q s with boxed k q s
  ... | box vs r = of-got vs
  match-rest k q s with boxed k q s
  ... | box vs r = of-rest r
  match-both k q s with boxed k q s
  ... | box vs r = of-both vs r
  match-none k q s with boxed k q s
  ... | box vs r = []

  -- Fields, written by the client.
  first : Box A → List A
  first (box vs r) = vs

  second : Box A → Search A
  second (box vs r) = r

  apart-both : (k q : Nat) → Search A → List Nat
  apart-both k q s = let r = boxed k q s in length (first r) ∷ of-rest (second r)

------------------------------------------------------------------------
module Handed where

  match-got match-rest match-both match-none : (k q : Nat) → Search A → List Nat
  match-got  k q s = handed k q s λ vs r → of-got vs
  match-rest k q s = handed k q s λ vs r → of-rest r
  match-both k q s = handed k q s of-both
  match-none k q s = handed k q s λ vs r → []

  -- A client that makes a record of it again, and names that.
  local-both apart-both : (k q : Nat) → Search A → List Nat
  local-both k q s = let r = handed k q s reply in of-both (got r) (rest r)
  apart-both k q s = let r = handed k q s reply in length (got r) ∷ of-rest (rest r)

------------------------------------------------------------------------
-- k requests, each for all answers within q transitions. All parts are used.
module Session where

  repeated : Nat → Nat → List (Nat × Nat)
  repeated zero    q = []
  repeated (suc k) q = (q , q) ∷ repeated k q

  total : List (List A) → Nat
  total []         = 0
  total (vs ∷ vss) = length vs + total vss

  reported : List (List A) × Search A → List Nat
  reported (vss , search′ g (state _ k ws)) = total vss ∷ length k ∷ length ws ∷ []

  listed-both passed-both : (k q : Nat) → Search A → List Nat
  listed-both k q s = reported (listed (repeated k q) s)
  passed-both k q s = reported (passed (repeated k q) s)

------------------------------------------------------------------------
module Twice where

  named-got named-rest named-both named-none : (k q : Nat) → Search A → List Nat
  named-got  k q s = got-of (twice k q s)
  named-rest k q s = rest-of (twice k q s)
  named-both k q s = both-of (twice k q s)
  named-none k q s = none-of (twice k q s)
