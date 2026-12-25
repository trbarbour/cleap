{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17F, small requests with results written by hand: no work at all, a stop at the
-- boundary of a round, and what comes after it. `hidden 2 1` has nine nodes: two choices,
-- a failing tree of three nodes at the left of each, and the answer 0 at price 2. With
-- first limit 0 the first round visits the first choice and leaves it. A second round visits
-- the choices of the first small tree and of the main branch, and leaves both. So with the
-- transition that raises the limit, four are spent when nothing is pending and two wait.
module CA17F.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA14G.Machine using (module Keep)
open import CA14G.Workloads using (hidden)
open import CA17F.Requests
open import CA17F.Clients
import CA17F.Same as Same
open Keep

small : Search Nat
small = begin 0 (hidden 2 1 [])

-- None wanted, or no transition allowed: the search is as it was.
none-wanted : (q : Nat) → plain 0 q small ≡ reply [] small
none-wanted q = refl

none-allowed : (k : Nat) → plain k 0 small ≡ reply [] small
none-allowed zero    = refl
none-allowed (suc k) = refl

-- What the clients print is: answers, pending, waiting.
boundary : Plain.match-both 9 4 small ≡ 0 ∷ 0 ∷ 2 ∷ []
boundary = refl

boundary′ : Sealed.match-both 9 4 small ≡ 0 ∷ 0 ∷ 2 ∷ []
boundary′ = Same.sealed-match-both 9 4 small

-- The next transition opens both, and gives no answer.
opened-only : Plain.match-both 1 1 (rest (plain 9 4 small)) ≡ 0 ∷ 4 ∷ 0 ∷ []
opened-only = refl

-- The answer comes with the ninth, and with the twelfth nothing is left.
ninth : Plain.match-both 1 9 small ≡ 1 ∷ 0 ∷ 1 ∷ []
ninth = refl

over : Plain.match-both 9 12 small ≡ 1 ∷ 0 ∷ 0 ∷ []
over = refl

-- A stop at the boundary loses nothing.
resumed : plain 9 8 (rest (plain 9 4 small)) ≡ plain 9 12 small
resumed = refl
