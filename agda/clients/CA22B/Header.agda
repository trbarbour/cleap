{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22B, a stored place in a search, with what it belongs to: the order of the search,
-- the version of the rule that counts its transitions, the query with its inputs, the first
-- limit and CA20J's number. The queries are a small closed family of first-order names. No
-- program and no tree is known here, so nothing in this module can search.
--
-- The caller says which query it wants to go on with. `admit` compares, and hands over the
-- first limit and the number only if everything else is the caller's.
module CA22B.Header where

open import Kics.Base
open import Agda.Builtin.Nat using (_==_)
open import CA22B.Text

-- `upTo n`; the payments of t with at most b ones and c twos; and the same with a mistake.
data Query : Set where
  up-to           : (n : Nat) → Query
  payment redrawn : (t b c : Nat) → Query

record Mark : Set where
  constructor mark
  field
    order version : Nat
    query         : Query
    first number  : Nat
open Mark public

-- 1: by rounds, as CA11J.Rounds. 1: one for each transition of CA14G's machine, also for a new round.
this-order this-version : Nat
this-order   = 1
this-version = 1

------------------------------------------------------------------------
-- As numbers, and as text

query-words : Query → List Nat → List Nat
query-words (up-to n)       ns = 1 ∷ n ∷ ns
query-words (payment t b c) ns = 2 ∷ t ∷ b ∷ c ∷ ns
query-words (redrawn t b c) ns = 3 ∷ t ∷ b ∷ c ∷ ns

words : Mark → List Nat
words (mark o v q f T) = o ∷ v ∷ query-words q (f ∷ T ∷ [])

-- A mark, and the numbers after it.
take : List Nat → Maybe (Mark × List Nat)
take (o ∷ v ∷ 1 ∷ n ∷ f ∷ T ∷ ns)         = just (mark o v (up-to n) f T , ns)
take (o ∷ v ∷ 2 ∷ t ∷ b ∷ c ∷ f ∷ T ∷ ns) = just (mark o v (payment t b c) f T , ns)
take (o ∷ v ∷ 3 ∷ t ∷ b ∷ c ∷ f ∷ T ∷ ns) = just (mark o v (redrawn t b c) f T , ns)
take _                                     = nothing

encode : Mark → List Symbol
encode m = write (words m)

-- Only the text that `encode` gives. Anything else is refused: another spelling of a number,
-- numbers after the last, a missing end.
decode : List Symbol → Maybe Mark
decode text = checked (take (read text))
  where
  if-same : Mark → Bool → Maybe Mark
  if-same m true  = just m
  if-same m false = nothing
  checked : Maybe (Mark × List Nat) → Maybe Mark
  checked (just (m , []))    = if-same m (same (encode m) text)
  checked (just (_ , _ ∷ _)) = nothing
  checked nothing            = nothing

------------------------------------------------------------------------
-- Comparing with what the caller wants

same-query : Query → Query → Bool
same-query (up-to n)       (up-to n′)         = n == n′
same-query (payment t b c) (payment t′ b′ c′) = (t == t′) && ((b == b′) && (c == c′))
same-query (redrawn t b c) (redrawn t′ b′ c′) = (t == t′) && ((b == b′) && (c == c′))
same-query _               _                  = false

data Refusal : Set where
  too-long malformed other-order other-version other-query : Refusal

data Admitted : Set where
  refused  : Refusal → Admitted
  admitted : (first number : Nat) → Admitted

-- At most so many symbols. It looks at one more, and no further.
within : Nat → List Symbol → Bool
within limit       []       = true
within zero        (_ ∷ _)  = false
within (suc limit) (_ ∷ cs) = within limit cs

compare : Query → Mark → Admitted
compare wanted (mark o v q f T) = by (o == this-order) (v == this-version) (same-query wanted q)
  where
  by : Bool → Bool → Bool → Admitted
  by false _     _     = refused other-order
  by true  false _     = refused other-version
  by true  true  false = refused other-query
  by true  true  true  = admitted f T

admit : (limit : Nat) → Query → List Symbol → Admitted
admit limit wanted text = short (within limit text)
  where
  known : Maybe Mark → Admitted
  known nothing  = refused malformed
  known (just m) = compare wanted m
  short : Bool → Admitted
  short false = refused too-long
  short true  = known (decode text)

-- What a client stores.
save : Query → (first number : Nat) → List Symbol
save q first T = encode (mark this-order this-version q first T)
