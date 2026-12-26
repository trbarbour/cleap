{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20L, EXECUTABLE SUPPORT: the measured program, as a function from a request to what is
-- printed. It imports Agda.Builtin.Strict, so no module of the verified core may import it.
-- A request is `<engine><query><before><demand> <p> <n> <times>`:
--
--   engine  f  the second tree is searched again for each first number
--           k  CA19L's record of the first caller, checked for each other one; a miss searches
--           p  the product, one record of all prices
--           c  the product after a test for common keys; if there are any, the search
--   query   w  the pairs of `loose p`, one search with the limit n
--           n  the same pairs, where every first number's caller has the limit n for the second
--           t  the pairs of `triangle p`, one search with the limit n. Only `f` and `c` take it.
--   before  n  nothing is decided      1  the first key of the first number is, so that one is left
--           2  the first key of the second number is      3  its last key is      (2 and 3: as `true`)
--   demand  s  status, number of pairs, sum of the first numbers and of the second ones
--           l  the pairs in order
--           t  the pairs in order, each with its spare fuel and the bits it decided. `f` and `p`, query w.
--   times   how often it is all done, each time for a caller with another decision on a key that
--           no tree has. The sums go on, and the lists are printed one after the other.
module CA20L.Program where

open import Kics.Base
open import Kics.Runtime
open import Asking using (number ; last ; _&_)
open import CA10F.Workload using (independent ; full ; tree)
open import CA13I.Keys using (keys)
open import CA13I.Replay using (Trace ; trace ; traced)
open import CA14G.Machine
open import CA18E.Rebase using (restored)
open import CA19L.Record using (Any ; any ; keep ; fits ; for-it ; page)
open import CA19L.Query using (first-number ; second-number ; same-first ; same-second)
open import CA20L.Priced
open import CA20L.Product
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Strict using (primForce)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)
open Keep

Pairs : Set
Pairs = Outcome (Nat × Nat)

------------------------------------------------------------------------
-- The queries. In `n` a client looks at the first numbers one after the other, and gives each
-- the whole limit for the second.

module Queries (t u : Tree Nat) (n : Nat) (δ : Decisions) where

  with-first : Nat → Outcome Nat → Pairs
  with-first a (outcome bs s) = outcome (go bs) s
    where
    go : List Nat → List (Nat × Nat)
    go []       = []
    go (b ∷ bs) = (a , b) ∷ go bs

  -- What a finished round of the machine says. It has the newest answer first.
  from-state : Nat → State Nat → Pairs
  from-state a (state vs _ ws) = outcome (go vs []) (left-out ws)
    where
    go : List Nat → List (Nat × Nat) → List (Nat × Nat)
    go []       ps = ps
    go (v ∷ vs) ps = go vs ((a , v) ∷ ps)
    left-out : List (Waiting Nat) → Status
    left-out []      = exhausted
    left-out (_ ∷ _) = cut

  -- The fuel of a caller for the second number, from what the first one has left
  whole own-share : Nat → Nat
  whole     _ = n
  own-share m = m

  again : (Nat → Nat) → Pairs
  again fuel = walk (λ m own a → with-first a (search (fuel m) (own ++ δ) u)) n [] δ t

  -- A quota that finishes every round here
  plenty : Nat
  plenty = 1000000

  first-record : (Nat → Nat) → Pairs
  first-record fuel = begin (answers firsts) (status firsts)
    where
    firsts = traced n δ t
    by : Bool → Any u → Trace Nat → Pairs
    by true  r (trace a own m) = from-state a (restored [] (own ++ δ) (page (for-it r)))
    by false r (trace a own m) = from-state a (resume plenty (start (fuel m) (own ++ δ) u))
    go : Any u → List (Trace Nat) → Status → Pairs
    go r []                      s = outcome [] s
    go r (x@(trace a own m) ∷ xs) s = join (by (fits r (fuel m) (own ++ δ)) r x) (go r xs s)
    begin : List (Trace Nat) → Status → Pairs
    begin []                       s = outcome [] s
    begin (x@(trace a own m) ∷ xs) s = shareᴸ (any (fuel m) (keep u (fuel m) (own ++ δ))) λ r → join (by true r x) (go r xs s)

  once-for-all : (Nat → Nat) → Pairs
  once-for-all fuel = shareᴸ (gather (λ _ b → b) n 0 [] δ u) λ r → walk (λ m own a → select (λ _ b → a , b) (fuel m) r) n [] δ t

------------------------------------------------------------------------
-- What is asked of the pairs, the same for every engine

record Sums : Set where
  constructor sums
  field
    whole-so-far : Status
    many first second : Nat

add-up : Pairs → Sums → Sums
add-up (outcome xs s) (sums z a b c) = go xs a b c
  where
  go : List (Nat × Nat) → (a b c : Nat) → Sums
  go []             a b c = sums (both z s) a b c
  go ((x , y) ∷ xs) a b c = primForce (suc a) λ a → primForce (b + x) λ b → primForce (c + y) λ c → go xs a b c

how : Status → String
how exhausted = "exhausted"
how cut       = "cut"

shown : Sums → String
shown (sums z a b c) = primForce a λ a → how z & " " & primShowNat a & " " & primShowNat b & " " & primShowNat c & "\n"

listed : Pairs → String
listed (outcome xs s) = go xs
  where
  go : List (Nat × Nat) → String
  go []             = how s & "\n"
  go ((x , y) ∷ xs) = primShowNat x & "," & primShowNat y & " " & go xs

with-traces : Outcome (Trace (Nat × Nat)) → String
with-traces (outcome xs s) = go xs
  where
  bits : Decisions → String
  bits []              = ""
  bits ((_ , true) ∷ δ)  = "1" & bits δ
  bits ((_ , false) ∷ δ) = "0" & bits δ
  go : List (Trace (Nat × Nat)) → String
  go []                          = how s & "\n"
  go (trace (x , y) own m ∷ xs) = primShowNat x & "," & primShowNat y & ":" & primShowNat m & ":" & bits own & " " & go xs

------------------------------------------------------------------------
-- Requests

-- Every key of the trees ends with `false`, the supply that CA10F's programs start from. These don't.
marks : Nat → ID
marks zero    = true ∷ true ∷ []
marks (suc j) = false ∷ marks j

times : Nat → (Decisions → Pairs) → Decisions → Sums → Sums
times zero    f δ s = s
times (suc j) f δ s = primForce (add-up (f ((marks j , true) ∷ δ)) s) (times j f δ)

lists : Nat → (Decisions → String) → Decisions → String
lists zero    f δ = ""
lists (suc j) f δ = f ((marks j , true) ∷ δ) & lists j f δ

top bottom : List ID → Decisions
top []             = []
top (i ∷ _)        = (i , true) ∷ []
bottom []          = []
bottom (i ∷ [])    = (i , true) ∷ []
bottom (_ ∷ i ∷ is) = bottom (i ∷ is)

before : Char → (t u : Tree Nat) → Maybe Decisions
before 'n' t u = just []
before '1' t u = just (turned (top (keys t)))
  where
  turned : Decisions → Decisions
  turned ((i , _) ∷ _) = (i , false) ∷ []
  turned []            = []
before '2' t u = just (top (keys u))
before '3' t u = just (bottom (keys u))
before _   t u = nothing

engine : Char → Char → (p n : Nat) → Maybe (Decisions → Pairs)
engine 'f' 'w' p n = just λ δ → search n δ (tree independent p)
engine 'k' 'w' p n = just λ δ → Queries.first-record (first-number p) (second-number p) n δ (Queries.own-share (first-number p) (second-number p) n δ)
engine 'p' 'w' p n = just λ δ → pairs n δ (first-number p) (second-number p)
engine 'c' 'w' p n = just λ δ → checked n δ (first-number p) (second-number p)
engine 'f' 'n' p n = just λ δ → Queries.again (first-number p) (second-number p) n δ (Queries.whole (first-number p) (second-number p) n δ)
engine 'k' 'n' p n = just λ δ → Queries.first-record (first-number p) (second-number p) n δ (Queries.whole (first-number p) (second-number p) n δ)
engine 'p' 'n' p n = just λ δ → Queries.once-for-all (first-number p) (second-number p) n δ (Queries.whole (first-number p) (second-number p) n δ)
engine 'f' 't' p n = just λ δ → search n δ (tree full p)
engine 'c' 't' p n = just λ δ → checked n δ (same-first p) (same-second p)
engine _   _   p n = nothing

traces-of : Char → Char → (p n : Nat) → Maybe (Decisions → Outcome (Trace (Nat × Nat)))
traces-of 'f' 'w' p n = just λ δ → traced n δ (tree independent p)
traces-of 'p' 'w' p n = just λ δ → pair-traces n δ (first-number p) (second-number p)
traces-of _   _   p n = nothing

refusal : String
refusal = "not a request\n"

answer : Char → Char → Char → Char → (p n j : Nat) → String
answer e q b d p n j = start-with (by-query q) d
  where
  by-query : Char → Maybe Decisions
  by-query 't' = before b (same-first p) (same-second p)
  by-query _   = before b (first-number p) (second-number p)
  start-with : Maybe Decisions → Char → String
  start-with (just δ) 's' with engine e q p n
  ... | just f  = shown (times j f δ (sums exhausted 0 0 0))
  ... | nothing = refusal
  start-with (just δ) 'l' with engine e q p n
  ... | just f  = lists j (λ ε → listed (f ε)) δ
  ... | nothing = refusal
  start-with (just δ) 't' with traces-of e q p n
  ... | just f  = lists j (λ ε → with-traces (f ε)) δ
  ... | nothing = refusal
  start-with _ _ = refusal

program : String → String
program input = read (primStringToList input)
  where
  three : List Char → Maybe (Nat × (Nat × Nat))
  three cs with number cs
  ... | just (p , ' ' ∷ ds) = second (number ds)
    where
    third : Nat → Maybe Nat → Maybe (Nat × (Nat × Nat))
    third n (just j) = just (p , (n , j))
    third n nothing  = nothing
    second : Maybe (Nat × List Char) → Maybe (Nat × (Nat × Nat))
    second (just (n , ' ' ∷ es)) = third n (last es)
    second _                     = nothing
  ... | _ = nothing
  read : List Char → String
  read (e ∷ q ∷ b ∷ d ∷ ' ' ∷ cs) with three cs
  ... | just (p , (n , j)) = answer e q b d p n j
  ... | nothing            = refusal
  read _ = refusal
