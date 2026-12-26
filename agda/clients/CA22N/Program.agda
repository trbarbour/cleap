{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22N, EXECUTABLE SUPPORT: the measured program, as a function from a request to what is
-- printed. It imports Agda.Builtin.Strict, so no module of the verified core may import it.
-- A request is `<engine><query><before><demand> <p> <n> <times>`, with the limit n:
--
--   engine  f  the search of the whole program
--           s  the client of this step: the source's verdict, then the product or the search
--           c  CA20L's product after its own test, which reads the keys of both trees
--           x  CA21N's client with the verdict yes: one second search, with the whole limit
--           a  every second search anew, with the whole limit
--           v  only turns, as many as `times` says, in turn on this query and on `l`. It prints how often
--              the answer was yes.
--   query   l  `loose p`      b  `beside p`     c  `captured p`     t  `triangle p`
--           o  `wide` with two open arguments drawn apart       u  the same with one drawn argument twice
--   before  n  nothing is decided     1  the first key of the first number is, as `true`
--   demand  s  status, number of pairs, sum of the first numbers and of the second ones
--           l  the pairs in order
--           t  the pairs in order, each with its spare fuel and the bits it decided. `f` and `s` only.
--   times   how often it is all done, each time for a caller with another decision on a key that
--           no tree has. The sums go on, and the lists are printed one after the other.
module CA22N.Program where

open import Kics.Base
open import Kics.Runtime
open import Kics.Types
open import Asking using (number ; last ; _&_)
open import Meaning.Demand using (Ctx ; nat ; _⊗_ ; Exp ; ∅ ; _▸_)
open import CA13I.Keys using (keys)
open import CA13I.Replay using (Trace ; trace ; traced)
open import CA20L.Product using (checked)
open import CA21N.Certified using (Still)
open import CA21N.Client using (again ; shared-once)
open import CA21N.Programs using (wideᴱ)
open import CA21N.Split using (Known ; split)
open import CA22N.Bridge using (source-pairs ; source-traces)
open import CA22N.Controls using (field₁ ; field₂)
open import CA22N.Queries
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Strict using (primForce)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

Pairs : Set
Pairs = Outcome (Nat × Nat)

------------------------------------------------------------------------
-- The queries: a source term, what the caller knows of the arguments, and the program's value

record Query : Set where
  constructor query
  field
    {context} : Ctx
    draws     : Nat
    term      : Exp context (nat ⊗ nat)
    known     : Known context draws
    given     : Nat → Pairᴸ
open Query

queries : Char → Maybe Query
queries 'l' = just (query 0 (source loose) (Still (∅ ▸ nat)) (value loose))
queries 'b' = just (query 0 (source beside) (Still (∅ ▸ nat)) (value beside))
queries 'c' = just (query 0 (source captured) (Still (∅ ▸ nat)) (value captured))
queries 't' = just (query 0 (source triangle) (Still (∅ ▸ nat)) (value triangle))
queries 'o' = just (query 2 wideᴱ apart-known apart-value)
queries 'u' = just (query 2 wideᴱ same-known same-value)
queries _   = nothing

asked : Query → Bool
asked q = split (draws q) (term q) (known q)

engine : Char → Query → (p n : Nat) → Maybe (Decisions → Pairs)
engine 'f' q p n = just (shareᴸ (observePair (given q p)) λ w δ → search n δ w)
engine 's' q p n = just (shareᴸ (given q p) λ t δ → source-pairs (asked q) n δ t)
engine 'c' q p n = just (shareᴸ (given q p) λ t δ → checked n δ (field₁ t) (field₂ t))
engine 'x' q p n = just (shareᴸ (given q p) λ t δ → shared-once n n δ (field₁ t) (field₂ t))
engine 'a' q p n = just (shareᴸ (given q p) λ t δ → again n n δ (field₁ t) (field₂ t))
engine _   q p n = nothing

traces-of : Char → Query → (p n : Nat) → Maybe (Decisions → Outcome (Trace (Nat × Nat)))
traces-of 'f' q p n = just (shareᴸ (observePair (given q p)) λ w δ → traced n δ w)
traces-of 's' q p n = just (shareᴸ (given q p) λ t δ → source-traces (asked q) n δ t)
traces-of _   q p n = nothing

-- `j` turns, one after the other. Two queries take turns, so that none can be kept for the
-- next one. It counts how often `q` got a yes.
turns : Nat → (q r : Query) → Nat → Nat
turns zero    q r yes = yes
turns (suc j) q r yes = by (asked q)
  where
  by : Bool → Nat
  by true  = primForce (suc yes) (turns j r q)
  by false = turns j r q yes

------------------------------------------------------------------------
-- What is asked of the result, the same for every engine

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

-- The keys of the queries end with `false`, `false true` or `false true true`: these are the supplies
-- that their parts start from. The marks end with three times `true`.
marks : Nat → ID
marks zero    = true ∷ true ∷ true ∷ []
marks (suc j) = false ∷ marks j

times : Nat → (Decisions → Pairs) → Decisions → Sums → Sums
times zero    f δ s = s
times (suc j) f δ s = primForce (add-up (f ((marks j , true) ∷ δ)) s) (times j f δ)

lists : Nat → (Decisions → String) → Decisions → String
lists zero    f δ = ""
lists (suc j) f δ = f ((marks j , true) ∷ δ) & lists j f δ

before : Char → Tree Nat → Maybe Decisions
before 'n' t = just []
before '1' t = just (top (keys t))
  where
  top : List ID → Decisions
  top []      = []
  top (i ∷ _) = (i , true) ∷ []
before _   t = nothing

refusal : String
refusal = "not a request\n"

answer : Char → Char → Char → Char → (p n j : Nat) → String
answer e q b d p n j = start-with e (queries q) d
  where
  sums-with : Maybe (Decisions → Pairs) → Maybe Decisions → String
  sums-with (just f) (just δ) = shown (times j f δ (sums exhausted 0 0 0))
  sums-with _        _        = refusal
  list-with : Maybe (Decisions → Pairs) → Maybe Decisions → String
  list-with (just f) (just δ) = lists j (λ ε → listed (f ε)) δ
  list-with _        _        = refusal
  trace-with : Maybe (Decisions → Outcome (Trace (Nat × Nat))) → Maybe Decisions → String
  trace-with (just f) (just δ) = lists j (λ ε → with-traces (f ε)) δ
  trace-with _        _        = refusal
  counted : Maybe Query → Query → String
  counted (just r) u = primShowNat (turns j u r 0) & "\n"
  counted nothing  u = refusal
  start-with : Char → Maybe Query → Char → String
  start-with 'v' (just u) _   = counted (queries 'l') u
  start-with e   (just u) 's' = sums-with (engine e u p n) (before b (field₁ (given u p)))
  start-with e   (just u) 'l' = list-with (engine e u p n) (before b (field₁ (given u p)))
  start-with e   (just u) 't' = trace-with (traces-of e u p n) (before b (field₁ (given u p)))
  start-with _   _        _   = refusal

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
