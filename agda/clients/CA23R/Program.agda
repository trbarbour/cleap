{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23R, EXECUTABLE SUPPORT: the measured program, as a function from a request to what is
-- printed. It imports Agda.Builtin.Strict, so no module of the verified core may import it.
-- A request is `<engine><query><more><before><demand> <p> <n> <times>`, with the limit n:
--
--   engine  f  the runtime's search of the whole tree, third search included
--           g  CA13A's stream of the same tree
--           p  CA22J's product as a stream, whatever the source says. It is right only after a yes.
--           s  the client of this step: the source, and the search after a no
--           o  the source, and after a no one check of both trees
--           e  the source, and after a no a check at each first success
--           O E  as `o` and `e`, but the source isn't asked
--           T  as `O`, but the check is made before the first answer
--   query   l b c t o u  CA22N's: loose, beside, captured, triangle, and `wide` with two arguments or one
--   more    c  a coin below every pair       d  a number below the sum of the two
--   before  n  nothing is decided     0 1  the first key of the first number is, as `false` or `true`
--   demand  s  status, number of answers, the sum of their first parts and of their second ones
--           l  the answers in order
--           1  the first answer only, added up      h  the first two thousand
--           t  the pairs in order, each with its spare fuel and the bits it decided, and no third search
--   times   how often it is all done, each time for a caller with another decision on a key that no tree has
module CA23R.Program where

open import Kics.Base
open import Kics.Runtime
open import Kics.Types hiding (pair)
open import Asking using (number ; last ; _&_)
open import Meaning.Demand using (Ctx ; nat ; _⊗_ ; Exp ; ∅ ; _▸_)
open import CA13A.Stream using (Stream ; yield ; done ; walk ; take ; front)
open import CA13I.Keys using (keys)
open import CA13I.Replay using (Trace ; trace)
open import CA21N.Certified using (Still)
open import CA21N.Programs using (wideᴱ)
open import CA21N.Split using (Known ; split)
open import CA22J.Flow using (flowing)
open import CA22J.Sums using (below-sum)
open import CA22K.Condition using (trimmed)
open import CA22K.Tests using (settled)
open import CA22N.Controls using (field₁ ; field₂)
open import CA22N.Queries
open import CA23R.Queries
open import CA23R.Routes
open import CA23R.Serve
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Strict using (primForce)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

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

mores : Char → Maybe More
mores 'c' = just cheap
mores 'd' = just dear
mores _   = nothing

asked : Query → Bool
asked q = split (draws q) (term q) (known q)

-- How an engine hands its answers over
data Given : Set where
  finished : Outcome (Nat × Nat) → Given
  by-one   : Stream (Nat × Nat) → Given

-- Each engine makes its trees once and keeps them for all repetitions. The third tree is made
-- once too, for every engine.
engine : Char → Query → More → (p n : Nat) → Maybe (Decisions → Given)
engine e q m p n = shareᴸ (given q p) λ t → shareᴸ (third-tree m t) λ r → pick e t r
  where
  routes : (Decisions → Bool) → Check → Pairᴸ → Tree Nat → Maybe (Decisions → Given)
  routes yes c t r = just λ δ → by-one (Joined.routed (going-on (below-sum r)) (yes δ) c n δ t)
  pick : Char → Pairᴸ → Tree Nat → Maybe (Decisions → Given)
  pick 'f' t r = just (shareᴸ (observePair t >>=ᵀ below-sum r) λ w δ → finished (search n δ w))
  pick 'g' t r = just (shareᴸ (observePair t >>=ᵀ below-sum r) λ w δ → by-one (walk n δ w exhausted done))
  pick 'p' t r = just λ δ → by-one (flowing (below-sum r) n δ (field₁ t) (field₂ t))
  pick 's' t r = routes (λ _ → asked q) no-check t r
  pick 'o' t r = routes (λ _ → asked q) one-check t r
  pick 'e' t r = routes (λ _ → asked q) each-time t r
  pick 'O' t r = routes (λ _ → false) one-check t r
  pick 'E' t r = routes (λ _ → false) each-time t r
  pick 'T' t r = just λ δ → by-one (shareᴸ (trimmed n δ (field₂ t)) λ v → shareᴸ (settled δ (trimmed n δ (field₁ t)) v) λ c →
    Engine.at-once (going-on (below-sum r)) (λ _ → c) n δ (field₁ t) (field₂ t) v)
  pick _   t r = nothing

states : Char → Query → (p n : Nat) → Maybe (Decisions → Stream (Trace (Nat × Nat)))
states 's' q p n = just (shareᴸ (given q p) λ t δ → Joined.routed tracing (asked q) no-check n δ t)
states 'o' q p n = just (shareᴸ (given q p) λ t δ → Joined.routed tracing (asked q) one-check n δ t)
states 'e' q p n = just (shareᴸ (given q p) λ t δ → Joined.routed tracing (asked q) each-time n δ t)
states 'O' q p n = just (shareᴸ (given q p) λ t δ → Joined.routed tracing false one-check n δ t)
states 'E' q p n = just (shareᴸ (given q p) λ t δ → Joined.routed tracing false each-time n δ t)
states _   q p n = nothing

------------------------------------------------------------------------
-- What is asked of the result, the same for every engine

record Sums : Set where
  constructor sums-of
  field
    whole-so-far : Status
    many first second : Nat

add-up : Given → Sums → Sums
add-up o (sums-of z a b c) = from o
  where
  one : Nat × Nat → (Nat → Nat → Nat → Sums) → (a b c : Nat) → Sums
  one (x , y) then a b c = primForce (suc a) λ a → primForce (b + x) λ b → primForce (c + y) λ c → then a b c
  all : List (Nat × Nat) → Status → (a b c : Nat) → Sums
  all []       s a b c = sums-of (both z s) a b c
  all (v ∷ vs) s       = one v (all vs s)
  one-by-one : Stream (Nat × Nat) → (a b c : Nat) → Sums
  one-by-one (yield v s)       = one v (one-by-one s)
  one-by-one (done s)    a b c = sums-of (both z s) a b c
  from : Given → Sums
  from (finished (outcome vs s)) = all vs s a b c
  from (by-one s)                = one-by-one s a b c

-- The first `j` answers. Neither the others nor the status are looked at.
first-few : Nat → Given → Given
first-few j (finished o) = finished (outcome (few j (answers o)) exhausted)
  where
  few : Nat → List (Nat × Nat) → List (Nat × Nat)
  few zero    xs       = []
  few (suc j) []       = []
  few (suc j) (x ∷ xs) = x ∷ few j xs
first-few j (by-one s)   = finished (outcome (front (take j s)) exhausted)

how : Status → String
how exhausted = "exhausted"
how cut       = "cut"

shown : Sums → String
shown (sums-of z a b c) = primForce a λ a → how z & " " & primShowNat a & " " & primShowNat b & " " & primShowNat c & "\n"

listed : Given → String
listed (by-one s) = go s
  where
  go : Stream (Nat × Nat) → String
  go (yield (x , y) s) = primShowNat x & "," & primShowNat y & " " & go s
  go (done p)          = how p & "\n"
listed (finished (outcome xs s)) = go xs
  where
  go : List (Nat × Nat) → String
  go []             = how s & "\n"
  go ((x , y) ∷ xs) = primShowNat x & "," & primShowNat y & " " & go xs

-- All decisions of the place are shown, the caller's too.
with-states : Stream (Trace (Nat × Nat)) → String
with-states (yield (trace (x , y) ε m) s) = primShowNat x & "," & primShowNat y & ":" & primShowNat m & ":" & bits ε & " " & with-states s
  where
  bits : Decisions → String
  bits []                = ""
  bits ((_ , true) ∷ δ)  = "1" & bits δ
  bits ((_ , false) ∷ δ) = "0" & bits δ
with-states (done p) = how p & "\n"

------------------------------------------------------------------------
-- Requests

-- The keys of the queries end with `false`, `false true` or `false true true`, and those of the
-- third search with four times `true`. These end with three times `true` and have `false` before it, or nothing.
marks : Nat → ID
marks zero    = true ∷ true ∷ true ∷ []
marks (suc j) = false ∷ marks j

times : Nat → (Decisions → Given) → Decisions → Sums → Sums
times zero    f δ s = s
times (suc j) f δ s = primForce (add-up (f ((marks j , true) ∷ δ)) s) (times j f δ)

lists : Nat → (Decisions → String) → Decisions → String
lists zero    f δ = ""
lists (suc j) f δ = f ((marks j , true) ∷ δ) & lists j f δ

before : Char → Tree Nat → Maybe Decisions
before c t = go c
  where
  top : Bool → List ID → Decisions
  top b []      = []
  top b (i ∷ _) = (i , b) ∷ []
  go : Char → Maybe Decisions
  go 'n' = just []
  go '0' = just (top false (keys t))
  go '1' = just (top true (keys t))
  go _   = nothing

refusal : String
refusal = "not a request\n"

answer : Char → Char → Char → Char → Char → (p n j : Nat) → String
answer e q m b d p n j = start (queries q) (mores m)
  where
  go : Maybe (Decisions → Given) → Maybe Decisions → Char → String
  go (just f) (just δ) 's' = shown (times j f δ (sums-of exhausted 0 0 0))
  go (just f) (just δ) '1' = shown (times j (λ ε → first-few 1 (f ε)) δ (sums-of exhausted 0 0 0))
  go (just f) (just δ) 'h' = shown (times j (λ ε → first-few 2000 (f ε)) δ (sums-of exhausted 0 0 0))
  go (just f) (just δ) 'l' = lists j (λ ε → listed (f ε)) δ
  go _        _        _   = refusal
  with-each : Maybe (Decisions → Stream (Trace (Nat × Nat))) → Maybe Decisions → String
  with-each (just f) (just δ) = lists j (λ ε → with-states (f ε)) δ
  with-each _        _        = refusal
  by : Char → Query → More → String
  by 't' u k = with-each (states e u p n) (before b (field₁ (given u p)))
  by d   u k = go (engine e u k p n) (before b (field₁ (given u p))) d
  start : Maybe Query → Maybe More → String
  start (just u) (just k) = by d u k
  start _        _        = refusal

program : String → String
program input = read (primStringToList input)
  where
  three : List Char → Maybe (Nat × (Nat × Nat))
  three cs with number cs
  ... | just (p , ' ' ∷ ds) = second (number ds)
    where
    third-one : Nat → Maybe Nat → Maybe (Nat × (Nat × Nat))
    third-one n (just j) = just (p , (n , j))
    third-one n nothing  = nothing
    second : Maybe (Nat × List Char) → Maybe (Nat × (Nat × Nat))
    second (just (n , ' ' ∷ es)) = third-one n (last es)
    second _                     = nothing
  ... | _ = nothing
  read : List Char → String
  read (e ∷ q ∷ m ∷ b ∷ d ∷ ' ' ∷ cs) with three cs
  ... | just (p , (n , j)) = answer e q m b d p n j
  ... | nothing            = refusal
  read _ = refusal
