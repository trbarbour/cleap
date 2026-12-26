{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23K, EXECUTABLE SUPPORT: the measured program, as a function from a request to what is
-- printed. It imports Agda.Builtin.Strict, so no module of the verified core may import it.
-- A request is `<engine><query><before><demand> <p> <n> <looks> <compares> <last>`. `n` is the
-- limit of the search, and the two budgets are the test's. Only the engine `b` reads them.
--
--   engine  f  the search of the pair
--           c  CA20L's product after its own test, which has no budget
--           b  this step: the product if the test finds the trees apart within its budgets
--           s  the product after CA21N's yes from the source, without a test. Only the query `w`.
--   query   w  the two generated numbers of CA10F's `loose p`, with no key in common
--           t  those of `triangle p`. The second one reads the keys of the first.
--           d  two lines of p splits, with no key in common
--           l  the same, but the second line ends with a split on the first line's top key
--           v  a line of 3 splits, and a full tree of depth p with a key of its own at every split
--   before  n  nothing is decided     1, 2  the top key of the first or of the second tree is, as `true`
--   demand  s  status, number of pairs, sum of the first numbers and of the second ones
--           l  the pairs in order
--           t  the pairs in order, each with its spare fuel and the bits it decided. Not with `c`.
--           1  at most `last` pairs, and the status if the end was seen. Here `f` is CA13A's stream.
--           i  the finding of the test, with what is left of the budgets. Only `b`.
--   last    for `1` the number of pairs. Otherwise how often it is all done, each time for a
--           caller with another decision on a key that no tree has.
module CA23K.Program where

open import Kics.Base
open import Kics.Runtime
open import Asking using (number ; last ; _&_)
open import CA13A.Stream using (Taken ; taken ; take)
open import CA13I.Replay using (Trace ; trace ; traced)
open import CA19L.Query using (first-number ; second-number ; same-first ; same-second)
open import CA20L.Product using (pair ; checked)
open import CA23K.Bounded
open import CA23K.Inspect using (Finding ; apart ; common ; no-looks ; no-compares ; inspect)
open import CA23K.Shapes using (line ; late ; wide)
open import CA23K.Source using (loose-pairs ; loose-traces)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Strict using (primForce)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

Pairs-of Traces-of : Set
Pairs-of  = Outcome (Nat × Nat)
Traces-of = Outcome (Trace (Nat × Nat))

record Request : Set where
  constructor request
  field
    engine query : Char
    size limit looks compares : Nat

------------------------------------------------------------------------
-- The queries

trees : Char → Nat → Maybe (Tree Nat × Tree Nat)
trees 'w' p = just (first-number p , second-number p)
trees 't' p = just (same-first p , same-second p)
trees 'd' p = just (line true p , line false p)
trees 'l' p = just (line true p , late p)
trees 'v' p = just (line true 3 , wide p)
trees _   p = nothing

pairs-by : Request → (t u : Tree Nat) → Maybe (Decisions → Pairs-of)
pairs-by (request 'f' q p n b c)   t u = just (shareᴸ (pair t u) λ w δ → search n δ w)
pairs-by (request 'c' q p n b c)   t u = just λ δ → checked n δ t u
pairs-by (request 'b' q p n b c)   t u = just λ δ → Pairs.bounded b c n δ t u
pairs-by (request 's' 'w' p n b c) t u = just λ δ → loose-pairs b c p n δ
pairs-by _                         t u = nothing

traces-by : Request → (t u : Tree Nat) → Maybe (Decisions → Traces-of)
traces-by (request 'f' q p n b c)   t u = just (shareᴸ (pair t u) λ w δ → traced n δ w)
traces-by (request 'b' q p n b c)   t u = just λ δ → Traces.bounded b c n δ t u
traces-by (request 's' 'w' p n b c) t u = just λ δ → loose-traces b c p n δ
traces-by _                         t u = nothing

first-by : Request → Nat → (t u : Tree Nat) → Maybe (Decisions → Taken (Nat × Nat))
first-by (request 'f' q p n b c)   k t u = just λ δ → take k (streamed n δ (pair t u))
first-by (request 'c' q p n b c)   k t u = just λ δ → take k (as-stream (checked n δ t u))
first-by (request 'b' q p n b c)   k t u = just λ δ → first-pairs k b c n δ t u
first-by (request 's' 'w' p n b c) k t u = just λ δ → take k (as-stream (loose-pairs b c p n δ))
first-by _                         k t u = nothing

------------------------------------------------------------------------
-- What is printed

record Sums : Set where
  constructor sums
  field
    whole-so-far : Status
    many first second : Nat

add-up : Pairs-of → Sums → Sums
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

then-say : List (Nat × Nat) → String → String
then-say []             e = e & "\n"
then-say ((x , y) ∷ xs) e = primShowNat x & "," & primShowNat y & " " & then-say xs e

listed : Pairs-of → String
listed (outcome xs s) = then-say xs (how s)

first-listed : Taken (Nat × Nat) → String
first-listed (taken xs (just s)) = then-say xs (how s)
first-listed (taken xs nothing)  = then-say xs "more"

with-traces : Traces-of → String
with-traces (outcome xs s) = go xs
  where
  bits : Decisions → String
  bits []              = ""
  bits ((_ , true) ∷ δ)  = "1" & bits δ
  bits ((_ , false) ∷ δ) = "0" & bits δ
  go : List (Trace (Nat × Nat)) → String
  go []                          = how s & "\n"
  go (trace (x , y) own m ∷ xs) = primShowNat x & "," & primShowNat y & ":" & primShowNat m & ":" & bits own & " " & go xs

said : Finding → String
said (apart b c)     = "apart " & primShowNat b & " " & primShowNat c & "\n"
said (common _ b c)  = "common " & primShowNat b & " " & primShowNat c & "\n"
said (no-looks c)    = "no-looks " & primShowNat c & "\n"
said (no-compares b) = "no-compares " & primShowNat b & "\n"

------------------------------------------------------------------------
-- Requests

-- Every key of the trees ends with `false`. These don't.
marks : Nat → ID
marks zero    = true ∷ true ∷ []
marks (suc j) = false ∷ marks j

times : Nat → (Decisions → Pairs-of) → Decisions → Sums → Sums
times zero    f δ s = s
times (suc j) f δ s = primForce (add-up (f ((marks j , true) ∷ δ)) s) (times j f δ)

lists : Nat → (Decisions → String) → Decisions → String
lists zero    f δ = ""
lists (suc j) f δ = f ((marks j , true) ∷ δ) & lists j f δ

before : Char → (t u : Tree Nat) → Maybe Decisions
before 'n' t u = just []
before '1' t u = just (top t)
  module Before where
  top : Tree Nat → Decisions
  top (choice i _ _) = (i , true) ∷ []
  top _              = []
before '2' t u = just (Before.top t u u)
before _   t u = nothing

refusal : String
refusal = "not a request\n"

answer : Request → Char → Char → Nat → String
answer r@(request e q p n b c) w d j = start (trees q p)
  where
  say : {X : Set} → Maybe (Decisions → X) → ((Decisions → X) → Decisions → String) → Maybe Decisions → String
  say (just f) out (just δ) = out f δ
  say _        out _        = refusal
  finding : Char → (t u : Tree Nat) → String
  finding 'b' t u = said (inspect b c t u)
  finding _   t u = refusal
  by-demand : Char → (t u : Tree Nat) → Maybe Decisions → String
  by-demand 's' t u δ = say (pairs-by r t u) (λ f δ → shown (times j f δ (sums exhausted 0 0 0))) δ
  by-demand 'l' t u δ = say (pairs-by r t u) (λ f → lists j λ ε → listed (f ε)) δ
  by-demand 't' t u δ = say (traces-by r t u) (λ f → lists j λ ε → with-traces (f ε)) δ
  by-demand '1' t u δ = say (first-by r j t u) (λ f δ → first-listed (f δ)) δ
  by-demand 'i' t u δ = finding e t u
  by-demand _   t u δ = refusal
  start : Maybe (Tree Nat × Tree Nat) → String
  start (just (t , u)) = by-demand d t u (before w t u)
  start nothing        = refusal

program : String → String
program input = read (primStringToList input)
  where
  numbers : Nat → List Char → Maybe (List Nat)
  numbers zero    cs = one-more [] (last cs)
    where
    one-more : List Nat → Maybe Nat → Maybe (List Nat)
    one-more ns (just n) = just (n ∷ ns)
    one-more ns nothing  = nothing
  numbers (suc k) cs = one-of (number cs)
    where
    put : Nat → Maybe (List Nat) → Maybe (List Nat)
    put n (just ns) = just (n ∷ ns)
    put n nothing   = nothing
    one-of : Maybe (Nat × List Char) → Maybe (List Nat)
    one-of (just (n , ' ' ∷ ds)) = put n (numbers k ds)
    one-of _                     = nothing
  serve : (e q w d : Char) → Maybe (List Nat) → String
  serve e q w d (just (p ∷ n ∷ b ∷ c ∷ j ∷ [])) = answer (request e q p n b c) w d j
  serve e q w d _                               = refusal
  read : List Char → String
  read (e ∷ q ∷ w ∷ d ∷ ' ' ∷ cs) = serve e q w d (numbers 4 cs)
  read _                          = refusal
