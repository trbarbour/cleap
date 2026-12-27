{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26N, EXECUTABLE SUPPORT: the measured program, as a function from a request to what is
-- printed. It imports Agda.Builtin.Strict, so no module of the verified core may import it.
-- A request is `<engine><query><before><demand> <p> <n> <l> <times>`, with the limit n:
--
--   engine  f  the search of the pair
--           a  the ordinary search of the second tree at each success of the first one
--           s  CA24N's records in scope, whatever their size
--           b  this step's: a record gets no more than l entries, or it is given up
--           g  CA13A's stream of the pair     n  the ordinary search at each success, as a stream
--           B  as `b`, but as a stream
--   query   l c t e r d  CA24N's shapes: loose, captured, triangle, common-first, common-last, more-each-time
--           b  the first tree of `common-last`, and a second one with p keys of its own and a single
--              answer, the last one
--   before  n  nothing is decided     0 1  the first key of the first tree is, as `false` or `true`
--   demand  s  status, number of pairs, sum of the first numbers and of the second ones
--           l  the pairs in order            1  the first pair only, added up
--           t  the pairs in order, each with its spare fuel and the bits it decided. Only with
--              `f`, `s` and `b`.
--           e  how many entries are made, those of the records that are given up included. Only with `b`.
--   times   how often it is all done, each time for a caller with another decision on a key that
--           no tree has. The sums go on, and the lists are printed one after the other.
module CA26N.Program where

open import Kics.Base
open import Kics.Runtime
open import Asking using (number ; last ; _&_)
open import CA13A.Stream using (Stream ; yield ; done ; final) renaming (walk to stream-on)
open import CA13I.Keys using (keys)
open import CA13I.Replay using (Trace ; trace ; traced)
open import CA19L.Query using (first-number ; second-number)
open import CA20L.Priced using (walk ; values)
open import CA20L.Product using (pair)
open import CA23R.Streams using (through)
open import CA24N.Reach using (module Reached-pairs ; module Reached-traces)
open import CA24N.Shapes
open import CA26N.Flow using (in-flow)
open import CA26N.Scoped using (module Limited-pairs ; module Limited-traces)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Strict using (primForce)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

Pairs-found : Set
Pairs-found = Outcome (Nat × Nat)

-- Only the last way has an answer.
lonely : List ID → Tree Nat
lonely []       = ret 7
lonely (i ∷ is) = choice i (nowhere is) (lonely is)
  where
  nowhere : List ID → Tree Nat
  nowhere []       = fail
  nowhere (i ∷ is) = choice i (nowhere is) (nowhere is)

trees : Char → Nat → Maybe (Tree Nat × Tree Nat)
trees 'l' p = just (first-number p , second-number p)
trees 'c' p = just (captured p)
trees 't' p = just (triangle p)
trees 'e' p = just (common-first p)
trees 'r' p = just (common-last p)
trees 'd' p = just (more-each-time p)
trees 'b' p = just (fst (common-last p) , lonely (second-own p))
trees _   p = nothing

-- The answers can be read before the status is known.
collected : {A : Set} → Stream A → Outcome A
collected s = outcome (all-of s) (final s)
  where
  all-of : Stream _ → List _
  all-of (yield x s) = x ∷ all-of s
  all-of (done _)    = []

engine : Char → (t u : Tree Nat) (n l : Nat) → Maybe (Decisions → Pairs-found)
engine 'f' t u n l = just (shareᴸ (pair t u) λ w δ → search n δ w)
engine 'a' t u n l = just λ δ → walk (λ m own x → walk (λ k o y → values k o (x , y)) m [] (own ++ δ) u) n [] δ t
engine 's' t u n l = just λ δ → Reached-pairs.in-scope n δ t u
engine 'b' t u n l = just λ δ → Limited-pairs.in-scope l n δ t u
engine 'g' t u n l = just (shareᴸ (pair t u) λ w δ → collected (stream-on n δ w exhausted done))
engine 'n' t u n l = just λ δ → collected (through (λ m ε x → through (λ _ _ y p next → yield (x , y) (next p)) m ε u) n δ t exhausted done)
engine 'B' t u n l = just λ δ → collected (in-flow l n δ t u)
engine _   t u n l = nothing

traces-of : Char → (t u : Tree Nat) (n l : Nat) → Maybe (Decisions → Outcome (Trace (Nat × Nat)))
traces-of 'f' t u n l = just (shareᴸ (pair t u) λ w δ → traced n δ w)
traces-of 's' t u n l = just λ δ → Reached-traces.in-scope n δ t u
traces-of 'b' t u n l = just λ δ → Limited-traces.in-scope l n δ t u
traces-of _   t u n l = nothing

entries-of : Char → (t u : Tree Nat) (n l : Nat) → Maybe (Decisions → Nat)
entries-of 'b' t u n l = just λ δ → Limited-pairs.in-scope-cost l n δ t u
entries-of _   t u n l = nothing

-- The first pair. Neither the others nor the status are looked at.
first-one : Pairs-found → Pairs-found
first-one o = outcome (only (answers o)) exhausted
  where
  only : List (Nat × Nat) → List (Nat × Nat)
  only []      = []
  only (x ∷ _) = x ∷ []

record Sums : Set where
  constructor sums
  field
    whole-so-far : Status
    many first second : Nat

add-up : Pairs-found → Sums → Sums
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

listed : Pairs-found → String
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

-- The keys of the generated trees end with `false`, and those of the others with `false true`.
marks : Nat → ID
marks zero    = true ∷ true ∷ []
marks (suc j) = false ∷ marks j

times : Nat → (Decisions → Pairs-found) → Decisions → Sums → Sums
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

answer : Char → Char → Char → Char → (p n l j : Nat) → String
answer e q b d p n l j = start-with (trees q p) d
  where
  sums-with : Maybe (Decisions → Pairs-found) → Maybe Decisions → String
  sums-with (just f) (just δ) = shown (times j f δ (sums exhausted 0 0 0))
  sums-with _        _        = refusal
  list-with : Maybe (Decisions → Pairs-found) → Maybe Decisions → String
  list-with (just f) (just δ) = lists j (λ ε → listed (f ε)) δ
  list-with _        _        = refusal
  trace-with : Maybe (Decisions → Outcome (Trace (Nat × Nat))) → Maybe Decisions → String
  trace-with (just f) (just δ) = lists j (λ ε → with-traces (f ε)) δ
  trace-with _        _        = refusal
  entries-with : Maybe (Decisions → Nat) → Maybe Decisions → String
  entries-with (just f) (just δ) = lists j (λ ε → primShowNat (f ε) & "\n") δ
  entries-with _        _        = refusal
  start-with : Maybe (Tree Nat × Tree Nat) → Char → String
  start-with (just (t , u)) 's' = sums-with (engine e t u n l) (before b t)
  start-with (just (t , u)) '1' = sums-with (firsts (engine e t u n l)) (before b t)
    where
    firsts : Maybe (Decisions → Pairs-found) → Maybe (Decisions → Pairs-found)
    firsts (just f) = just λ δ → first-one (f δ)
    firsts nothing  = nothing
  start-with (just (t , u)) 'l' = list-with (engine e t u n l) (before b t)
  start-with (just (t , u)) 't' = trace-with (traces-of e t u n l) (before b t)
  start-with (just (t , u)) 'e' = entries-with (entries-of e t u n l) (before b t)
  start-with _              _   = refusal

program : String → String
program input = read (primStringToList input)
  where
  numbers : Nat → List Char → Maybe (List Nat)
  numbers zero    cs = one-more (last cs)
    where
    one-more : Maybe Nat → Maybe (List Nat)
    one-more (just n) = just (n ∷ [])
    one-more nothing  = nothing
  numbers (suc k) cs = one-of (number cs)
    where
    put : Nat → Maybe (List Nat) → Maybe (List Nat)
    put n (just ns) = just (n ∷ ns)
    put n nothing   = nothing
    one-of : Maybe (Nat × List Char) → Maybe (List Nat)
    one-of (just (n , ' ' ∷ ds)) = put n (numbers k ds)
    one-of _                     = nothing
  serve : (e q b d : Char) → Maybe (List Nat) → String
  serve e q b d (just (p ∷ n ∷ l ∷ j ∷ [])) = answer e q b d p n l j
  serve e q b d _                           = refusal
  read : List Char → String
  read (e ∷ q ∷ b ∷ d ∷ ' ' ∷ cs) = serve e q b d (numbers 3 cs)
  read _                          = refusal
