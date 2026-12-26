{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24N, EXECUTABLE SUPPORT: the measured program, as a function from a request to what is
-- printed. It imports Agda.Builtin.Strict, so no module of the verified core may import it.
-- A request is `<engine><query><before><demand> <p> <n> <times>`, with the limit n:
--
--   engine  f  the search of the pair
--           o  CA20L's product. It is right only where no key is common, and here it isn't tested.
--           b  CA22K's product after one test before the search     g  CA22K's, with a test at each first success
--           s  a record in scope, of the decisions on keys of the second tree
--           S  the same, with every decision noted down, so that each success has a record of its own
--           x  a store: the same fuel and the same decisions on keys of the second tree
--           X  a store: the same fuel and the same decisions altogether
--           k  a store: no more fuel, and the same decisions on keys of the second tree
--           1  the same as `k`, but only the newest record is kept
--   query   l  CA10F's `loose p`      c  `captured p`     t  `triangle p`
--           e  `common-first p`       r  `common-last p`
--   before  n  nothing is decided     0 1  the first key of the first tree is, as `false` or `true`
--   demand  s  status, number of pairs, sum of the first numbers and of the second ones
--           l  the pairs in order
--           t  the pairs in order, each with its spare fuel and the bits it decided. Not with `o`.
--           n  how many records are in the store at the end. Only with `x`, `X`, `k` and `1`.
--   times   how often it is all done, each time for a caller with another decision on a key that
--           no tree has. The sums go on, and the lists are printed one after the other.
module CA24N.Program where

open import Kics.Base
open import Kics.Runtime
open import Asking using (number ; last ; _&_)
open import CA13I.Keys using (keys ; known)
open import CA13I.Replay using (Trace ; trace ; traced)
open import CA19L.Query using (first-number ; second-number)
open import CA20L.Product using (pair ; pairs)
open import CA22K.Tests using (checked-pairs ; guarded-pairs ; checked-traces ; guarded-traces ; distinct)
open import CA24N.Reuse
open import CA24N.Shapes
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Strict using (primForce)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

Pairs-found : Set
Pairs-found = Outcome (Nat × Nat)

trees : Char → Nat → Maybe (Tree Nat × Tree Nat)
trees 'l' p = just (first-number p , second-number p)
trees 'c' p = just (captured p)
trees 't' p = just (triangle p)
trees 'e' p = just (common-first p)
trees 'r' p = just (common-last p)
trees _   p = nothing

-- More room than any request here can fill
unbounded : Nat
unbounded = 1000000000

-- The keys of the second tree are collected once for a search. The function is `its-keys u`.
collected : {R : Set} → Tree Nat → ((ID → Bool) → R) → R
collected u go = shareᴸ (distinct u) λ ks → go (λ i → known i ks)

engine : Char → (t u : Tree Nat) (n : Nat) → Maybe (Decisions → Pairs-found)
engine 'f' t u n = just (shareᴸ (pair t u) λ w δ → search n δ w)
engine 'o' t u n = just λ δ → pairs n δ t u
engine 'b' t u n = just λ δ → checked-pairs n δ t u
engine 'g' t u n = just λ δ → guarded-pairs n δ t u
engine 's' t u n = just λ δ → collected u λ relevant → Pairs.by-scope relevant n δ t u
engine 'S' t u n = just λ δ → Pairs.by-scope everything n δ t u
engine 'x' t u n = just λ δ → collected u λ relevant → Pairs.by-store relevant same-fuel unbounded n δ t u λ o _ → o
engine 'X' t u n = just λ δ → Pairs.by-store everything same-fuel unbounded n δ t u λ o _ → o
engine 'k' t u n = just λ δ → collected u λ relevant → Pairs.by-store relevant less-fuel unbounded n δ t u λ o _ → o
engine '1' t u n = just λ δ → collected u λ relevant → Pairs.by-store relevant less-fuel 1 n δ t u λ o _ → o
engine _   t u n = nothing

traces-of : Char → (t u : Tree Nat) (n : Nat) → Maybe (Decisions → Outcome (Trace (Nat × Nat)))
traces-of 'f' t u n = just (shareᴸ (pair t u) λ w δ → traced n δ w)
traces-of 'b' t u n = just λ δ → checked-traces n δ t u
traces-of 'g' t u n = just λ δ → guarded-traces n δ t u
traces-of 's' t u n = just λ δ → collected u λ relevant → Traces.by-scope relevant n δ t u
traces-of 'S' t u n = just λ δ → Traces.by-scope everything n δ t u
traces-of 'x' t u n = just λ δ → collected u λ relevant → Traces.by-store relevant same-fuel unbounded n δ t u λ o _ → o
traces-of 'X' t u n = just λ δ → Traces.by-store everything same-fuel unbounded n δ t u λ o _ → o
traces-of 'k' t u n = just λ δ → collected u λ relevant → Traces.by-store relevant less-fuel unbounded n δ t u λ o _ → o
traces-of '1' t u n = just λ δ → collected u λ relevant → Traces.by-store relevant less-fuel 1 n δ t u λ o _ → o
traces-of _   t u n = nothing

count-of : {X : Set} → List X → Nat
count-of []       = 0
count-of (_ ∷ xs) = suc (count-of xs)

records-of : Char → (t u : Tree Nat) (n : Nat) → Maybe (Decisions → Nat)
records-of 'x' t u n = just λ δ → collected u λ relevant → Pairs.by-store relevant same-fuel unbounded n δ t u λ _ s → count-of s
records-of 'X' t u n = just λ δ → Pairs.by-store everything same-fuel unbounded n δ t u λ _ s → count-of s
records-of 'k' t u n = just λ δ → collected u λ relevant → Pairs.by-store relevant less-fuel unbounded n δ t u λ _ s → count-of s
records-of '1' t u n = just λ δ → collected u λ relevant → Pairs.by-store relevant less-fuel 1 n δ t u λ _ s → count-of s
records-of _   t u n = nothing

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

answer : Char → Char → Char → Char → (p n j : Nat) → String
answer e q b d p n j = start-with (trees q p) d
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
  records-with : Maybe (Decisions → Nat) → Maybe Decisions → String
  records-with (just f) (just δ) = lists j (λ ε → primShowNat (f ε) & "\n") δ
  records-with _        _        = refusal
  start-with : Maybe (Tree Nat × Tree Nat) → Char → String
  start-with (just (t , u)) 's' = sums-with (engine e t u n) (before b t)
  start-with (just (t , u)) 'l' = list-with (engine e t u n) (before b t)
  start-with (just (t , u)) 't' = trace-with (traces-of e t u n) (before b t)
  start-with (just (t , u)) 'n' = records-with (records-of e t u n) (before b t)
  start-with _              _   = refusal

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
