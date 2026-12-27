{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27M, EXECUTABLE SUPPORT: the measured program, as a function from a request to what is
-- printed. It imports Agda.Builtin.Strict, so no module of the verified core may import it.
-- A request is `<engine><query><before><demand> <p> <n> <l> <times>`, with the allowance l:
--
--   engine  f  the search of the pair
--           g  CA13A's stream of the pair     n  the ordinary search at each success, as a stream
--           s  CA24N's records in scope, whatever their size
--           e  this step's: all records that are alive have together no more than l entries
--           k  the same without the rule for a success that nobody follows: its record is made too, and
--              every record stays till its scope ends
--   query   l c t e r d  CA24N's shapes: loose, captured, triangle, common-first, common-last, more-each-time
--           n  p records in each other, all alive at once
--   before  n  nothing is decided     0 1  the first key of the first tree is, as `false` or `true`
--   demand  s  status, number of pairs, sum of the first numbers and of the second ones
--           l  the pairs in order            1  the first pair only, added up
--           t  the pairs in order, each with its spare fuel and the bits it decided. Only with
--              `f`, `e` and `k`.
--           h  the highest number of entries at one time, and how many are made. Those of a record that is
--              given up count in both.
--           o  what happens to records, in order: `+3` made, `!2` given up, `-3` released.
--              Both only with `e` and `k`.
--   times   how often it is all done, each time for a caller with another decision on a key that
--           no tree has. The sums go on, and the lists are printed one after the other.
module CA27M.Program where

open import Kics.Base
open import Kics.Runtime
open import Asking using (number ; last ; _&_)
open import CA13A.Agreement using (encode)
open import CA13A.Stream using (Stream ; yield ; done ; decode) renaming (walk to stream-on)
open import CA13I.Keys using (keys)
open import CA13I.Replay using (Trace ; trace ; traced)
open import CA19L.Query using (first-number ; second-number)
open import CA20L.Product using (pair)
open import CA23R.Streams using (through)
open import CA24N.Reach using (module Reached-pairs)
open import CA24N.Shapes
open import CA27M.Account using (highest ; all-made)
open import CA27M.Live
open import CA27M.Shapes using (nested)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Strict using (primForce)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

Pairs-found : Set
Pairs-found = Stream (Nat × Nat)

trees : Char → Nat → Maybe (Tree Nat × Tree Nat)
trees 'l' p = just (first-number p , second-number p)
trees 'c' p = just (captured p)
trees 't' p = just (triangle p)
trees 'e' p = just (common-first p)
trees 'r' p = just (common-last p)
trees 'd' p = just (more-each-time p)
trees 'n' p = just (nested p)
trees _   p = nothing

told : (t u : Tree Nat) (n l : Nat) → Bool → Decisions → Stream (Event (Trace (Nat × Nat)))
told t u n l early δ = events early l n δ t u

pairs-only : Stream (Event (Trace (Nat × Nat))) → Pairs-found
pairs-only (yield (found x) s)    = yield (Trace.value x) (pairs-only s)
pairs-only (yield (made _) s)     = pairs-only s
pairs-only (yield (given-up _) s) = pairs-only s
pairs-only (yield (released _) s) = pairs-only s
pairs-only (done p)               = done p

in-order : Outcome (Nat × Nat) → Pairs-found
in-order o = encode (answers o) (status o)

engine : Char → (t u : Tree Nat) (n l : Nat) → Maybe (Decisions → Pairs-found)
engine 'f' t u n l = just (shareᴸ (pair t u) λ w δ → in-order (search n δ w))
engine 'g' t u n l = just (shareᴸ (pair t u) λ w δ → stream-on n δ w exhausted done)
engine 'n' t u n l = just λ δ → through (λ m ε x → through (λ _ _ y p next → yield (x , y) (next p)) m ε u) n δ t exhausted done
engine 's' t u n l = just λ δ → in-order (Reached-pairs.in-scope n δ t u)
engine 'e' t u n l = just λ δ → pairs-only (told t u n l true δ)
engine 'k' t u n l = just λ δ → pairs-only (told t u n l false δ)
engine _   t u n l = nothing

traces-of : Char → (t u : Tree Nat) (n l : Nat) → Maybe (Decisions → Outcome (Trace (Nat × Nat)))
traces-of 'f' t u n l = just (shareᴸ (pair t u) λ w δ → traced n δ w)
traces-of 'e' t u n l = just λ δ → decode (only (told t u n l true δ))
traces-of 'k' t u n l = just λ δ → decode (only (told t u n l false δ))
traces-of _   t u n l = nothing

told-by : Char → (t u : Tree Nat) (n l : Nat) → Maybe (Decisions → Stream (Event (Trace (Nat × Nat))))
told-by 'e' t u n l = just (told t u n l true)
told-by 'k' t u n l = just (told t u n l false)
told-by _   t u n l = nothing

-- The first pair. Neither the others nor the status are looked at.
first-one : Pairs-found → Pairs-found
first-one (yield x _) = yield x (done exhausted)
first-one (done _)    = done exhausted

record Sums : Set where
  constructor sums
  field
    whole-so-far : Status
    many first second : Nat

add-up : Pairs-found → Sums → Sums
add-up s (sums z a b c) = go s a b c
  where
  go : Pairs-found → (a b c : Nat) → Sums
  go (done p)            a b c = sums (both z p) a b c
  go (yield (x , y) s) a b c = primForce (suc a) λ a → primForce (b + x) λ b → primForce (c + y) λ c → go s a b c

how : Status → String
how exhausted = "exhausted"
how cut       = "cut"

shown : Sums → String
shown (sums z a b c) = primForce a λ a → how z & " " & primShowNat a & " " & primShowNat b & " " & primShowNat c & "\n"

listed : Pairs-found → String
listed (done p)            = how p & "\n"
listed (yield (x , y) s) = primShowNat x & "," & primShowNat y & " " & listed s

entries : Stream (Event (Trace (Nat × Nat))) → String
entries s = primShowNat (highest 0 s) & " " & primShowNat (all-made s) & "\n"

noted : Stream (Event (Trace (Nat × Nat))) → String
noted (yield (found _) s)    = noted s
noted (yield (made k) s)     = "+" & primShowNat k & " " & noted s
noted (yield (given-up k) s) = "!" & primShowNat k & " " & noted s
noted (yield (released k) s) = "-" & primShowNat k & " " & noted s
noted (done _)               = "end\n"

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
  text-with : (Stream (Event (Trace (Nat × Nat))) → String) → Maybe (Decisions → Stream (Event (Trace (Nat × Nat)))) → Maybe Decisions → String
  text-with g (just f) (just δ) = lists j (λ ε → g (f ε)) δ
  text-with g _        _        = refusal
  start-with : Maybe (Tree Nat × Tree Nat) → Char → String
  start-with (just (t , u)) 's' = sums-with (engine e t u n l) (before b t)
  start-with (just (t , u)) '1' = sums-with (firsts (engine e t u n l)) (before b t)
    where
    firsts : Maybe (Decisions → Pairs-found) → Maybe (Decisions → Pairs-found)
    firsts (just f) = just λ δ → first-one (f δ)
    firsts nothing  = nothing
  start-with (just (t , u)) 'l' = list-with (engine e t u n l) (before b t)
  start-with (just (t , u)) 't' = trace-with (traces-of e t u n l) (before b t)
  start-with (just (t , u)) 'h' = text-with entries (told-by e t u n l) (before b t)
  start-with (just (t , u)) 'o' = text-with noted (told-by e t u n l) (before b t)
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
