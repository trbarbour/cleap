{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29M, EXECUTABLE SUPPORT: the measured program, as a function from a request to what is
-- printed. It imports Agda.Builtin.Strict, so no module of the verified core may import it.
-- A request is `<engine><query><before><demand> <p> <n> <l> <w> <times>`, with l places and work for w visits:
--
--   engine  f  the search of the pair
--           a  the ordinary search at each success, as a stream
--           s  CA24N's records in scope, without a limit
--           e  CA27M's, with l places and any amount of work
--           b  CA28M's client, with work for w visits and any number of entries
--           m  this step's, with both limits
--           k  the same without the rule for a success that nobody follows
--   query   l c t e r d  CA24N's shapes: loose, captured, triangle, common-first, common-last, more-each-time
--           n  CA27M's: p records in each other, all alive at once
--           y o  CA28M's: one record without an answer, for all successes; one that comes back from the scope of
--              a record to the one outside it
--           z  2^p records without an answer, each for 2^p successes
--   before  n  nothing is decided     0 1  the first key of the first tree is, as `false` or `true`
--   demand  s  status, number of pairs, sum of the first numbers and of the second ones
--           l  the pairs in order            1  the first pair only, added up
--           t  the pairs in order, each with its spare fuel and the bits it decided. Only with
--              `f`, `m` and `k`.
--           h  the highest number of entries at one time, all visits paid for, and those before the first pair
--           o  what happens, in order: `=7` seven visits for the keys, `=!7` seven, and they weren't found,
--              `+3/5` a record of three entries for five visits, `!2/4` given up at two entries after four visits for
--              want of a place, `?2/4` for want of work, `-3` released. Both only with `m` and `k`.
--   times   how often it is all done, each time for a caller with another decision on a key that
--           no tree has. The sums go on, and the lists are printed one after the other.
module CA29M.Program where

open import Kics.Base
open import Kics.Runtime
open import Asking using (number ; last ; _&_)
open import CA13A.Agreement using (encode)
open import CA13A.Stream using (Stream ; yield ; done ; decode)
open import CA13I.Keys using (keys)
open import CA13I.Replay using (Trace ; trace ; traced)
open import CA19L.Query using (first-number ; second-number)
open import CA20L.Product using (pair)
open import CA23R.Streams using (through)
open import CA24N.Reach using (module Reached-pairs)
open import CA24N.Shapes
import CA27M.Live
open import CA27M.Shapes using (nested)
open import CA23R.Routes using (going-on)
open import CA28M.Client using (results ; module Budgeted)
open import CA28M.Program using (barren ; woven)
open import CA29M.Scoped
open import CA29M.Tally using (highest ; spent ; spent-first)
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
trees 'y' p = just (digits (first-own p) 0 , barren (second-own p))
trees 'o' p = just (woven (common p) (first-own (p + p)) 0 , digits (common p ++ second-own p) 0)
trees 'z' p = just (digits (common p ++ first-own p) 0 , barren (common p ++ second-own p))
trees _   p = nothing

told : Bool → (t u : Tree Nat) (n l w : Nat) → Decisions → Stream (Event (Trace (Nat × Nat)))
told early t u n l w δ = events early l w n δ t u

pairs-only : Stream (Event (Trace (Nat × Nat))) → Pairs-found
pairs-only (yield (found x) s)      = yield (Trace.value x) (pairs-only s)
pairs-only (yield (has-keys _) s)   = pairs-only s
pairs-only (yield (no-keys _) s)    = pairs-only s
pairs-only (yield (made _ _) s)     = pairs-only s
pairs-only (yield (no-place _ _) s) = pairs-only s
pairs-only (yield (no-work _ _) s)  = pairs-only s
pairs-only (yield (released _) s)   = pairs-only s
pairs-only (done p)                 = done p

values : Stream (Trace (Nat × Nat)) → Pairs-found
values (yield x s) = yield (Trace.value x) (values s)
values (done p)    = done p

in-order : Outcome (Nat × Nat) → Pairs-found
in-order o = encode (answers o) (status o)

told-by : Char → (t u : Tree Nat) (n l w : Nat) → Maybe (Decisions → Stream (Event (Trace (Nat × Nat))))
told-by 'm' t u n l w = just (told true t u n l w)
told-by 'k' t u n l w = just (told false t u n l w)
told-by _   t u n l w = nothing

engine : Char → (t u : Tree Nat) (n l w : Nat) → Maybe (Decisions → Pairs-found)
engine 'f' t u n l w = just (shareᴸ (pair t u) λ v δ → in-order (search n δ v))
engine 'a' t u n l w = just λ δ → through (λ m ε x → through (λ _ _ y p next → yield (x , y) (next p)) m ε u) n δ t exhausted done
engine 's' t u n l w = just λ δ → in-order (Reached-pairs.in-scope n δ t u)
engine 'e' t u n l w = just λ δ → values (CA27M.Live.only (CA27M.Live.events true l n δ t u))
engine 'b' t u n l w = just λ δ → results (Budgeted.bounded (going-on ret) w n δ t u)
engine e   t u n l w = with-notes (told-by e t u n l w)
  where
  with-notes : Maybe (Decisions → Stream (Event (Trace (Nat × Nat)))) → Maybe (Decisions → Pairs-found)
  with-notes (just f) = just λ δ → pairs-only (f δ)
  with-notes nothing  = nothing

traces-of : Char → (t u : Tree Nat) (n l w : Nat) → Maybe (Decisions → Outcome (Trace (Nat × Nat)))
traces-of 'f' t u n l w = just (shareᴸ (pair t u) λ v δ → traced n δ v)
traces-of e   t u n l w = with-notes (told-by e t u n l w)
  where
  with-notes : Maybe (Decisions → Stream (Event (Trace (Nat × Nat)))) → Maybe (Decisions → Outcome (Trace (Nat × Nat)))
  with-notes (just f) = just λ δ → decode (only (f δ))
  with-notes nothing  = nothing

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

summary : Stream (Event (Trace (Nat × Nat))) → String
summary s = primShowNat (highest 0 s) & " " & primShowNat (spent s) & " " & primShowNat (spent-first s) & "\n"

noted : Stream (Event (Trace (Nat × Nat))) → String
noted (yield (found _) s)      = noted s
noted (yield (has-keys c) s)   = "=" & primShowNat c & " " & noted s
noted (yield (no-keys c) s)    = "=!" & primShowNat c & " " & noted s
noted (yield (made k c) s)     = "+" & primShowNat k & "/" & primShowNat c & " " & noted s
noted (yield (no-place k c) s) = "!" & primShowNat k & "/" & primShowNat c & " " & noted s
noted (yield (no-work k c) s)  = "?" & primShowNat k & "/" & primShowNat c & " " & noted s
noted (yield (released k) s)   = "-" & primShowNat k & " " & noted s
noted (done _)                 = "end\n"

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

answer : Char → Char → Char → Char → (p n l w j : Nat) → String
answer e q b d p n l w j = start-with (trees q p) d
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
  start-with (just (t , u)) 's' = sums-with (engine e t u n l w) (before b t)
  start-with (just (t , u)) '1' = sums-with (firsts (engine e t u n l w)) (before b t)
    where
    firsts : Maybe (Decisions → Pairs-found) → Maybe (Decisions → Pairs-found)
    firsts (just f) = just λ δ → first-one (f δ)
    firsts nothing  = nothing
  start-with (just (t , u)) 'l' = list-with (engine e t u n l w) (before b t)
  start-with (just (t , u)) 't' = trace-with (traces-of e t u n l w) (before b t)
  start-with (just (t , u)) 'h' = text-with summary (told-by e t u n l w) (before b t)
  start-with (just (t , u)) 'o' = text-with noted (told-by e t u n l w) (before b t)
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
  serve e q b d (just (p ∷ n ∷ l ∷ w ∷ j ∷ [])) = answer e q b d p n l w j
  serve e q b d _                               = refusal
  read : List Char → String
  read (e ∷ q ∷ b ∷ d ∷ ' ' ∷ cs) = serve e q b d (numbers 4 cs)
  read _                          = refusal
