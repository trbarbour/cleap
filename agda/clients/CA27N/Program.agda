{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27N, EXECUTABLE SUPPORT: the measured program, as a function from a request to what is
-- printed. It imports Agda.Builtin.Strict, so no module of the verified core may import it.
-- A request is `<engine><query><before><demand> <p> <n> <l> <times>`, with the limit n and
-- at most l records in the store:
--
--   engine  f  the search of the pair
--           a  the ordinary search of the second tree at each success of the first one
--           s  CA24N's record in scope       k  CA24N's store: the key is the list of the noted decisions
--           h  this step's store: the key is the short history, a sorted list
--           v  the same: the key is the short history's answers on all names of the second tree
--           r  the same: its answers on the names that were read for the record
--   query   l c t e r d  CA24N's shapes: loose, captured, triangle, common-first, common-last, more-each-time
--           o  the common keys in p + 1 orders        u  the second tree doesn't look at all common keys
--           z  one success that has decided no common key, and then the common keys
--   before  n  nothing is decided     0 1  the first key of the first tree is, as `false` or `true`
--   demand  s  status, number of pairs, sum of the first numbers and of the second ones
--           l  the pairs in order
--           t  the pairs in order, each with its spare fuel and the bits it decided. Not with `a`.
--           n  how many records are in the store at the end. Not with `f`, `a` and `s`.
--   times   how often it is all done, each time for a caller with another decision on a key that
--           no tree has. The sums go on, and the lists are printed one after the other.
module CA27N.Program where

open import Kics.Base
open import Kics.Runtime
open import Asking using (number ; last ; _&_)
open import CA13I.Keys using (keys)
open import CA13I.Replay using (Trace ; trace ; traced)
open import CA19L.Query using (first-number ; second-number)
open import CA20L.Priced using (walk ; values)
open import CA20L.Product using (pair)
open import CA24N.Reach using (module Reached-pairs ; module Reached-traces)
open import CA24N.Reuse using (less-fuel)
open import CA24N.Shapes
open import CA27N.Again
open import CA27N.Shapes using (in-turn ; not-all-read ; none-then-all)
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
trees 'd' p = just (more-each-time p)
trees 'o' p = just (in-turn p)
trees 'u' p = just (not-all-read p)
trees 'z' p = just (none-then-all p)
trees _   p = nothing

engine : Char → (t u : Tree Nat) (n l : Nat) → Maybe (Decisions → Pairs-found)
engine 'f' t u n l = just (shareᴸ (pair t u) λ w δ → search n δ w)
engine 'a' t u n l = just λ δ → walk (λ m own x → walk (λ k o y → values k o (x , y)) m [] (own ++ δ) u) n [] δ t
engine 's' t u n l = just λ δ → Reached-pairs.in-scope n δ t u
engine 'k' t u n l = just λ δ → Reached-pairs.from-store less-fuel l n δ t u λ o _ → o
engine 'h' t u n l = just λ δ → pairs-with by-list l n δ t u λ o _ → o
engine 'v' t u n l = just λ δ → pairs-with by-all l n δ t u λ o _ → o
engine 'r' t u n l = just λ δ → pairs-with by-reading l n δ t u λ o _ → o
engine _   t u n l = nothing

traces-of : Char → (t u : Tree Nat) (n l : Nat) → Maybe (Decisions → Outcome (Trace (Nat × Nat)))
traces-of 'f' t u n l = just (shareᴸ (pair t u) λ w δ → traced n δ w)
traces-of 's' t u n l = just λ δ → Reached-traces.in-scope n δ t u
traces-of 'k' t u n l = just λ δ → Reached-traces.from-store less-fuel l n δ t u λ o _ → o
traces-of 'h' t u n l = just λ δ → traces-with by-list l n δ t u λ o _ → o
traces-of 'v' t u n l = just λ δ → traces-with by-all l n δ t u λ o _ → o
traces-of 'r' t u n l = just λ δ → traces-with by-reading l n δ t u λ o _ → o
traces-of _   t u n l = nothing

count-of : {X : Set} → List X → Nat
count-of []       = 0
count-of (_ ∷ xs) = suc (count-of xs)

records-of : Char → (t u : Tree Nat) (n l : Nat) → Maybe (Decisions → Nat)
records-of 'k' t u n l = just λ δ → Reached-pairs.from-store less-fuel l n δ t u λ _ s → count-of s
records-of 'h' t u n l = just λ δ → pairs-with by-list l n δ t u λ _ s → s
records-of 'v' t u n l = just λ δ → pairs-with by-all l n δ t u λ _ s → s
records-of 'r' t u n l = just λ δ → pairs-with by-reading l n δ t u λ _ s → s
records-of _   t u n l = nothing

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
  records-with : Maybe (Decisions → Nat) → Maybe Decisions → String
  records-with (just f) (just δ) = lists j (λ ε → primShowNat (f ε) & "\n") δ
  records-with _        _        = refusal
  start-with : Maybe (Tree Nat × Tree Nat) → Char → String
  start-with (just (t , u)) 's' = sums-with (engine e t u n l) (before b t)
  start-with (just (t , u)) 'l' = list-with (engine e t u n l) (before b t)
  start-with (just (t , u)) 't' = trace-with (traces-of e t u n l) (before b t)
  start-with (just (t , u)) 'n' = records-with (records-of e t u n l) (before b t)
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
