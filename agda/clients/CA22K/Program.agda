{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22K, EXECUTABLE SUPPORT: the measured program, as a function from a request to what is
-- printed. It imports Agda.Builtin.Strict, so no module of the verified core may import it.
-- A request is `<engine><query><before><demand> <p> <n> <times>`, with the limit n:
--
--   engine  f  the search of the pair
--           o  CA20L's product after its own test, which allows no common key at all
--           b  the product after this step's test before the search
--           g  the product with a test at each success of the first tree
--   query   w  the two generated numbers of CA10F's `loose p`, with no key in common
--           s  both trees first ask for one shared key. As `false` it leads to the number.
--           c  the second tree is that of `s`. The first one has the shared key on a way that fails.
--   before  n  nothing is decided            0, 1  the shared key is, as `false` or `true`
--           u  forty keys that no tree has   v     the same forty, and then the shared key as `false`
--   demand  s  status, number of pairs, sum of the first numbers and of the second ones
--           l  the pairs in order
--           t  the pairs in order, each with its spare fuel and the bits it decided. Not with `o`.
--   times   how often it is all done, each time for a caller with another decision on a key that
--           no tree has. The sums go on, and the lists are printed one after the other.
module CA22K.Program where

open import Kics.Base
open import Kics.Runtime
open import Asking using (number ; last ; _&_)
open import CA13I.Replay using (Trace ; trace ; traced)
open import CA19L.Query using (first-number ; second-number)
open import CA20L.Product using (pair ; checked)
open import CA22K.Tests using (checked-pairs ; guarded-pairs ; checked-traces ; guarded-traces)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Strict using (primForce)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

Pairs : Set
Pairs = Outcome (Nat × Nat)

------------------------------------------------------------------------
-- The queries

-- Every key of the numbers ends with `false`, the supply that CA10F's programs start from. These don't.
marks : Nat → ID
marks zero    = true ∷ true ∷ []
marks (suc j) = false ∷ marks j

shared-key own-key : ID
shared-key = true ∷ false ∷ true ∷ []
own-key    = false ∷ false ∷ true ∷ []

trees : Char → Nat → Maybe (Tree Nat × Tree Nat)
trees 'w' p = just (first-number p , second-number p)
trees 's' p = just (choice shared-key (first-number p) (ret 100) , choice shared-key (second-number p) (ret 200))
trees 'c' p = just (choice own-key (first-number p) (choice shared-key fail fail) , choice shared-key (second-number p) (ret 200))
trees _   p = nothing

engine : Char → (t u : Tree Nat) (n : Nat) → Maybe (Decisions → Pairs)
engine 'f' t u n = just (shareᴸ (pair t u) λ w δ → search n δ w)
engine 'o' t u n = just λ δ → checked n δ t u
engine 'b' t u n = just λ δ → checked-pairs n δ t u
engine 'g' t u n = just λ δ → guarded-pairs n δ t u
engine _   t u n = nothing

traces-of : Char → (t u : Tree Nat) (n : Nat) → Maybe (Decisions → Outcome (Trace (Nat × Nat)))
traces-of 'f' t u n = just (shareᴸ (pair t u) λ w δ → traced n δ w)
traces-of 'b' t u n = just λ δ → checked-traces n δ t u
traces-of 'g' t u n = just λ δ → guarded-traces n δ t u
traces-of _   t u n = nothing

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

times : Nat → (Decisions → Pairs) → Decisions → Sums → Sums
times zero    f δ s = s
times (suc j) f δ s = primForce (add-up (f ((marks j , true) ∷ δ)) s) (times j f δ)

lists : Nat → (Decisions → String) → Decisions → String
lists zero    f δ = ""
lists (suc j) f δ = f ((marks j , true) ∷ δ) & lists j f δ

forty : Decisions
forty = go 40
  where
  go : Nat → Decisions
  go zero    = []
  go (suc j) = (true ∷ marks j , true) ∷ go j

before : Char → Maybe Decisions
before 'n' = just []
before '0' = just ((shared-key , false) ∷ [])
before '1' = just ((shared-key , true) ∷ [])
before 'u' = just forty
before 'v' = just (forty ++ ((shared-key , false) ∷ []))
before _   = nothing

refusal : String
refusal = "not a request\n"

answer : Char → Char → Char → Char → (p n j : Nat) → String
answer e q b d p n j = start-with (trees q p) (before b) d
  where
  sums-with : Maybe (Decisions → Pairs) → Decisions → String
  sums-with (just f) δ = shown (times j f δ (sums exhausted 0 0 0))
  sums-with nothing  δ = refusal
  list-with : Maybe (Decisions → Pairs) → Decisions → String
  list-with (just f) δ = lists j (λ ε → listed (f ε)) δ
  list-with nothing  δ = refusal
  trace-with : Maybe (Decisions → Outcome (Trace (Nat × Nat))) → Decisions → String
  trace-with (just f) δ = lists j (λ ε → with-traces (f ε)) δ
  trace-with nothing  δ = refusal
  start-with : Maybe (Tree Nat × Tree Nat) → Maybe Decisions → Char → String
  start-with (just (t , u)) (just δ) 's' = sums-with (engine e t u n) δ
  start-with (just (t , u)) (just δ) 'l' = list-with (engine e t u n) δ
  start-with (just (t , u)) (just δ) 't' = trace-with (traces-of e t u n) δ
  start-with _              _        _   = refusal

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
