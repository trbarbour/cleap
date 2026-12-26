{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25N, EXECUTABLE SUPPORT: the measured program, as a function from a request to what is
-- printed. It imports Agda.Builtin.Strict, so no module of the verified core may import it.
-- A request is `<engine><demand> <looks> <compares> <most looks> <most compares> <times> <pair>...`
-- where the pairs are done in turn, `times` times over. A pair is written `<kind><p>:<n>`, and `n`
-- is the limit of its search. Each round has another caller, with a decision on a key that no tree
-- has.
--
--   engine  f  the search of every pair
--           c  CA20L's product after its own test, which has no budget
--           b  CA23K's test, with the whole allowance again for each call
--           a  this step: one allowance for all calls
--           g  the same, but no test takes more than `most`
--           r  a wrong one: the looks are one allowance, the comparisons are given back
--   demand  s  status, number of pairs, sum of the first numbers and of the second ones, for all calls
--           l  a line for each call: its pairs in order
--           t  the same, each pair with its spare fuel and the bits it decided. Not with `c`.
--           i  a line for each call: the finding, and what is left after it. Not with `f` and `c`.
--           u  the looks and comparisons that all calls used, as the counting copy tells. As `i`.
--   kind    w     the two generated numbers of CA10F's `loose p`, with no key in common
--           t     those of `triangle p`. The second one reads the keys of the first.
--           d     two lines of p splits, with no key in common
--           l     the same, but the second line ends with a split on the first line's top key
--           v     a line of 3 splits, and a full tree of depth p with keys of its own
--           x     the same, but the last end is a split on the line's top key
module CA25N.Program where

open import Kics.Base
open import Kics.Runtime
open import Asking using (number ; _&_)
open import CA13I.Replay using (Trace ; trace ; traced)
open import CA19L.Query using (first-number ; second-number ; same-first ; same-second)
open import CA20L.Product using (pair ; checked)
open import CA23K.Inspect using (Finding ; apart ; common ; no-looks ; no-compares)
open import CA23K.Shapes using (line ; late ; wide)
open import CA25N.Purse
open import CA25N.Restored
open import CA25N.Series
open import CA25N.Shapes using (wide-late)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Strict using (primForce)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

Call Call-traced : Set
Call        = Outcome (Nat × Nat)
Call-traced = Outcome (Trace (Nat × Nat))
Jobs : Set
Jobs = List (Job Nat Nat)

------------------------------------------------------------------------
-- The pairs and the engines

trees : Char → Nat → Maybe (Tree Nat × Tree Nat)
trees 'w' p = just (first-number p , second-number p)
trees 't' p = just (same-first p , same-second p)
trees 'd' p = just (line true p , line false p)
trees 'l' p = just (line true p , late p)
trees 'v' p = just (line true 3 , wide p)
trees 'x' p = just (line true 3 , wide-late p)
trees _   p = nothing

-- How an engine tests, if it is one of this step's
data Way : Set where
  one-allowance : Rule → Way
  given-back    : Again → Way

way : Char → Purse → Maybe Way
way 'a' m = just (one-allowance whole)
way 'g' m = just (one-allowance (at-most m))
way 'b' m = just (given-back both-again)
way 'r' m = just (given-back comparisons-again)
way _   m = nothing

calls : Way → Purse → Jobs → List Call
calls (one-allowance r) p js = each result (Pairs.series r p js)
calls (given-back a)    p js = each result (Given-back.series-by (λ _ b → b) (λ _ a _ b → a , b) CA20L.Priced.values a whole p p js)
  where import CA20L.Priced

calls-traced : Way → Purse → Jobs → List Call-traced
calls-traced (one-allowance r) p js = each result (Traces.series r p js)
calls-traced (given-back a)    p js =
  each result (Given-back.series-by (λ own b → own , b) (λ own₁ a m x → trace (a , snd x) (fst x ++ own₁) m) CA20L.Priced.traces a whole p p js)
  where import CA20L.Priced

findings : Way → Purse → Jobs → List (Finding × Purse)
findings (one-allowance r) p js = trail as-left r p p js
findings (given-back a)    p js = trail a whole p p js

takes : Way → Purse → Jobs → List Purse
takes (one-allowance r) p js = bills r p js
takes (given-back a)    p js = used-by a whole p p js

------------------------------------------------------------------------
-- What is printed

record Sums : Set where
  constructor sums
  field
    whole-so-far : Status
    many first second : Nat

add-up : List Call → Sums → Sums
add-up []                  s              = s
add-up (outcome xs t ∷ os) (sums z a b c) = go xs a b c
  where
  go : List (Nat × Nat) → (a b c : Nat) → Sums
  go []             a b c = add-up os (sums (both z t) a b c)
  go ((x , y) ∷ xs) a b c = primForce (suc a) λ a → primForce (b + x) λ b → primForce (c + y) λ c → go xs a b c

how : Status → String
how exhausted = "exhausted"
how cut       = "cut"

shown-sums : Sums → String
shown-sums (sums z a b c) = primForce a λ a → how z & " " & primShowNat a & " " & primShowNat b & " " & primShowNat c & "\n"

listed : List Call → String
listed []                  = ""
listed (outcome xs s ∷ os) = go xs
  where
  go : List (Nat × Nat) → String
  go []             = how s & "\n" & listed os
  go ((x , y) ∷ xs) = primShowNat x & "," & primShowNat y & " " & go xs

with-traces : List Call-traced → String
with-traces []                  = ""
with-traces (outcome xs s ∷ os) = go xs
  where
  bits : Decisions → String
  bits []                = ""
  bits ((_ , true) ∷ δ)  = "1" & bits δ
  bits ((_ , false) ∷ δ) = "0" & bits δ
  go : List (Trace (Nat × Nat)) → String
  go []                         = how s & "\n" & with-traces os
  go (trace (x , y) own m ∷ xs) = primShowNat x & "," & primShowNat y & ":" & primShowNat m & ":" & bits own & " " & go xs

said : List (Finding × Purse) → String
said []                       = ""
said ((v , purse b c) ∷ more) = name v & " " & primShowNat b & " " & primShowNat c & "\n" & said more
  where
  name : Finding → String
  name (apart _ _)     = "apart"
  name (common _ _ _)  = "common"
  name (no-looks _)    = "no-looks"
  name (no-compares _) = "no-compares"

summed : List Purse → (b c : Nat) → String
summed []                 b c = primShowNat b & " " & primShowNat c & "\n"
summed (purse b′ c′ ∷ ps) b c = primForce (b + b′) λ b → primForce (c + c′) λ c → summed ps b c

------------------------------------------------------------------------
-- Requests

-- Every key of the trees ends with `false`. These don't.
marks : Nat → ID
marks zero    = true ∷ true ∷ []
marks (suc j) = false ∷ marks j

Pair-of : Set
Pair-of = (Tree Nat × Tree Nat) × Nat

repeated : (times : Nat) → List Pair-of → Jobs
repeated zero    ts = []
repeated (suc j) ts = go ts
  where
  go : List Pair-of → Jobs
  go []                   = repeated j ts
  go (((t , u) , n) ∷ us) = job t u n ((marks j , true) ∷ []) ∷ go us

refusal : String
refusal = "not a request\n"

answer : (e d : Char) → (allowance most : Purse) → Jobs → String
answer e d p m js = by-demand e d (way e m)
  where
  by-demand : (e d : Char) → Maybe Way → String
  by-demand _   's' (just w) = shown-sums (add-up (calls w p js) (sums exhausted 0 0 0))
  by-demand _   'l' (just w) = listed (calls w p js)
  by-demand _   't' (just w) = with-traces (calls-traced w p js)
  by-demand _   'i' (just w) = said (findings w p js)
  by-demand _   'u' (just w) = summed (takes w p js) 0 0
  by-demand 'f' 's' nothing  = shown-sums (add-up (each (λ j → search (limit j) (already j) (pair (first j) (second j))) js) (sums exhausted 0 0 0))
  by-demand 'f' 'l' nothing  = listed (each (λ j → search (limit j) (already j) (pair (first j) (second j))) js)
  by-demand 'f' 't' nothing  = with-traces (each (λ j → traced (limit j) (already j) (pair (first j) (second j))) js)
  by-demand 'c' 's' nothing  = shown-sums (add-up (each (λ j → checked (limit j) (already j) (first j) (second j)) js) (sums exhausted 0 0 0))
  by-demand 'c' 'l' nothing  = listed (each (λ j → checked (limit j) (already j) (first j) (second j)) js)
  by-demand _   _   _        = refusal

program : String → String
program input = read (primStringToList input)
  where
  numbers : Nat → List Char → Maybe (List Nat × List Char)
  numbers zero    cs = just ([] , cs)
  numbers (suc k) cs = one-of (number cs)
    where
    put : Nat → Maybe (List Nat × List Char) → Maybe (List Nat × List Char)
    put n (just (ns , ds)) = just (n ∷ ns , ds)
    put n nothing          = nothing
    one-of : Maybe (Nat × List Char) → Maybe (List Nat × List Char)
    one-of (just (n , ' ' ∷ ds)) = put n (numbers k ds)
    one-of _                     = nothing
  -- At most as many pairs as there are characters
  the-pairs : List Char → List Char → Maybe (List Pair-of)
  the-pairs []       _        = nothing
  the-pairs (_ ∷ fs) (q ∷ cs) = size-of (number cs)
    where
    put : Maybe (Tree Nat × Tree Nat) → Nat → Maybe (List Pair-of) → Maybe (List Pair-of)
    put (just t) n (just ts) = just ((t , n) ∷ ts)
    put _        n _         = nothing
    limit-of : Nat → Maybe (Nat × List Char) → Maybe (List Pair-of)
    limit-of p (just (n , ' ' ∷ ds))  = put (trees q p) n (the-pairs fs ds)
    limit-of p (just (n , '\n' ∷ [])) = put (trees q p) n (just [])
    limit-of p (just (n , []))        = put (trees q p) n (just [])
    limit-of p _                      = nothing
    size-of : Maybe (Nat × List Char) → Maybe (List Pair-of)
    size-of (just (p , ':' ∷ ds)) = limit-of p (number ds)
    size-of _                     = nothing
  the-pairs _        _        = nothing
  serve : (e d : Char) → Maybe (List Nat × List Char) → String
  serve e d (just (b ∷ c ∷ x ∷ y ∷ j ∷ [] , cs)) = go (the-pairs cs cs)
    where
    go : Maybe (List Pair-of) → String
    go (just ts) = answer e d (purse b c) (purse x y) (repeated j ts)
    go nothing   = refusal
  serve e d _ = refusal
  read : List Char → String
  read (e ∷ d ∷ ' ' ∷ cs) = serve e d (numbers 5 cs)
  read _                  = refusal
