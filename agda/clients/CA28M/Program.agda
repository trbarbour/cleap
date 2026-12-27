{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28M, EXECUTABLE SUPPORT: the measured program, as a function from a request to what is
-- printed. It imports Agda.Builtin.Strict, so no module of the verified core may import it.
-- A request is `<engine><query><more><before><demand> <p> <n> <j> <w> <times>`, with the fuel n:
--
--   engine  g  CA13A's stream of the whole tree
--           a  the ordinary search of the second tree at each success of the first one
--           s  CA25P's client: records in scope, without a budget
--           b  this step's: the same with a budget of w visits for all work of making records
--   query   l c t e r d  CA24N's shapes: loose, captured, triangle, common-first, common-last, more-each-time
--           x  `common-last`, where every way of the second tree fails: many records without an answer, and
--              each serves one success
--           o  one that comes back from the scope of a record to the one outside it
--           y  as `x`, but without a common key: one such record, for all successes
--   more    c  the client goes on with a coin       r  with a search of the same pair again
--           f  it always fails
--   j       the client goes on only from pairs whose first number is at most j
--   before  n  nothing is decided     0 1  the first key of the first tree is, as `false` or `true`
--   demand  1  the first answer, added up      s  all: status, number, and the sums of both parts
--           l  the answers in order
--           t  the pairs in order, each with its spare fuel and all its decisions. `more` and `j` don't
--              count, and `g` can't do it.
--           e  the payments in order, for `b` only: `k` for finding the keys, `r` for a record, `x` for work that
--              was thrown away
--   times   how often it is all done, each time for a caller with another decision on a key that no tree has
module CA28M.Program where

open import Agda.Builtin.Nat using (_<_)
open import Kics.Base
open import Kics.Runtime
open import Asking using (number ; last ; _&_)
open import CA13A.Stream using (Stream ; yield ; done ; walk ; take ; front)
open import CA13I.Keys using (keys)
open import CA13I.Replay using (Trace ; trace)
open import CA19L.Query using (first-number ; second-number)
open import CA20L.Product using (pair)
open import CA23R.Routes using (going-on ; tracing)
open import CA23R.Serve using (Going)
open import CA24N.Shapes
open import CA25P.Scoped using (module Joining)
open import CA28M.Client
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Strict using (primForce)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

Answers : Set
Answers = Stream (Nat × Nat)

------------------------------------------------------------------------
-- The queries and the engines. Trees are made once for all repetitions.

-- Every way decides these keys and fails.
barren : List ID → Tree Nat
barren []       = fail
barren (i ∷ is) = choice i (barren is) (barren is)

-- Successes that decide no key of the second tree, and between them others that decide all the common ones
woven : List ID → List ID → Nat → Tree Nat
woven is (i ∷ j ∷ js) v = choice i (ret v) (choice j (digits is (suc v)) (woven is js (suc (suc v))))
woven is _            v = ret v

trees : Char → Nat → Maybe (Tree Nat × Tree Nat)
trees 'l' p = just (first-number p , second-number p)
trees 'c' p = just (captured p)
trees 't' p = just (triangle p)
trees 'e' p = just (common-first p)
trees 'r' p = just (common-last p)
trees 'd' p = just (more-each-time p)
trees 'x' p = just (fst (common-last p) , barren (common p ++ second-own p))
trees 'y' p = just (digits (first-own p) 0 , barren (second-own p))
trees 'o' p = just (woven (common p) (first-own (p + p)) 0 , digits (common p ++ second-own p) 0)
trees _   p = nothing

-- No key of the trees is this one.
coin : Nat → Tree (Nat × Nat)
coin z = choice (true ∷ true ∷ true ∷ []) (ret (z , 0)) (ret (z , 1))

continuations : Char → Tree (Nat × Nat) → Maybe (Nat × Nat → Tree (Nat × Nat))
continuations 'c' w = just λ v → coin (fst v + snd v)
continuations 'r' w = just λ v → w >>=ᵀ λ v′ → ret (fst v + fst v′ , snd v + snd v′)
continuations 'f' w = just λ v → fail
continuations _   w = nothing

selected : Nat → (Nat × Nat → Tree (Nat × Nat)) → Nat × Nat → Tree (Nat × Nat)
selected j k (x , y) = by (j < x)
  where
  by : Bool → Tree (Nat × Nat)
  by true  = fail
  by false = k (x , y)

-- Any client of the pairs, except the search of the whole tree
clients : {C : Set} → Char → Going Nat Nat C → (t u : Tree Nat) → (n w : Nat) → Maybe (Decisions → Stream C)
clients 'a' go t u n w = just λ δ → Joining.ordinary go n δ t u
clients 's' go t u n w = just λ δ → Joining.in-scope go n δ t u
clients 'b' go t u n w = just λ δ → results (Budgeted.bounded go w n δ t u)
clients _   go t u n w = nothing

engine : Char → (t u : Tree Nat) → (Nat × Nat → Tree (Nat × Nat)) → (n w : Nat) → Maybe (Decisions → Answers)
engine 'g' t u k n w = just (shareᴸ (pair t u >>=ᵀ k) λ v δ → walk n δ v exhausted done)
engine e   t u k n w = clients e (going-on k) t u n w

payments : Char → (t u : Tree Nat) → (Nat × Nat → Tree (Nat × Nat)) → (n w : Nat) → Maybe (Decisions → String)
payments 'b' t u k n w = just λ δ → written (Budgeted.bounded (going-on k) w n δ t u)
  where
  name : Purchase → String
  name the-keys     = "k"
  name a-record     = "r"
  name nothing-more = "x"
  written : Stream (Event (Nat × Nat)) → String
  written (yield (gives _) s)   = written s
  written (yield (spent x c) s) = name x & primShowNat c & " " & written s
  written (done p)              = "\n"
payments _   t u k n w = nothing

------------------------------------------------------------------------
-- What is asked of the stream

record Sums : Set where
  constructor sums-of
  field
    whole-so-far : Status
    many first second : Nat

add-up : Answers → Sums → Sums
add-up s (sums-of z a b c) = go s a b c
  where
  go : Answers → (a b c : Nat) → Sums
  go (yield (x , y) s) a b c = primForce (suc a) λ a → primForce (b + x) λ b → primForce (c + y) λ c → go s a b c
  go (done p)          a b c = sums-of (both z p) a b c

-- The first `j` answers. Neither the others nor the status are looked at.
first-few : Nat → Answers → Answers
first-few j s = again (front (take j s))
  where
  again : List (Nat × Nat) → Answers
  again []       = done exhausted
  again (x ∷ xs) = yield x (again xs)

how : Status → String
how exhausted = "exhausted"
how cut       = "cut"

shown : Sums → String
shown (sums-of z a b c) = primForce a λ a → how z & " " & primShowNat a & " " & primShowNat b & " " & primShowNat c & "\n"

listed : Answers → String
listed (yield (x , y) s) = primShowNat x & "," & primShowNat y & " " & listed s
listed (done p)          = how p & "\n"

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

-- The keys of the generated trees end with `false`, and those of the others with `false true`.
marks : Nat → ID
marks zero    = true ∷ true ∷ []
marks (suc j) = false ∷ marks j

times : Nat → (Decisions → Answers) → Decisions → Sums → Sums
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

answers-to : Char → Tree Nat × Tree Nat → Char → Char → Char → (n j w r : Nat) → String
answers-to e (t , u) m b d n j w r = by d (before b t)
  where
  go : Char → Maybe (Decisions → Answers) → Decisions → String
  go 's' (just f) δ = shown (times r f δ (sums-of exhausted 0 0 0))
  go '1' (just f) δ = shown (times r (λ ε → first-few 1 (f ε)) δ (sums-of exhausted 0 0 0))
  go 'l' (just f) δ = lists r (λ ε → listed (f ε)) δ
  go _   _        δ = refusal
  states : Maybe (Decisions → Stream (Trace (Nat × Nat))) → Decisions → String
  states (just f) δ = lists r (λ ε → with-states (f ε)) δ
  states nothing  δ = refusal
  paid : Maybe (Decisions → String) → Decisions → String
  paid (just f) δ = lists r f δ
  paid nothing  δ = refusal
  from : Maybe (Nat × Nat → Tree (Nat × Nat)) → Decisions → String
  from (just k) δ = by d
    where
    by : Char → String
    by 'e' = paid (payments e t u (selected j k) n w) δ
    by d   = go d (engine e t u (selected j k) n w) δ
  from nothing  δ = refusal
  by : Char → Maybe Decisions → String
  by _   nothing  = refusal
  by 't' (just δ) = states (clients e tracing t u n w) δ
  by _   (just δ) = from (continuations m (pair t u)) δ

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
  serve : (e q m b d : Char) → Maybe (List Nat) → String
  serve e q m b d (just (p ∷ n ∷ j ∷ w ∷ r ∷ [])) = with-trees (trees q p)
    where
    with-trees : Maybe (Tree Nat × Tree Nat) → String
    with-trees (just t) = answers-to e t m b d n j w r
    with-trees nothing  = refusal
  serve e q m b d _                           = refusal
  read : List Char → String
  read (e ∷ q ∷ m ∷ b ∷ d ∷ ' ' ∷ cs) = serve e q m b d (numbers 4 cs)
  read _                              = refusal
