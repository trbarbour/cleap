{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28N, EXECUTABLE SUPPORT: the measured program, as a function from a request to what is
-- printed. It imports Agda.Builtin.Strict, so no module of the verified core may import it.
-- A request is `<engine><query><more><before><demand> <p> <n> <j> <q> <times>`, with the fuel n:
--
--   engine  g  CA13A's stream of the whole tree
--           w  CA25O's client that waits without a limit, without a check     W  with one check
--           2  CA25O's client with one check that waits for two successes only
--           m  this step's: the same as `w`, with its work
--   query   l c t r  CA24N's shapes: loose, captured, triangle, common-last
--           s  p failures, each with a key of its own, before the only pair
--           u  eight first numbers, and p failures before the only second one
--           z  as `u`, without a second number
--   more    b  the client goes on from pairs whose first number is at most j      a  is at least j
--           Its tree has q choices on one key with a failure beside each, and then the answer or a failure.
--   before  n  nothing is decided     0 1  the first key of the first tree is, as `false` or `true`
--   demand  1  the first answer, added up      s  all: status, number, and the sums of both parts
--           l  the answers in order
--           k  for `m` only: the work before the first answer, the pairs refused before it, and the nodes of both
--              trees up to the next pair or the end
--   times   how often it is all done, each time for a caller with another decision on a key that no tree has
module CA28N.Program where

open import Agda.Builtin.Nat using (_<_)
open import Kics.Base
open import Kics.Runtime
open import Asking using (number ; last ; _&_)
open import CA13A.Stream using (Stream ; yield ; done ; walk ; take ; front)
open import CA13I.Keys using (keys)
open import CA19L.Query using (first-number ; second-number)
open import CA20L.Product using (pair)
open import CA23R.Routes using (going-on ; no-check ; one-check)
open import CA24N.Shapes
open import CA25O.Client using (module Delayed)
open import CA25O.Delay using (always ; only)
open import CA28N.Client
open import CA28N.Later hiding (first)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Strict using (primForce)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

Answers : Set
Answers = Stream (Nat × Nat)

------------------------------------------------------------------------
-- The queries and the engines. Trees are made once for all repetitions.

behind : List ID → Tree Nat → Tree Nat
behind []       t = t
behind (i ∷ is) t = choice i fail (behind is t)

trees : Char → Nat → Maybe (Tree Nat × Tree Nat)
trees 'l' p = just (first-number p , second-number p)
trees 'c' p = just (captured p)
trees 't' p = just (triangle p)
trees 'r' p = just (common-last p)
trees 's' p = just (behind (first-own p) (ret 0) , ret 0)
trees 'u' p = just (digits (first-own 3) 0 , behind (second-own p) (ret 0))
trees 'z' p = just (digits (first-own 3) 0 , behind (second-own p) fail)
trees _   p = nothing

-- No key of the trees is this one.
grind : Nat → Tree (Nat × Nat) → Tree (Nat × Nat)
grind zero    t = t
grind (suc q) t = choice (true ∷ true ∷ true ∷ []) fail (grind q t)

continuations : Char → (j q : Nat) → Maybe (Nat × Nat → Tree (Nat × Nat))
continuations 'b' j q = just λ v → by v (j < fst v)
  where
  by : Nat × Nat → Bool → Tree (Nat × Nat)
  by v true  = grind q fail
  by v false = grind q (ret v)
continuations 'a' j q = just λ v → by v (fst v < j)
  where
  by : Nat × Nat → Bool → Tree (Nat × Nat)
  by v true  = grind q fail
  by v false = grind q (ret v)
continuations _   j q = nothing

engine : Char → (t u : Tree Nat) → (Nat × Nat → Tree (Nat × Nat)) → Nat → Maybe (Decisions → Answers)
engine 'g' t u k n = just (shareᴸ (pair t u >>=ᵀ k) λ v δ → walk n δ v exhausted done)
engine 'w' t u k n = just λ δ → Delayed.unknown (going-on k) always no-check n δ t u
engine 'W' t u k n = just λ δ → Delayed.unknown (going-on k) always one-check n δ t u
engine '2' t u k n = just λ δ → Delayed.unknown (going-on k) (only 2) one-check n δ t u
engine 'm' t u k n = just λ δ → now (Measured.unknown (going-on k) (looking k) no-check n δ t u)
engine _   t u k n = nothing

work-of : Char → (t u : Tree Nat) → (Nat × Nat → Tree (Nat × Nat)) → Nat → Maybe (Decisions → String)
work-of 'm' t u k n = just λ δ → shareᴸ (pairs n δ t u) λ r → shareᴸ (rejected (looking k) (strip r)) λ x →
  primShowNat (cost (Measured.unknown (going-on k) (looking k) no-check n δ t u)) & " " & primShowNat x & " " & primShowNat (upstream x r) & "\n"
work-of _   t u k n = nothing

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
answers-to e (t , u) m b d n j q r = from (continuations m j q) (before b t)
  where
  go : Char → Maybe (Decisions → Answers) → Decisions → String
  go 's' (just f) δ = shown (times r f δ (sums-of exhausted 0 0 0))
  go '1' (just f) δ = shown (times r (λ ε → first-few 1 (f ε)) δ (sums-of exhausted 0 0 0))
  go 'l' (just f) δ = lists r (λ ε → listed (f ε)) δ
  go _   _        δ = refusal
  counted : Maybe (Decisions → String) → Decisions → String
  counted (just f) δ = lists r f δ
  counted nothing  δ = refusal
  by : Char → (Nat × Nat → Tree (Nat × Nat)) → Decisions → String
  by 'k' k δ = counted (work-of e t u k n) δ
  by d   k δ = go d (engine e t u k n) δ
  from : Maybe (Nat × Nat → Tree (Nat × Nat)) → Maybe Decisions → String
  from (just k) (just δ) = by d k δ
  from _        _        = refusal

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
