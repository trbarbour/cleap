{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25O, EXECUTABLE SUPPORT: the measured program, as a function from a request to what is
-- printed. It imports Agda.Builtin.Strict, so no module of the verified core may import it.
-- A request is `<engine><query><more><demand> <p> <n> <j> <times>`, with the limit n:
--
--   engine  g  CA13A's stream of the whole tree
--           a  CA23R's client for trees without a common key       A  this step's
--           o  CA23R's client with one check of both trees         O  this step's
--           e  CA23R's client with a check at each success         E  this step's
--           T  one check, made before anything else
--           2 8  as `O`, but no more than 2 or 8 successes without an answer are waited for
--   query   l b c t  the two numbers of CA22N's loose, beside, captured and triangle, up to p. The
--              first numbers come from p down to 0. `a` and `A` are right only for `l` and `b`.
--   more    c  the client goes on with a coin      f  with nothing, and only if the second number is p.
--              For `l` that is one pair for each first number.
--           r  with a search of the same pair again, which finds one answer if it has the pair's decisions
--   j       the client goes on only from pairs whose first number is at most j
--   demand  1 2  that many answers, added up      s  all: status, number, and the sums of both parts
--           l  the answers in order
--           v  only `a` and `A`: a letter for what happens, `.` an answer, `?` a question, `r` the record
--   times   how often it is all done, each time for a caller with another decision on a key that no tree has
module CA25O.Program where

open import Agda.Builtin.Nat using (_<_ ; _==_)
open import Kics.Base
open import Kics.Runtime
open import Asking using (number ; last ; _&_)
open import CA13A.Stream using (Stream ; yield ; done ; walk ; take ; front)
open import CA20L.Product using (pair)
open import CA22J.Sums using (below-sum)
open import CA22K.Condition using (trimmed)
open import CA22K.Tests using (settled)
open import CA22N.Controls using (field₁ ; field₂)
open import CA22N.Queries
open import CA23R.Queries using (third-tree ; cheap)
open import CA23R.Routes using (module Clients ; going-on ; one-check ; each-time)
open import CA23R.Serve using (module Engine)
open import CA25O.Client
open import CA25O.Delay
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Strict using (primForce)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

Answers : Set
Answers = Stream (Nat × Nat)

------------------------------------------------------------------------
-- The queries and the engines. Trees are made once for all repetitions.

queries : Char → Maybe Closed
queries 'l' = just loose
queries 'b' = just beside
queries 'c' = just captured
queries 't' = just triangle
queries _   = nothing

record Going-on : Set where
  constructor from
  field
    most  : Nat                      -- of the first number
    second : Maybe Nat               -- the second one, if it matters
    more  : Nat × Nat → Tree (Nat × Nat)

continuations : Char → (p j : Nat) → Tree Nat → Tree (Nat × Nat) → Maybe Going-on
continuations 'c' p j r w = just (from j nothing (below-sum r))
continuations 'f' p j r w = just (from j (just p) λ v → ret (fst v + snd v , 0))
continuations 'r' p j r w = just (from j nothing λ v → w >>=ᵀ λ v′ → ret (fst v + fst v′ , snd v + snd v′))
continuations _   p j r w = nothing

selected : Going-on → Nat × Nat → Tree (Nat × Nat)
selected (from j m k) (x , y) = by (j < x) m
  where
  only-if : Bool → Tree (Nat × Nat)
  only-if true  = k (x , y)
  only-if false = fail
  by : Bool → Maybe Nat → Tree (Nat × Nat)
  by true  _        = fail
  by false nothing  = k (x , y)
  by false (just z) = only-if (y == z)

engine : Char → (t u : Tree Nat) → (Nat × Nat → Tree (Nat × Nat)) → Nat → Maybe (Decisions → Answers)
engine 'g' t u k n = just (shareᴸ (pair t u >>=ᵀ k) λ w δ → walk n δ w exhausted done)
engine 'a' t u k n = just λ δ → Clients.apart (going-on k) n δ t u
engine 'A' t u k n = just λ δ → Delayed.apart (going-on k) always n δ t u
engine 'o' t u k n = just λ δ → Clients.unknown (going-on k) one-check n δ t u
engine 'O' t u k n = just λ δ → Delayed.unknown (going-on k) always one-check n δ t u
engine 'e' t u k n = just λ δ → Clients.unknown (going-on k) each-time n δ t u
engine 'E' t u k n = just λ δ → Delayed.unknown (going-on k) always each-time n δ t u
engine '2' t u k n = just λ δ → Delayed.unknown (going-on k) (only 2) one-check n δ t u
engine '8' t u k n = just λ δ → Delayed.unknown (going-on k) (only 8) one-check n δ t u
engine 'T' t u k n = just λ δ → shareᴸ (trimmed n δ u) λ v → shareᴸ (settled δ (trimmed n δ t) v) λ c → Engine.at-once (going-on k) (λ _ → c) n δ t u v
engine _   t u k n = nothing

events : Char → (t u : Tree Nat) → (Nat × Nat → Tree (Nat × Nat)) → Nat → Maybe (Decisions → Stream (Event (Nat × Nat)))
events 'a' t u k n = just λ δ → Delayed.noted-first (going-on k) (λ _ → true) n δ t u u
events 'A' t u k n = just λ δ → Delayed.noted (going-on k) always (λ _ → true) n δ t u u
events _   t u k n = nothing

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

happened : Stream (Event (Nat × Nat)) → String
happened (yield (answer _) s) = "." & happened s
happened (yield asks s)       = "?" & happened s
happened (yield uses s)       = "r" & happened s
happened (done p)             = " " & how p & "\n"

------------------------------------------------------------------------
-- Requests

-- No key of the queries ends with three times `true` after `false`, or is that (CA23R.Program).
marks : Nat → ID
marks zero    = true ∷ true ∷ true ∷ []
marks (suc j) = false ∷ marks j

times : Nat → (Decisions → Answers) → Sums → Sums
times zero    f s = s
times (suc j) f s = primForce (add-up (f ((marks j , true) ∷ [])) s) (times j f)

lists : Nat → (Decisions → String) → String
lists zero    f = ""
lists (suc j) f = f ((marks j , true) ∷ []) & lists j f

refusal : String
refusal = "not a request\n"

answers-to : Char → Closed → Char → Char → (p n j r : Nat) → String
answers-to e q m d p n j r = shareᴸ (field₁ (value q p)) λ t → shareᴸ (field₂ (value q p)) λ u → shareᴸ (third-tree cheap (value q p)) λ w → start t u (continuations m p j w (pair t u))
  where
  go : Char → Maybe (Decisions → Answers) → String
  go 's' (just f) = shown (times r f (sums-of exhausted 0 0 0))
  go '1' (just f) = shown (times r (λ δ → first-few 1 (f δ)) (sums-of exhausted 0 0 0))
  go '2' (just f) = shown (times r (λ δ → first-few 2 (f δ)) (sums-of exhausted 0 0 0))
  go 'l' (just f) = lists r λ δ → listed (f δ)
  go _   _        = refusal
  notes : Maybe (Decisions → Stream (Event (Nat × Nat))) → String
  notes (just f) = lists r λ δ → happened (f δ)
  notes nothing  = refusal
  by : Char → (t u : Tree Nat) → (Nat × Nat → Tree (Nat × Nat)) → String
  by 'v' t u k = notes (events e t u k n)
  by d   t u k = go d (engine e t u k n)
  start : (t u : Tree Nat) → Maybe Going-on → String
  start t u (just k) = by d t u (selected k)
  start t u nothing  = refusal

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
  serve : (e m d : Char) → Maybe Closed → Maybe (List Nat) → String
  serve e m d (just q) (just (p ∷ n ∷ j ∷ r ∷ [])) = answers-to e q m d p n j r
  serve e m d _        _                           = refusal
  read : List Char → String
  read (e ∷ q ∷ m ∷ d ∷ ' ' ∷ cs) = serve e m d (queries q) (numbers 3 cs)
  read _                          = refusal
