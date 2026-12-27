{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26R, EXECUTABLE SUPPORT: the measured program, as a function from a request to what is
-- printed. It imports Agda.Builtin.Strict, so no module of the verified core may import it.
-- A request is `<engine><after><query><more><before><demand> <p> <n> <j> <calls> <times> <looks> <compares> <most looks> <most compares>`,
-- with the limit n:
--
--   engine  g  CA13A's stream of the whole tree
--           a  the ordinary search of the second tree at each success of the first one
--           o  CA25O's client: it waits always, and then checks each call with no allowance
--           s  CA25P's client: scoped records, no inspection, no waiting
--           w  this step's, which waits for the first answer always      0 1 2 8  or for that many successes
--   after   what this step does if the allowance ends first: s p  scoped records or the plain search.
--           S P  the same, and no inspection may take more than `most`. The other engines need `-`.
--   query   l c t e r d  CA24N's shapes: loose, captured, triangle, common-first, common-last, more-each-time
--           v x  CA25N's: three splits beside a full tree of depth p without a common key, and with one at its end
--   more    c  the client goes on with a coin       r  with a search of the same pair again. Under
--              the pair's own decisions that takes no fuel and finds one answer.
--           f  it always fails
--   j       the client goes on only from pairs whose first number is at most j
--   before  n  nothing is decided     0 1  the first key of the first tree is, as `false` or `true`
--   demand  1 2  that many answers, added up      s  all: status, number, and the sums of both parts
--           l  the answers in order, a line for each call
--           v  what happens: `.` an answer, `?<looks>,<compares>` an inspection. A line for each call
--           u  the looks and comparisons of all inspections. With `v` it's for this step's engines only.
--           z  the entries of the record in scope of each success, only with `s`
--   calls   how many calls share one allowance      times  how often it is all done
--           Each call has another decision of the caller, on a key that no tree has.
module CA26R.Program where

open import Agda.Builtin.Nat using (_<_)
open import Kics.Base
open import Kics.Runtime
open import Asking using (number ; last ; _&_)
open import CA13A.Stream using (Stream ; yield ; done ; walk)
open import CA13I.Keys using (keys ; known)
open import CA19L.Query using (first-number ; second-number)
open import CA20L.Priced using (rows)
open import CA20L.Product using (pair)
open import CA22K.Condition using (trimmed)
open import CA22K.Tests using (distinct)
open import CA23K.Inspect using (count)
open import CA23K.Shapes using (line ; wide)
open import CA23R.Routes using (going-on ; one-check)
open import CA24N.Shapes
open import CA25N.Purse
open import CA25N.Series using (Rule ; whole ; at-most ; Job ; job ; first ; second ; limit ; already ; total)
open import CA25N.Shapes using (wide-late)
open import CA25O.Client using (module Delayed)
open import CA25O.Delay using (Patience ; always ; only)
open import CA25P.Scoped using (Record ; module Joining ; module Successes)
open import CA26R.Client
open import CA26R.Waits hiding (shown)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Strict using (primForce)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

Pair : Set
Pair = Nat × Nat

------------------------------------------------------------------------
-- The queries. Trees are made once for all calls.

trees : Char → Nat → Maybe (Tree Nat × Tree Nat)
trees 'l' p = just (first-number p , second-number p)
trees 'c' p = just (captured p)
trees 't' p = just (triangle p)
trees 'e' p = just (common-first p)
trees 'r' p = just (common-last p)
trees 'd' p = just (more-each-time p)
trees 'v' p = just (line true 3 , wide p)
trees 'x' p = just (line true 3 , wide-late p)
trees _   p = nothing

-- No key of the trees is this one.
coin : Nat → Tree Pair
coin z = choice (true ∷ true ∷ true ∷ []) (ret (z , 0)) (ret (z , 1))

continuations : Char → Tree Pair → Maybe (Pair → Tree Pair)
continuations 'c' w = just λ v → coin (fst v + snd v)
continuations 'r' w = just λ v → w >>=ᵀ λ v′ → ret (fst v + fst v′ , snd v + snd v′)
continuations 'f' w = just λ v → fail
continuations _   w = nothing

selected : Nat → (Pair → Tree Pair) → Pair → Tree Pair
selected j k (x , y) = by (j < x)
  where
  by : Bool → Tree Pair
  by true  = fail
  by false = k (x , y)

------------------------------------------------------------------------
-- The engines

Jobs : Set
Jobs = List (Job Nat Nat)

data Engine : Set where
  landed : (Job Nat Nat → Stream Pair) → Engine
  ours   : (Jobs → Run Pair) → Engine

-- The engines before this step know no allowance, so their calls have nothing in common.
in-turn : (Job Nat Nat → Stream Pair) → Jobs → Run Pair
in-turn f []       = done exhausted
in-turn f (j ∷ js) = follow (f j) λ q → yield (over q) (in-turn f js)

patience : Char → Maybe Patience
patience 'w' = just always
patience '0' = just (only 0)
patience '1' = just (only 1)
patience '2' = just (only 2)
patience '8' = just (only 8)
patience _   = nothing

rules : Char → Purse → Maybe (Rule × Unknown)
rules 's' m = just (whole , scoped)
rules 'p' m = just (whole , plain)
rules 'S' m = just (at-most m , scoped)
rules 'P' m = just (at-most m , plain)
rules _   m = nothing

engine : (e a : Char) → (t u : Tree Nat) → (Pair → Tree Pair) → (allowance most : Purse) → Maybe Engine
engine 'g' '-' t u k m x = just (landed (shareᴸ (pair t u >>=ᵀ k) λ w j → walk (limit j) (already j) w exhausted done))
engine 'a' '-' t u k m x = just (landed λ j → Joining.ordinary (going-on k) (limit j) (already j) (first j) (second j))
engine 'o' '-' t u k m x = just (landed λ j → Delayed.unknown (going-on k) always one-check (limit j) (already j) (first j) (second j))
engine 's' '-' t u k m x = just (landed λ j → Joining.in-scope (going-on k) (limit j) (already j) (first j) (second j))
engine e   a   t u k m x = by (patience e) (rules a x)
  where
  by : Maybe Patience → Maybe (Rule × Unknown) → Maybe Engine
  by (just w) (just (r , f)) = just (ours (Running.calls (going-on k) w r f m))
  by _        _              = nothing

started : Engine → Jobs → Run Pair
started (landed f) js = in-turn f js
started (ours f)   js = f js

------------------------------------------------------------------------
-- What is asked of a run

record Sums : Set where
  constructor sums-of
  field
    whole-so-far : Status
    many first second : Nat

add-up : Run Pair → Sums → Sums
add-up s (sums-of z a b c) = go s z a b c
  where
  go : Run Pair → Status → (a b c : Nat) → Sums
  go (yield (answer (x , y)) s) z a b c = primForce (suc a) λ a → primForce (b + x) λ b → primForce (c + y) λ c → go s z a b c
  go (yield (inspected _) s)    z a b c = go s z a b c
  go (yield (over q) s)         z a b c = go s (both z q) a b c
  go (done _)                   z a b c = sums-of z a b c

-- The first `j` answers. Neither the others nor any status are looked at.
first-few : Nat → Run Pair → Run Pair
first-few zero    s                       = done exhausted
first-few (suc j) (yield (answer x) s)    = yield (answer x) (first-few j s)
first-few (suc j) (yield (inspected _) s) = first-few (suc j) s
first-few (suc j) (yield (over _) s)      = first-few (suc j) s
first-few (suc j) (done _)                = done exhausted

how : Status → String
how exhausted = "exhausted"
how cut       = "cut"

shown : Sums → String
shown (sums-of z a b c) = primForce a λ a → how z & " " & primShowNat a & " " & primShowNat b & " " & primShowNat c & "\n"

two : Nat → Nat → String
two x y = primShowNat x & "," & primShowNat y

listed : Run Pair → String
listed (yield (answer (x , y)) s) = two x y & " " & listed s
listed (yield (inspected _) s)    = listed s
listed (yield (over q) s)         = how q & "\n" & listed s
listed (done _)                   = ""

happened : Run Pair → String
happened (yield (answer _) s)              = "." & happened s
happened (yield (inspected (purse b c)) s) = "?" & two b c & " " & happened s
happened (yield (over q) s)                = " " & how q & "\n" & happened s
happened (done _)                          = ""

used-up : Purse → String
used-up (purse b c) = two b c & "\n"

sizes : Job Nat Nat → String
sizes (job t u n δ) = shareᴸ (trimmed n δ u) λ v → shareᴸ (distinct v) λ ks → go (Successes.with-records {Nat} {Nat} (λ i → known i ks) δ v n [] [] δ (Successes.record-at {Nat} {Nat} (λ _ → true) δ v n []) t exhausted done)
  where
  go : {A : Set} → Stream (A × Record Nat) → String
  go (yield (_ , r) s) = primShowNat (count (rows r)) & " " & go s
  go (done q)          = how q & "\n"

------------------------------------------------------------------------
-- Requests

-- No key of the trees ends with `true true` (CA25P.Program, CA25N.Program).
marks : Nat → ID
marks zero    = true ∷ true ∷ []
marks (suc j) = false ∷ marks j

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

record Asked : Set where
  constructor asked
  field
    after more before-it demand : Char
    limit-of most-first calls times : Nat
    allowance most                  : Purse

answers-to : Char → Tree Nat × Tree Nat → Asked → String
answers-to e (t , u) (asked a m b d n j c r p x) = from (continuations m (pair t u)) (before b t)
  where
  -- The calls of round `k`, each with a mark of its own
  jobs : (k : Nat) → Decisions → Jobs
  jobs k δ = go c (marks-before k)
    where
    marks-before : Nat → Nat
    marks-before zero    = zero
    marks-before (suc k) = c + marks-before k
    go : Nat → Nat → Jobs
    go zero    i = []
    go (suc c) i = job t u n ((marks i , true) ∷ δ) ∷ go c (suc i)
  sums : Nat → (Run Pair → Run Pair) → (Jobs → Run Pair) → Decisions → Sums → Sums
  sums zero    h f δ s = s
  sums (suc k) h f δ s = primForce (add-up (h (f (jobs k δ))) s) (sums k h f δ)
  texts : Nat → (Jobs → String) → Decisions → String
  texts zero    f δ = ""
  texts (suc k) f δ = f (jobs k δ) & texts k f δ
  records-of : Jobs → String
  records-of []       = ""
  records-of (j ∷ js) = sizes j & records-of js
  by : Char → Engine → Decisions → String
  by 's' f        δ = shown (sums r (λ s → s) (started f) δ (sums-of exhausted 0 0 0))
  by '1' f        δ = shown (sums r (first-few 1) (started f) δ (sums-of exhausted 0 0 0))
  by '2' f        δ = shown (sums r (first-few 2) (started f) δ (sums-of exhausted 0 0 0))
  by 'l' f        δ = texts r (λ js → listed (started f js)) δ
  by 'v' (ours f) δ = texts r (λ js → happened (f js)) δ
  by 'u' (ours f) δ = texts r (λ js → used-up (total (bills (f js)))) δ
  by _   _        δ = refusal
  start : Maybe Engine → Decisions → String
  start (just f) δ = by d f δ
  start nothing  δ = refusal
  with-client : Char → Char → (Pair → Tree Pair) → Decisions → String
  with-client 's' 'z' k δ = texts r records-of δ
  with-client e   _   k δ = start (engine e a t u (selected j k) p x) δ
  from : Maybe (Pair → Tree Pair) → Maybe Decisions → String
  from (just k) (just δ) = with-client e d k δ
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
  answered : (e a q m b d : Char) → Maybe (List Nat) → String
  answered e a q m b d (just (p ∷ n ∷ j ∷ c ∷ r ∷ x ∷ y ∷ x′ ∷ y′ ∷ [])) = with-trees (trees q p)
    where
    with-trees : Maybe (Tree Nat × Tree Nat) → String
    with-trees (just t) = answers-to e t (asked a m b d n j c r (purse x y) (purse x′ y′))
    with-trees nothing  = refusal
  answered e a q m b d _ = refusal
  read : List Char → String
  read (e ∷ a ∷ q ∷ m ∷ b ∷ d ∷ ' ' ∷ cs) = answered e a q m b d (numbers 8 cs)
  read _                                  = refusal
