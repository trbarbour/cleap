{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37F, what computes: a cheap look for five members that share a tuple, in what is already known. Nothing is solved.
--
-- One, two or three members are the anchor. Let P be what they share. If m further members share with P, added up, more than (m - 1) times what P
-- has, then some tuple of P is in all m of them. The excess is at least how many such tuples there are. With an anchor of r members, m is 5 - r.
--
-- For one anchor it is enough to take the m members that share most with it. So an anchor costs one reading for itself, and one for each other
-- member. For an anchor of one these are pairs, for two they are triples, and for three they are fours.
--
-- The number of P may be too high and the others too low, never the other way round. What isn't known counts as 0 for the others, and an
-- anchor of three without an exact number isn't used.
module CA37F.Anchor where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13D.Arithmetic using (choose ; _<_)
open import CA13H.Language using (Var)
open import CA27F.Union using (Block)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (everyone)
open import CA30R.Ledger using (Ledger ; Limits ; high ; look)
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31E.Resume using (unasked)
open import CA32P.Escape using (known)
open import CA34H.Cliques using (names)
open import CA35E.Cycle using (same-var)
open import CA36E.Quads using (Four ; four ; Five ; five ; Answers)
open import CA36F.Batch using (Plan)
open import CA36R.Client using (State ; Stand ; ledger ; answers ; stand ; settled ; too-many ; lacks ; lacks₄ ; module Turns)

private variable
  A B : Set
  j n : Nat

------------------------------------------------------------------------
-- 1. Names

_also_ : Bool → Bool → Bool
b also c = choose b c false

one-of : Var n → List (Var n) → Bool
one-of a []       = false
one-of a (b ∷ bs) = choose (same-var _ a b) true (one-of a bs)

all-of : List (Var n) → List (Var n) → Bool
all-of []       bs = true
all-of (a ∷ as) bs = one-of a bs also all-of as bs

different : List (Var n) → Bool
different []       = true
different (a ∷ as) = choose (one-of a as) false (different as)

members-of : Four n → List (Var n)
members-of (four a b c e) = a ∷ b ∷ c ∷ e ∷ []

-- The order of the four doesn't matter here.
in-any-order : Answers n → List (Var n) → Nat
in-any-order []             ps = 0
in-any-order ((f , v) ∷ st) ps = choose (all-of ps (members-of f) also all-of (members-of f) ps) v (in-any-order st ps)

------------------------------------------------------------------------
-- 2. Readings

module _ (ns : Family Nat n) (t : Ledger n) (st : Answers n) where

  -- These members share at least so much.
  at-least-of : List (Var n) → Nat
  at-least-of (a ∷ b ∷ [])           = known ns t (pair a b)
  at-least-of (a ∷ b ∷ c ∷ [])       = known ns t (triple a b c)
  at-least-of ps@(_ ∷ _ ∷ _ ∷ _ ∷ []) = in-any-order st ps
  at-least-of _                      = 0

  -- They share at most so much.
  at-most-of : List (Var n) → Maybe Nat
  at-most-of (a ∷ [])         = just (at ns a)
  at-most-of (a ∷ b ∷ [])     = just (high (look t a b))
  at-most-of (a ∷ b ∷ c ∷ []) = choose (unasked ns t (triple a b c)) nothing (just (known ns t (triple a b c)))
  at-most-of _                = nothing

------------------------------------------------------------------------
-- 3. One anchor

Entry : Nat → Set
Entry n = Nat × Var n

keep : Nat → List A → List A
keep zero    _        = []
keep (suc m) []       = []
keep (suc m) (x ∷ xs) = x ∷ keep m xs

-- The first `m` of a list from the largest to the smallest, with one more put in
put    : Nat → Entry n → List (Entry n) → List (Entry n)
placed : Nat → Entry n → Entry n → List (Entry n) → Bool → List (Entry n)
put zero    e       _        = []
put (suc m) e       []       = e ∷ []
put (suc m) (v , b) ((w , c) ∷ es) = placed m (v , b) (w , c) es (w < v)

placed m e f es true  = e ∷ keep m (f ∷ es)
placed m e f es false = f ∷ put m e es

largest-of : Nat → (Var n → Nat) → List (Var n) → List (Entry n)
largest-of m r []       = []
largest-of m r (b ∷ bs) = put m (r b , b) (largest-of m r bs)

all-values : List (Entry n) → Nat
all-values []             = 0
all-values ((v , _) ∷ es) = v + all-values es

their-names : List (Entry n) → List (Var n)
their-names []             = []
their-names ((_ , b) ∷ es) = b ∷ their-names es

-- (m - 1) times p, for the m members in the list
all-but-one : Nat → List A → Nat
all-but-one p []           = 0
all-but-one p (_ ∷ [])     = 0
all-but-one p (_ ∷ x ∷ xs) = p + all-but-one p (x ∷ xs)

-- Five members, and at least how many tuples they share. That is never 0.
record Found (n : Nat) : Set where
  constructor found
  field
    five-members : Five n
    one-less     : Nat
open Found public

shares : Found n → Nat
shares f = suc (one-less f)

-- Different members only. The search doesn't give others, but the theorems needn't know that.
as-five : List (Var n) → Nat → Maybe (Found n)
as-five ps@(a ∷ b ∷ c ∷ e ∷ o ∷ []) (suc k) = choose (different ps) (just (found (five a b c e o) k)) nothing
as-five _                           _       = nothing

module _ (ns : Family Nat n) (t : Ledger n) (st : Answers n) where

  judged-by : List (Var n) → Nat → List (Entry n) → Maybe (Found n)
  judged-by ps p es = as-five (their-names es ++ ps) (all-values es - all-but-one p es)

  -- `ps` are the anchor and `os` the other members. Five less the anchor's are wanted.
  with-anchor : List (Var n) → Nat → List (Var n) → Maybe (Found n)
  tried       : List (Var n) → Nat → List (Var n) → Maybe Nat → Maybe (Found n)
  with-anchor ps m os = tried ps m os (at-most-of ns t st ps)
  tried ps m os nothing            = nothing
  tried ps m os (just zero)        = nothing             -- an empty anchor. The others needn't be read
  tried ps m os (just p@(suc _)) = judged-by ps p (largest-of m (λ b → at-least-of ns t st (b ∷ ps)) os)

------------------------------------------------------------------------
-- 4. Several anchors

Split : Nat → Set
Split n = List (Var n) × List (Var n)

-- All choices of so many, each with the others
choices : Nat → List (Var n) → List (Split n) → List (Split n)
choices k ms rest = go k ms [] [] rest
  where
  go : Nat → List (Var _) → (chosen left : List (Var _)) → List (Split _) → List (Split _)
  go zero    ms       cs ls rest = (cs , (ms ++ ls)) ∷ rest
  go (suc k) []       cs ls rest = rest
  go (suc k) (m ∷ ms) cs ls rest = go k ms (m ∷ cs) ls (go (suc k) ms cs (m ∷ ls) rest)

data Extent : Set where
  first-one widest : Extent       -- stop at the first five, or go on and keep the largest number

wider : Found n → Maybe (Found n) → Found n
wider f nothing  = f
wider f (just g) = choose (one-less f < one-less g) g f

module _ (ns : Family Nat n) (t : Ledger n) (st : Answers n) where

  scan    : Extent → Nat → List (Split n) → Maybe (Found n)
  went-on : Extent → Nat → List (Split n) → Extent → Maybe (Found n) → Maybe (Found n)
  scan x m []               = nothing
  scan x m ((ps , os) ∷ ss) = went-on x m ss x (with-anchor ns t st ps m os)
  went-on x m ss first-one nothing  = scan x m ss
  went-on x m ss widest    nothing  = scan x m ss
  went-on x m ss first-one (just f) = just f
  went-on x m ss widest    (just f) = just (wider f (scan x m ss))

  -- Anchors of these sizes, one size after the other. The first size with a result ends the search.
  search    : Extent → List Nat → Maybe (Found n)
  next-size : Extent → List Nat → Maybe (Found n) → Maybe (Found n)
  search x []       = nothing
  search x (r ∷ rs) = next-size x rs (scan x (5 - r) (choices r (names (everyone n)) []))
  next-size x rs (just f) = just f
  next-size x rs nothing  = search x rs

------------------------------------------------------------------------
-- 5. CA36R's turn, with a look before the fours are paid. If five are found, no four is paid: the sum with fours is too small then.

module Stops (how : List (Four n) → Plan n) (as : Family (Block j) n) (ns : Family Nat n) (sizes : List Nat) where
  open Turns how as ns using (threes ; fours)

  look-first : Stand n → Ledger n → Answers n → Maybe (Found n)
  look-first (lacks₄ _ _) t st = search ns t st first-one sizes
  look-first _            t st = nothing

  -- How many fours may still be paid
  left-for : Nat → Maybe (Found n) → Nat
  left-for b₄ nothing  = b₄
  left-for b₄ (just _) = 0

  turn-unless : Nat × Nat → State n → State n × Maybe (Found n)
  turn-unless (b , b₄) s = after (threes b s)
    where
    with-found : State n → Maybe (Found n) → State n × Maybe (Found n)
    with-found s f = fours (left-for b₄ f) s , f
    after : State n → State n × Maybe (Found n)
    after s = with-found s (look-first (stand s) (ledger s) (answers s))
