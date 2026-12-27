{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27R, EXECUTABLE SUPPORT: the measured program, as a function from a request to what is
-- printed. It imports Agda.Builtin.Strict, so no module of the verified core may import it.
-- It uses the choice and no proof of it. A request is `<engine><query><word><before><demand> <p> <n> <l> <times>`, with
-- the fuel n and room for l entries in each record:
--
--   engine  f  always the ordinary product     m  always the limited one
--           c  the choice by the forecast, with `unknown` taken as the ordinary product
--           C  the same, with `unknown` taken as the limited one
--   query   c  `captured p`    e  `early p`    a  `late p`    t  `triangle p`    l  CA10F's `loose p`
--           u  `under-suc p`   h  `not-at-front p`            b  `barren p`
--   word    y  the caller says that `p` is a plain number     w  the caller says nothing of it
--   before  n  nothing is decided     0 1  the first key of the first tree is, as `false` or `true`
--   demand  s  status, number of pairs, sum of the first numbers and of the second ones, from the stream
--           1  the same for the first pair only        l  the pairs in order, from the stream
--           t  the pairs in order, each with its spare fuel and the bits it decided, from the outcome
--           e  how many entries are made, those of the records that are given up included
--           w  how often each product is chosen, the ordinary one first. The caller's word is another one each time, and
--              no tree is made.
--   times   how often it is all done, each time for a caller with another decision on a key that no tree has, and with
--           the choice made anew.
module CA27R.Program where

open import Kics.Base
open import Kics.Runtime
open import Kics.Types hiding (module Pair ; pair)
open import Asking using (number ; last ; _&_)
open import Meaning.Demand using (Exp ; ∅ ; _▸_ ; nat ; _⊗_)
open import Search.Programs using (numᴸ)
open import CA10F.Workload using (triangleᴸ ; triangleᴱ ; looseᴸ ; looseᴱ)
open import CA13A.Stream using (Stream ; yield ; done ; final)
open import CA13I.Keys using (keys)
open import CA13I.Replay using (Trace ; trace)
open import CA21N.Programs using (capturedᴸ ; capturedᴱ)
open import CA26M.Order using (Shapes ; Whose ; none ; any ; shape)
open import CA26M.Programs
open import CA27R.Choice
open import CA27R.Programs using (barrenᴸ ; barrenᴱ)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Strict using (primForce)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

Source : Set
Source = Exp (∅ ▸ nat) (nat ⊗ nat)

query : Char → Maybe (Source × (Supply → Natᴸ → Pairᴸ))
query 'c' = just (capturedᴱ , capturedᴸ)
query 'e' = just (earlyᴱ , earlyᴸ)
query 'a' = just (lateᴱ , lateᴸ)
query 't' = just (triangleᴱ , triangleᴸ)
query 'l' = just (looseᴱ , looseᴸ)
query 'u' = just (under-sucᴱ , under-sucᴸ)
query 'h' = just (not-at-frontᴱ , not-at-frontᴸ)
query 'b' = just (barrenᴱ , barrenᴸ)
query _   = nothing

-- What the caller says of the number
said : Bool → Shapes ∅ (∅ ▸ nat)
said plain = tt , shape (keys-of plain) plain nothing
  where
  keys-of : Bool → Whose
  keys-of true  = none
  keys-of false = any

word : Char → Maybe Bool
word 'y' = just true
word 'w' = just false
word _   = nothing

-- Which product, from the source term and the caller's word
engine : Char → Maybe (Source → Bool → Product)
engine 'f' = just λ e plain → ordinary
engine 'm' = just λ e plain → limited
engine 'c' = just λ e plain → Chosen.choice-made (where-it-pays ordinary) e (said plain)
engine 'C' = just λ e plain → Chosen.choice-made (where-it-pays limited) e (said plain)
engine _   = nothing

opposite : Bool → Bool
opposite true  = false
opposite false = true

-- What the caller says changes from one time to the next, so nothing can be kept.
chosen : Nat → (Bool → Product) → Bool → (a b : Nat) → String
chosen zero    f plain a b = primShowNat a & " " & primShowNat b & "\n"
chosen (suc j) f plain a b = add (f plain)
  where
  add : Product → String
  add ordinary = primForce (suc a) λ a → chosen j f (opposite plain) a b
  add limited  = primForce (suc b) λ b → chosen j f (opposite plain) a b

------------------------------------------------------------------------
-- What is printed

-- The answers can be read before the status is known.
collected : {A : Set} → Stream A → Outcome A
collected s = outcome (all-of s) (final s)
  where
  all-of : Stream _ → List _
  all-of (yield x s) = x ∷ all-of s
  all-of (done _)    = []

-- The first pair. Neither the others nor the status are looked at.
first-one : Outcome (Nat × Nat) → Outcome (Nat × Nat)
first-one o = outcome (only (answers o)) exhausted
  where
  only : List (Nat × Nat) → List (Nat × Nat)
  only []      = []
  only (x ∷ _) = x ∷ []

record Sums : Set where
  constructor sums
  field
    whole-so-far : Status
    many first second : Nat

add-up : Outcome (Nat × Nat) → Sums → Sums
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

listed : Outcome (Nat × Nat) → String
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

times : Nat → (Decisions → Outcome (Nat × Nat)) → Decisions → Sums → Sums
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

-- The two trees are made once for all times, whatever the engine.
answer : (e q w b d : Char) → (p n l j : Nat) → String
answer e q w b d p n l j = with-all (engine e) (query q) (word w)
  where
  module _ (which : ⊤ → Product) (t u : Tree Nat) where
    stream-of : Decisions → Outcome (Nat × Nat)
    stream-of δ = collected (in-turn (which tt) l n δ t u)
    with-trees : Char → Maybe Decisions → String
    with-trees 's' (just δ) = shown (times j stream-of δ (sums exhausted 0 0 0))
    with-trees '1' (just δ) = shown (times j (λ ε → first-one (stream-of ε)) δ (sums exhausted 0 0 0))
    with-trees 'l' (just δ) = lists j (λ ε → listed (stream-of ε)) δ
    with-trees 't' (just δ) = lists j (λ ε → with-traces (with-states (which tt) l n ε t u)) δ
    with-trees 'e' (just δ) = lists j (λ ε → primShowNat (entries (which tt) l n ε t u) & "\n") δ
    with-trees _   _        = refusal
  with-all : Maybe (Source → Bool → Product) → Maybe (Source × (Supply → Natᴸ → Pairᴸ)) → Maybe Bool → String
  with-all (just c) (just (e , f)) (just plain) = by d
    where
    by : Char → String
    by 'w' = chosen j (c e) plain 0 0
    by d   = shareᴸ (fields (f (left []) (numᴸ p))) λ v → with-trees (λ _ → c e plain) (fst v) (snd v) d (before b (fst v))
  with-all _ _ _ = refusal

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
  serve : (e q w b d : Char) → Maybe (List Nat) → String
  serve e q w b d (just (p ∷ n ∷ l ∷ j ∷ [])) = answer e q w b d p n l j
  serve e q w b d _                           = refusal
  read : List Char → String
  read (e ∷ q ∷ w ∷ b ∷ d ∷ ' ' ∷ cs) = serve e q w b d (numbers 3 cs)
  read _                          = refusal
