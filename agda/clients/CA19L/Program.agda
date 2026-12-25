{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19L, EXECUTABLE SUPPORT: the measured program, as a function from a request to what
-- is printed. It imports Agda.Builtin.Strict, so no module of the verified core may import it.
-- A request is `<engine><callers><demand> <p> <n> <g> <q>`:
--
--   engine  f  every caller is searched for
--           k  the first caller's round is recorded; a hit reads it, a miss searches
--           m  the same, but a miss searches by recording, and replaces the record
--           u  the first record is used UNCHECKED. It is right only where all callers fit, and
--              shows what the check costs
--           h  the first caller's two rounds are recorded, and both are read on a hit
--   callers n  the callers of the second number of `loose p`, one for each first number, all
--              with the limit n
--           w  the same with what each of them has left of ONE limit n, as inside one search
--           t  the callers of the second number of `triangle p`, all with the limit n
--           s  the numbers are exchanged: the small tree, once for each answer of the large one
--           e  like n, but every caller has also decided the first key of the record's list, and
--              two neighbours have decided it differently
--           l  like e, with the last key of the list
--           r  like l, but the first caller has decided it the other way
--   demand  1  after one round: answers, their sum, waiting choices, decisions in their paths
--           2  the same after another round, whose limit is g + 1 higher
--           s  the record: questions asked, questions kept, answers, their decisions, waiting
--              choices, their decisions; and how many callers hit it
--           r  one round, each reply with its caller, and each value with its place in the tree
--   q       the transitions that a round may take. It has to be enough for the round.
module CA19L.Program where

open import Kics.Base
open import Kics.Runtime
open import Asking using (number ; last ; _&_)
open import CA13I.Replay using (Trace ; value ; made ; spare ; traced ; each-of)
open import CA14G.Machine
open import CA16C.Footprint using (Need ; footprint ; matches)
open import CA17A.Words using (Word ; marked)
open import CA18E.Rebase using (first ; asks ; ran ; owing ; own ; restored ; Round)
open import CA16C.Footprint using (traces)
open import CA19L.Record
open import CA19L.Query
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Strict using (primForce)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)
open Keep

------------------------------------------------------------------------
-- Callers, each with its limit

Caller : Set
Caller = Nat × Decisions

record Work : Set where
  constructor work
  field
    tree  : Tree Nat
    given : List Caller

all-with : Nat → List Decisions → List Caller
all-with n = each-of (n ,_)

complete : Nat → Nat
complete p = suc (p + p)

deciding : ID → Bool → List Caller → List Caller
deciding i b []             = []
deciding i b ((n , ε) ∷ cs) = (n , (i , b) ∷ ε) ∷ deciding i (if b then false else true) cs
  where
  if_then_else_ : Bool → Bool → Bool → Bool
  if true  then x else y = x
  if false then x else y = y

key-at : Char → List Need → ID
key-at 'e' ((i , _) ∷ _)      = i
key-at _   ((i , _) ∷ [])     = i
key-at c   (_ ∷ xs@(_ ∷ _))   = key-at c xs
key-at _   []                 = []

-- A last caller without decisions of its own keeps the lists from being empty.
works : Char → Nat → Nat → Maybe Work
works 'n' p n = just (work (second-number p) (all-with n (callers p)))
works 'w' p n = just (work (second-number p) (each-of (λ o → spare o , made o) (occurrences p n)))
works 't' p n = just (work (same-second p) (all-with n (triangle-callers p)))
works 's' p n = just (work (first-number p) (all-with n (each-of made (answers (traced (complete p) [] (second-number p))))))
works 'e' p n = just (work (second-number p) (deciding (key-at 'e' (needs (keep (second-number p) n []))) false (all-with n (callers p))))
works 'l' p n = just (work (second-number p) (deciding (key-at 'l' (needs (keep (second-number p) n []))) false (all-with n (callers p))))
works 'r' p n = just (work (second-number p) (deciding (key-at 'l' (needs (keep (second-number p) n []))) true (all-with n (callers p))))
works _   p n = nothing

------------------------------------------------------------------------
-- What is forced of a state, the same for every engine

record Sums : Set where
  constructor sums
  field
    many total waiting deciding′ : Nat

length-on : {A : Set} → List A → Nat → Nat
length-on []       n = n
length-on (_ ∷ xs) n = primForce (suc n) (length-on xs)

look : State Nat → Sums → Sums
look (state vs _ ws) (sums a b c d) = values vs a b
  where
  choices : List (Waiting Nat) → (a b c d : Nat) → Sums
  choices []       a b c d = sums a b c d
  choices (w ∷ ws) a b c d = primForce (suc c) λ c → primForce (length-on (path w) d) λ d → choices ws a b c d
  values : List Nat → (a b : Nat) → Sums
  values []       a b = choices ws a b c d
  values (v ∷ vs) a b = primForce (suc a) λ a → primForce (b + v) λ b → values vs a b

each : (Caller → State Nat) → List Caller → Sums → Sums
each f []       s = s
each f (c ∷ cs) s = primForce (look (f c) s) (each f cs)

nothing-yet : Sums
nothing-yet = sums 0 0 0 0

shown : Sums → String
shown (sums a b c d) = primShowNat a & " " & primShowNat b & " " & primShowNat c & " " & primShowNat d & "\n"

------------------------------------------------------------------------
-- The engines. `on` is what the client does with the state of a finished first round.

module Engines (t : Tree Nat) (q : Nat) (on : State Nat → State Nat) where

  searched : Caller → State Nat
  searched (n , ε) = resume q (start n ε t)

  recording : Caller → Any t
  recording (n , ε) = any n (keep t n ε)

  read : Any t → Decisions → State Nat
  read r ε = restored [] ε (page (for-it r))

  fresh : List Caller → Sums
  fresh cs = each (λ c → on (searched c)) cs nothing-yet

  unchecked : List Caller → Sums
  unchecked []       = nothing-yet
  unchecked (c ∷ cs) = shareᴸ (recording c) λ r → each (λ d → on (read r (snd d))) (c ∷ cs) nothing-yet

  -- The caller that is recorded for is served from the record without a check.
  kept-first : List Caller → Sums
  kept-first []       = nothing-yet
  kept-first (c ∷ cs) = shareᴸ (recording c) λ r → primForce (look (on (read r (snd c))) nothing-yet) (each (λ d → on (checked (fits r (fst d) (snd d)) r d)) cs)
    where
    checked : Bool → Any t → Caller → State Nat
    checked true  r d = read r (snd d)
    checked false r d = searched d

  replacing : List Caller → Sums
  replacing []       = nothing-yet
  replacing (c ∷ cs) = shareᴸ (recording c) λ r → primForce (look (on (read r (snd c))) nothing-yet) (go r cs)
    where
    go  : Any t → List Caller → Sums → Sums
    go′ : Bool → Any t → Caller → List Caller → Sums → Sums
    go r []       s = s
    go r (d ∷ ds) s = go′ (fits r (fst d) (snd d)) r d ds s
    go′ true  r d ds s = primForce (look (on (read r (snd d))) s) (go r ds)
    go′ false r d ds s = shareᴸ (recording d) λ r → primForce (look (on (read r (snd d))) s) (go r ds)

both-rounds : Tree Nat → (g q : Nat) → List Caller → Sums
both-rounds t g q []             = nothing-yet
both-rounds t g q ((n , ε) ∷ cs) = shareᴸ (keep-both t n g ε) λ k → each (λ d → serve-both q k g (snd d)) ((n , ε) ∷ cs) nothing-yet

------------------------------------------------------------------------
-- The record, and replies with labels

sizes : Tree Nat → List Caller → String
sizes t []               = "no caller\n"
sizes t ((n , ε) ∷ cs) = shareᴸ (any n (keep t n ε)) λ r → shareᴸ (page (for-it r)) λ p →
  primShowNat (length-on (asks p) 0) & " " & primShowNat (length-on (needs (for-it r)) 0) & " " &
  primShowNat (length-on (answers (traces (ran p))) 0) & " " & primShowNat (lengths (each-of made (answers (traces (ran p)))) 0) & " " &
  primShowNat (length-on (owing p) 0) & " " & primShowNat (lengths (each-of own (owing p)) 0) & " " & primShowNat (hits r cs 0) & " of " & primShowNat (length-on cs 0) & "\n"
  where
  lengths : List Decisions → Nat → Nat
  lengths []       n = n
  lengths (δ ∷ δs) n = primForce (length-on δ n) (lengths δs)
  count : Bool → Nat → Nat
  count true  n = suc n
  count false n = n
  hits : Any t → List Caller → Nat → Nat
  hits r []             n = n
  hits r ((m , ε) ∷ cs) n = primForce (count (fits r m ε) n) (hits r cs)

module Labelled (t : Tree Nat) (q : Nat) where
  t′ : Tree (Word × Nat)
  t′ = marked t

  place : Word → String
  place []          = ""
  place (false ∷ w) = "0" & place w
  place (true ∷ w)  = "1" & place w

  reply : List (Word × Nat) → String → String
  reply []             s = s
  reply ((w , v) ∷ vs) s = reply vs (primShowNat v & "@" & place w & " " & s)

  -- The replies in the order of the search; `latest` has the last one first.
  replies : Nat → (Caller → State (Word × Nat)) → List Caller → String
  replies j f []       = "end\n"
  replies j f (c ∷ cs) = primShowNat j & ": " & reply (latest (f c)) "" & "; " & replies (suc j) f cs

  fresh : List Caller → String
  fresh = replies 0 λ c → resume q (start (fst c) (snd c) t′)

  kept-first : List Caller → String
  kept-first []       = "end\n"
  kept-first (c ∷ cs) = shareᴸ (any (fst c) (keep t′ (fst c) (snd c))) λ r → replies 0 (λ d → by (fits r (fst d) (snd d)) r d) (c ∷ cs)
    where
    by : Bool → Any t′ → Caller → State (Word × Nat)
    by true  r d = restored [] (snd d) (page (for-it r))
    by false r d = resume q (start (fst d) (snd d) t′)

  unchecked : List Caller → String
  unchecked []       = "end\n"
  unchecked (c ∷ cs) = shareᴸ (any (fst c) (keep t′ (fst c) (snd c))) λ r → replies 0 (λ d → restored [] (snd d) (page (for-it r))) (c ∷ cs)

------------------------------------------------------------------------
-- Requests

refusal : String
refusal = "not a request\n"

begin : Char → Char → (g q : Nat) → Work → String
begin e '1' g q (work t cs) = go e
  where
  open Engines t q (λ σ → σ)
  go : Char → String
  go 'f' = shown (fresh cs)
  go 'k' = shown (kept-first cs)
  go 'm' = shown (replacing cs)
  go 'u' = shown (unchecked cs)
  go _   = refusal
begin e '2' g q (work t cs) = go e
  where
  open Engines t q (λ σ → resume q (raise g σ))
  go : Char → String
  go 'f' = shown (fresh cs)
  go 'k' = shown (kept-first cs)
  go 'm' = shown (replacing cs)
  go 'h' = shown (both-rounds t g q cs)
  go _   = refusal
begin 'k' 's' g q (work t cs) = sizes t cs
begin e 'r' g q (work t cs) = go e
  where
  go : Char → String
  go 'f' = Labelled.fresh t q cs
  go 'k' = Labelled.kept-first t q cs
  go 'u' = Labelled.unchecked t q cs
  go _   = refusal
begin _ _ _ _ _ = refusal

numbers : Nat → List Char → Maybe (List Nat)
numbers zero    cs with last cs
... | just n  = just (n ∷ [])
... | nothing = nothing
numbers (suc m) cs with number cs
... | just (n , ' ' ∷ ds) = more (numbers m ds)
  where
  more : Maybe (List Nat) → Maybe (List Nat)
  more (just ns) = just (n ∷ ns)
  more nothing   = nothing
... | _ = nothing

program : String → String
program input = read (primStringToList input)
  where
  -- One number for all callers would be wrong for `h` if their limits differ.
  allowed : Char → Char → Bool
  allowed 'h' 'w' = false
  allowed _   _   = true

  asked-for : Char → Char → Char → Maybe (List Nat) → String
  asked-for e c d (just (p ∷ n ∷ g ∷ q ∷ [])) with allowed e c | works c p n
  ... | true | just w = begin e d g q w
  ... | _    | _      = refusal
  asked-for _ _ _ _ = refusal

  read : List Char → String
  read (e ∷ c ∷ d ∷ ' ' ∷ cs) = asked-for e c d (numbers 3 cs)
  read _                      = refusal
