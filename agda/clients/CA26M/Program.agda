{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26M, EXECUTABLE SUPPORT: the measured program, as a function from a request to what is
-- printed. It imports Agda.Builtin.Strict, so no module of the verified core may import it.
-- It uses the criterion and no proof of it. A request is `<what><query><before> <p> <n> <times>`,
-- with the limit n:
--
--   what    v  what is read off the source term, `times` over, each time asked anew: how often the criterion says
--              `shared-first`, `shared-only` and `unknown`, and how often CA21N's check says that no key is shared.
--              The first, third, ... time the caller says that `p` is a plain number, and the others that it can be anything.
--           r  `records` for the keys of the second tree, and the number of successes of the first tree
--           s  CA24N's product, records in scope                f  the search of the pair
--              Both print the status, the number of pairs, and the sums of the first and of the second numbers.
--   query   c  `captured p`    e  `early p`    a  `late p`    t  `triangle p`    l  CA10F's `loose p`
--           u  `under-suc p`   h  `not-at-front p`
--   before  n  nothing is decided     0 1  the first key of the first tree is, as `false` or `true`
--   times   how often it is all done, each time for a caller with another decision on a key that no tree has. `r` is done once.
module CA26M.Program where

open import Kics.Base
open import Kics.Runtime
open import Kics.Types hiding (module Pair ; pair)
open import Asking using (number ; last ; _&_)
open import Meaning.Demand using (Exp ; ∅ ; _▸_ ; nat ; _⊗_)
open import Search.Programs using (numᴸ)
open import CA10F.Workload using (triangleᴸ ; triangleᴱ ; looseᴸ ; looseᴱ)
open import CA13I.Keys using (keys ; known)
open import CA20L.Product using (pair)
open import CA21N.Programs using (capturedᴸ ; capturedᴱ)
open import CA21N.Split using (split)
open import CA22K.Condition using (trimmed)
open import CA22K.Tests using (distinct)
open import CA24N.Reach using (module Reached-pairs)
open import CA26M.Count using (records ; successes)
open import CA26M.Forecast using (Forecast ; shared-first ; shared-only ; unknown ; forecast)
open import CA26M.Order using (Whose ; none ; any ; shape)
open import CA26M.Programs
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
query _   = nothing

fields : Pairᴸ → Tree Nat × Tree Nat
fields (pairᴸ a b)     = observeNat a , observeNat b
fields (choiceᴾ i l r) = fail , fail
fields failᴾ           = fail , fail

------------------------------------------------------------------------
-- The source term

record Tally : Set where
  constructor tally
  field
    firsts onlys unknowns apart : Nat

say : Forecast → Bool → Tally → Tally
say w s (tally a b c d) = go w (if-yes s d)
  where
  if-yes : Bool → Nat → Nat
  if-yes true  d = suc d
  if-yes false d = d
  go : Forecast → Nat → Tally
  go shared-first d = primForce (suc a) λ a → primForce d λ d → tally a b c d
  go shared-only  d = primForce (suc b) λ b → primForce d λ d → tally a b c d
  go unknown      d = primForce (suc c) λ c → primForce d λ d → tally a b c d

opposite : Bool → Bool
opposite true  = false
opposite false = true

-- What the caller says changes from one time to the next, so nothing can be kept.
verdicts : Nat → Bool → Source → Tally → Tally
verdicts zero    plain e t = t
verdicts (suc j) plain e t = primForce (say (forecast e (tt , shape (keys-of plain) plain nothing)) (split 1 e (tt , (tt , opposite plain))) t) (verdicts j (opposite plain) e)
  where
  keys-of : Bool → Whose
  keys-of true  = none
  keys-of false = any

------------------------------------------------------------------------
-- The trees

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

shown : Sums → String
shown (sums z a b c) = primForce a λ a → how z & " " & primShowNat a & " " & primShowNat b & " " & primShowNat c & "\n"
  where
  how : Status → String
  how exhausted = "exhausted"
  how cut       = "cut"

-- The keys of the generated trees end with `false`.
marks : Nat → ID
marks zero    = true ∷ true ∷ []
marks (suc j) = false ∷ marks j

times : Nat → (Decisions → Outcome (Nat × Nat)) → Decisions → Sums → Sums
times zero    f δ s = s
times (suc j) f δ s = primForce (add-up (f ((marks j , true) ∷ δ)) s) (times j f δ)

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

counted : (t u : Tree Nat) → Nat → Decisions → String
counted t u n δ = shareᴸ (distinct (trimmed n δ u)) λ ks → primShowNat (records (λ i → known i ks) n δ t) & " " & primShowNat (successes n δ t) & "\n"

------------------------------------------------------------------------
-- Requests

refusal : String
refusal = "not a request\n"

answer : Char → Char → Char → (p n j : Nat) → String
answer w q b p n j = with-query w (query q)
  where
  read-off : Tally → String
  read-off (tally a b c d) = primShowNat a & " " & primShowNat b & " " & primShowNat c & " " & primShowNat d & "\n"
  by-search : (t u : Tree Nat) → Decisions → Outcome (Nat × Nat)
  by-search t u = shareᴸ (pair t u) λ v δ → search n δ v
  with-trees : Char → Tree Nat × Tree Nat → Maybe Decisions → String
  with-trees 'r' (t , u) (just δ) = counted t u n δ
  with-trees 's' (t , u) (just δ) = shown (times j (λ ε → Reached-pairs.in-scope n ε t u) δ (sums exhausted 0 0 0))
  with-trees 'f' (t , u) (just δ) = shown (times j (by-search t u) δ (sums exhausted 0 0 0))
  with-trees _   _       _        = refusal
  with-query : Char → Maybe (Source × (Supply → Natᴸ → Pairᴸ)) → String
  with-query 'v' (just (e , _)) = read-off (verdicts j true e (tally 0 0 0 0))
  with-query w   (just (_ , f)) = shareᴸ (fields (f (left []) (numᴸ p))) λ v → with-trees w v (before b (fst v))
  with-query _   nothing        = refusal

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
  read (w ∷ q ∷ b ∷ ' ' ∷ cs) with three cs
  ... | just (p , (n , j)) = answer w q b p n j
  ... | nothing            = refusal
  read _ = refusal
