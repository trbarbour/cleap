{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25A, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a query, a way to ask it, what
-- is asked, and the numbers t, n, a, the solver's budget and the fuel, such as
-- `lsq 1 2 2 2 1`.
--
--   l  `late`    t  `late-twice`    e  `early`    u  `spare`    h  `shown`
--   w  CA19F's `wider` with u = n, b = a and c = 1    c  CA20F's `carried` with the same
--   d  CA19F's `weighed-in` with b = n (without a)
--
--   f  CA19F as it landed    s  CA20F with the evidence of all draws    m  one key more
--
--   q  the verdict and the answers     v  nodes     l  constraints     k  the solver's keys
module CA25A.Program where

open import Kics.Base
open import Kics.Runtime using (Supply; Status; Tree; exhausted; cut)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import Asking using (showAll; _&_)
open import CA12D.Program using (numbers; lines)
open import CA15E.Prune using (Report; Told; not-known; visits; looked) renaming (it-is to told-is)
open import CA18B.Hints using (size)
open import CA19F.Program using (Point; keys-of)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree; report-at) renaming (quick to quick-landed)
open import CA19F.Queries using (wider-offer; weighed-offer)
open import CA20F.Support using (support)
open import CA20F.Judge using (Verdict; it-is; unknown; no-evidence; too-little-fuel)
open import CA20F.Use using (all-draws; report-with; quick)
open import CA20F.Queries using (carried-offer)
open import CA25A.Queries
open import CA25A.Use
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

bad : String
bad = "not a request\n"

show-status : Status → String
show-status exhausted = "exhausted"
show-status cut       = "cut"

show-told : Told → String
show-told (told-is s) = show-status s
show-told not-known   = "unknown"

show-verdict : Verdict → String
show-verdict (it-is s)                 = show-status s
show-verdict (unknown no-evidence)     = "unknown: no evidence"
show-verdict (unknown too-little-fuel) = "unknown: too little fuel"

number : Nat → String
number n = primShowNat n & "\n"

-- One way to ask: how many keys, the report, the verdict in words and the answers
printed : Char → {n : Nat} → Report n (Nat × Nat) → String → List (Nat × Nat) → String
printed 'q' r w as = w & showAll (nat ⊗ nat) as
printed 'v' r w as = number (visits r)
printed 'l' r w as = number (looked r)
printed 'k' {n} r w as = number n
printed _   r w as = bad

module _ (k m t : Nat) (P : Point) (T : Tree (Nat × Nat)) where

  asked : Char → Char → String
  asked 'f' d = let as , w = quick-landed k m (hints-for t P) T in printed d (report-at k m t P) (show-told w) as
  asked 's' d = let as , w = quick k m all-draws (hints-for t P) T in printed d (report-with k m (support P) t P) (show-verdict w) as
  asked 'm' d = let as , w = safe k m all-draws (hints-for t P) T in printed d (safe-report k m t P) (show-verdict w) as
  asked _   d = bad

on-route : Char → Char → (k m : Nat) → Route → Tree (Nat × Nat) → String
on-route e d k m (hints-for t P) T = asked k m t P T e d
on-route e d k m plain           T = bad

-- The numbers arrive with the last one first.
respond : Char → Char → Char → Maybe (List Nat) → String
respond q e d (just (m ∷ k ∷ a ∷ n ∷ t ∷ [])) = by q
  where
  ask : {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} → Offer e f → Envᴸ Δ → String
  ask o γ = on-route e d k m (route o [] γ) (tree o [] γ)
  three : Envᴸ (∅ ▸ nat ▸ nat ▸ nat)
  three = ((tt , numᴸ t) , numᴸ n) , numᴸ a
  four : Envᴸ (∅ ▸ nat ▸ nat ▸ nat ▸ nat)
  four = three , numᴸ 1
  by : Char → String
  by 'l' = ask late-offer three
  by 't' = ask late-twice-offer three
  by 'e' = ask early-offer three
  by 'u' = ask spare-offer three
  by 'h' = ask shown-offer three
  by 'w' = ask wider-offer four
  by 'c' = ask carried-offer four
  by 'd' = ask weighed-offer ((tt , numᴸ n) , numᴸ t)
  by _   = bad
respond _ _ _ _ = bad

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []                      = ""
  each ([] ∷ ls)               = each ls
  each ((q ∷ e ∷ d ∷ cs) ∷ ls) = respond q e d (numbers 5 cs []) & each ls
  each (_ ∷ ls)                = bad & each ls
