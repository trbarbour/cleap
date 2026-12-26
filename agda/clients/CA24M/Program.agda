{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24M, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a query, a client, what is
-- asked, and the numbers t, u, b, c, the solver's budget and the fuel, such as
-- `wsg 4 3 4 2 99 6`.
--
--   w  CA19F's `wider`   c  `carried`   d  `weighed-in` (without u and c)   f  `area`, without a package (without u)
--
--   f  CA19F     n  CA20F, no evidence     a  CA20F, all draws     s  CA20F, the sum's keys
--
--   a  the answers     j  the verdict     q  both     o  the settled outcome alone
--   g  both, then the status, settled by a second question if the verdict is unknown
--   h  the same from one report     r  the search without a package     w  how many skipped subtrees the test leaves open, of how many
module CA24M.Program where

open import Kics.Base
open import Kics.Runtime using (Outcome; outcome; Status; Tree; exhausted; cut)
open import Search.Programs using (numᴸ)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA15E.Prune using (Report; Skip; skipped; ample)
open import CA18B.Hints using (size; key)
open import CA19F.Program using (keys-of)
open import CA19F.Package using (Route; hints-for; plain; route; tree; report-at)
open import CA19F.Queries using (wider-offer; weighed-offer; area-offer)
open import CA20F.Judge using (Verdict; it-is; unknown; no-evidence; too-little-fuel; ends)
open import CA20F.Use using (none; all-draws; the-sum's; priced; report-on)
open import CA20F.Queries using (carried-offer)
open import CA24M.Settle
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

Pairs : Set
Pairs = List (Nat × Nat)

bad : String
bad = "not a request\n"

listed : Pairs → String
listed []             = ""
listed ((x , y) ∷ xs) = " (" & primShowNat x & "," & primShowNat y & ")" & listed xs

showStatus : Status → String
showStatus exhausted = "exhausted"
showStatus cut       = "cut"

showVerdict : Verdict → String
showVerdict (it-is s)                 = showStatus s
showVerdict (unknown no-evidence)     = "unknown: no evidence"
showVerdict (unknown too-little-fuel) = "unknown: too little fuel"

outcome-shown : Outcome (Nat × Nat) → String
outcome-shown (outcome xs s) = showStatus s & listed xs & "\n"

three-shown : Three → String
three-shown (xs , v , s) = listed xs & " " & showVerdict v & " / " & showStatus s & "\n"

both-shown : Pairs × Verdict → String
both-shown (xs , v) = listed xs & " " & showVerdict v & "\n"

length : {A : Set} → List A → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

owed-shown : {n : Nat} → (Skip n (Nat × Nat) → Bool) → List (Skip n (Nat × Nat)) → String
owed-shown test us = primShowNat (owed test us) & " of " & primShowNat (length us) & "\n"

module _ (k m : Nat) where

  open-shown : Client → Route → String
  open-shown as-19F     (hints-for t P) = owed-shown (ample (size (keys-of P)) (key (keys-of P)) k) (skipped (report-at k m t P))
  open-shown (as-20F v) (hints-for t P) = owed-shown (ends (priced v P)) (skipped (report-on k m t P))
  open-shown _          plain           = bad

  asked : Client → Char → Route → Tree (Nat × Nat) → String
  asked c 'a' r T = listed (fst (quick-of k m c r T)) & "\n"
  asked c 'j' r T = showVerdict (snd (quick-of k m c r T)) & "\n"
  asked c 'q' r T = both-shown (quick-of k m c r T)
  asked c 'o' r T = outcome-shown (whole-of k m c r T)
  asked c 'g' r T = three-shown (asks-again k m c r T)
  asked c 'h' r T = three-shown (one-report k m c r T)
  asked c 'r' r T = outcome-shown (whole-of k m c plain T)
  asked c 'w' r T = open-shown c r
  asked _ _   r T = bad

client : Char → Maybe Client
client 'f' = just as-19F
client 'n' = just (as-20F none)
client 'a' = just (as-20F all-draws)
client 's' = just (as-20F the-sum's)
client _   = nothing

-- The numbers arrive with the last one first.
respond : (query client demand : Char) → Maybe (List Nat) → String
respond q c d (just (m ∷ k ∷ n ∷ b ∷ u ∷ t ∷ [])) = by-client (client c)
  where
  γ = (((tt , numᴸ t) , numᴸ u) , numᴸ b) , numᴸ n
  δ = (tt , numᴸ b) , numᴸ t
  ε = ((tt , numᴸ t) , numᴸ b) , numᴸ n
  by : Char → Client → String
  by 'w' c = asked k m c d (route wider-offer [] γ) (tree wider-offer [] γ)
  by 'c' c = asked k m c d (route carried-offer [] γ) (tree carried-offer [] γ)
  by 'd' c = asked k m c d (route weighed-offer [] δ) (tree weighed-offer [] δ)
  by 'f' c = asked k m c d (route area-offer [] ε) (tree area-offer [] ε)
  by _   c = bad
  by-client : Maybe Client → String
  by-client (just c) = by q c
  by-client nothing  = bad
respond _ _ _ _ = bad

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []                      = ""
  each ([] ∷ ls)               = each ls
  each ((q ∷ c ∷ d ∷ cs) ∷ ls) = respond q c d (numbers 6 cs []) & each ls
  each (_ ∷ ls)                = bad & each ls
