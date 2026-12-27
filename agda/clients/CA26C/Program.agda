{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26C, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a query, a client, what is
-- asked, and the numbers t, u, b, c, the solver's budget and the fuel, such as
-- `csp 0 0 2 0 99 2`.
--
--   w  CA19F's `wider`     c  CA20F's `carried`     d  CA19F's `weighed-in` (without u and c)
--
--   f  CA19F     n a s  CA20F with no evidence, all draws, or the sum's keys
--
--   p  the length of the lists of `CA26C.Right`: the first question, the second one, and
--      the ordinary search
--   h  the quick question and settling if that is needed, from one report (CA24M)
--   g  the same with the landed functions, one after the other (CA24M)
--   x y  the same with CA23Q's functions, without its indexes and with both (not for f)
--
-- For the last four GHC counts what is entered.
module CA26C.Program where

open import Kics.Base
open import Kics.Runtime using (Outcome; Status; Tree; exhausted; cut; status)
open import Search.Programs using (numᴸ)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA15E.Sound using () renaming (nodes to count)
open import CA19F.Package using (Route; route; tree)
open import CA19F.Queries using (wider-offer; weighed-offer)
open import CA20F.Judge using (Verdict; it-is; unknown; no-evidence; too-little-fuel)
open import CA20F.Use using (Evidence; none; all-draws; the-sum's)
open import CA20F.Queries using (carried-offer)
open import CA22O.Use using (Indexes; indexes)
open import CA23Q.Use using (quick-one; whole-one)
open import CA24M.Settle using (Client; as-19F; as-20F; Three; final; asks-again; one-report)
open import CA26C.Lists using (length)
open import CA26C.Right using (firsts; seconds)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

private
  -- Only application in a proof. The compiled program makes the argument once (CA20H).
  once : {A B : Set} → (A → B) → A → B
  once f x = f x

bad : String
bad = "not a request\n"

listed : List (Nat × Nat) → String
listed []             = ""
listed ((x , y) ∷ xs) = " (" & primShowNat x & "," & primShowNat y & ")" & listed xs

showStatus : Status → String
showStatus exhausted = "exhausted"
showStatus cut       = "cut"

showVerdict : Verdict → String
showVerdict (it-is s)                 = showStatus s
showVerdict (unknown no-evidence)     = "unknown: no evidence"
showVerdict (unknown too-little-fuel) = "unknown: too little fuel"

three-shown : Three → String
three-shown (xs , v , s) = listed xs & " " & showVerdict v & " / " & showStatus s & "\n"

module _ (k m : Nat) where

  -- CA23Q's functions in the place of CA20F's
  by-one : Indexes → Client → Route → Tree (Nat × Nat) → String
  by-one x as-19F     r T = bad
  by-one x (as-20F v) r T = three-shown (once (λ q → fst q , snd q , final (snd q) (status (whole-one k m x v r T))) (quick-one k m x v r T))

  asked : Client → Char → Route → Tree (Nat × Nat) → String
  asked c 'p' r T = primShowNat (length (firsts k m c r T)) & " " & primShowNat (length (seconds k m c r T)) & " " & primShowNat (count m [] T) & "\n"
  asked c 'h' r T = three-shown (one-report k m c r T)
  asked c 'g' r T = three-shown (asks-again k m c r T)
  asked c 'x' r T = by-one (indexes false false) c r T
  asked c 'y' r T = by-one (indexes true true) c r T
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
  by : Char → Client → String
  by 'w' c = asked k m c d (route wider-offer [] γ) (tree wider-offer [] γ)
  by 'c' c = asked k m c d (route carried-offer [] γ) (tree carried-offer [] γ)
  by 'd' c = asked k m c d (route weighed-offer [] δ) (tree weighed-offer [] δ)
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
