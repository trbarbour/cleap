{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20H, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a search, what is asked of it,
-- and the numbers t, b, c, the solver's budget and the fuel, such as `so 4 4 2 99 5`.
-- All searches are for CA18B's payment.
--
--   A report by   p  the repaired search          u  the search as it was
--     a  the answers      w  the status of the walk     k  how many subtrees were skipped
--     v  the nodes        l  the constraints looked at  f  all five
--   An outcome by s  CA18B's settled report       t  the same from the search as it was
--                 h  CA19F's whole report         q  CA19F's quick report
--     a  the answers      s  the status                 o  both
module CA20H.Program where

open import Kics.Base
open import Kics.Runtime using (Outcome; answers; status; Status; exhausted; cut; left)
open import Kics.Types using (pairᴸ)
open import Meaning.Demand using (nat; _⊗_)
open import Search.Programs using (numᴸ)
open import Asking using (showAll; _&_)
open import CA12D.Program using (numbers; lines)
open import CA15E.Prune
open import CA18B.Syntax using (Guard)
open import CA18B.Hints using (size; key; hinted)
open import CA18B.Payment using (payment; ones; twos; keys-of; settled-report; pruned) renaming (numbers to environment)
open import CA19F.Package using (ask; ask-quick)
open import CA19F.Queries using (change-offer)
open import CA20H.Unfolded
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

Found : Set
Found = List (Nat × Nat)

-- The report as it was, for the same tree and the same keys
pruned-before : (t b c k m : Nat) → Report (size (keys-of b c)) (Nat × Nat)
pruned-before t b c k m = beginᵁ (size ks) (key ks) k m (hinted (Guard.sum payment) t (environment t b c) (pairᴸ (ones b) (twos c)) ks)
  where ks = keys-of b c

settled-before : (t b c k m : Nat) → Outcome (Nat × Nat)
settled-before t b c k m = finishᵁ (size (keys-of b c)) (key (keys-of b c)) k (pruned-before t b c k m)

bad : String
bad = "not a request\n"

showFound : Found → String
showFound = showAll (nat ⊗ nat)

showStatus : Status → String
showStatus exhausted = "exhausted"
showStatus cut       = "cut"

showTold : Told → String
showTold (it-is s) = showStatus s
showTold not-known = "not-known"

number-of : {A : Set} → List A → Nat
number-of []       = 0
number-of (_ ∷ xs) = suc (number-of xs)

reported : {n : Nat} → Char → Report n (Nat × Nat) → String
reported 'a' R = showFound (found R)
reported 'w' R = showStatus (walked R) & "\n"
reported 'k' R = primShowNat (number-of (skipped R)) & "\n"
reported 'v' R = primShowNat (visits R) & "\n"
reported 'l' R = primShowNat (looked R) & "\n"
reported 'f' R = showStatus (walked R) & " " & primShowNat (number-of (skipped R)) & " " & primShowNat (visits R) & " " & primShowNat (looked R) & showFound (found R)
reported _   R = bad

outcome-shown : Char → Outcome (Nat × Nat) → String
outcome-shown 'a' o = showFound (answers o)
outcome-shown 's' o = showStatus (status o) & "\n"
outcome-shown 'o' o = showStatus (status o) & showFound (answers o)
outcome-shown _   o = bad

quick-shown : Char → Found × Told → String
quick-shown 'a' q = showFound (fst q)
quick-shown 's' q = showTold (snd q) & "\n"
quick-shown 'o' q = showTold (snd q) & showFound (fst q)
quick-shown _   q = bad

-- The numbers arrive with the last one first.
respond : Char → Char → Maybe (List Nat) → String
respond e d (just (m ∷ k ∷ c ∷ b ∷ t ∷ [])) = by e
  where
  by : Char → String
  by 'p' = reported d (pruned t b c k m)
  by 'u' = reported d (pruned-before t b c k m)
  by 's' = outcome-shown d (settled-report t b c k m)
  by 't' = outcome-shown d (settled-before t b c k m)
  by 'h' = outcome-shown d (ask k m change-offer (left []) (((tt , numᴸ t) , numᴸ b) , numᴸ c))
  by 'q' = quick-shown d (ask-quick k m change-offer (left []) (((tt , numᴸ t) , numᴸ b) , numᴸ c))
  by _   = bad
respond _ _ _ = bad

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []                  = ""
  each ([] ∷ ls)           = each ls
  each ((e ∷ d ∷ cs) ∷ ls) = respond e d (numbers 5 cs []) & each ls
  each ((_ ∷ []) ∷ ls)     = bad & each ls
