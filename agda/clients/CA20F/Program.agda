{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20F, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a query, a way to ask it, what
-- is asked, and the numbers t, u, b, c, the solver's budget and the fuel, such as
-- `wsq 4 3 4 2 99 6`.
--
--   w  CA19F's `wider`     c  `carried`     d  CA19F's `weighed-in` (without u and c)
--
--   n a s  the sum's keys, with no evidence, all draws, or the sum's keys
--   f      CA19F as it landed: the keys of all draws for both
--   z      the control: the sum's keys have fuel, so the status is `exhausted`
--   x      the control: the sum's keys, one of them forgotten in the evidence
--
--   q  the answers and the verdict     o  the settled outcome     j  the verdict
--   a  the answers     v  nodes     l  constraints     k  the solver's keys     e  the keys counted for the status
module CA20F.Program where

open import Kics.Base
open import Kics.Runtime using (ID; Outcome; outcome; answers; status; Status; Tree; exhausted; cut)
open import Meaning.Demand using (nat; _⊗_)
open import Search.Programs using (numᴸ)
open import Asking using (showAll; _&_)
open import CA12D.Program using (numbers; lines)
open import CA15E.Prune hiding (finish)
open import CA18B.Hints using (size)
open import CA19F.Package using (Route; hints-for; plain; route; tree; report-at) renaming (quick to quick′; whole to whole′)
open import CA19F.Program using (Point; keys-of)
open import CA19F.Queries using (wider-offer; weighed-offer)
open import CA20F.Support
open import CA20F.Judge
open import CA20F.Use
open import CA20F.Queries using (carried-offer)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

bad : String
bad = "not a request\n"

showStatus : Status → String
showStatus exhausted = "exhausted"
showStatus cut       = "cut"

showVerdict : Verdict → String
showVerdict (it-is s)                 = showStatus s
showVerdict (unknown no-evidence)     = "unknown: no evidence"
showVerdict (unknown too-little-fuel) = "unknown: too little fuel"

from-told : Told → Verdict
from-told (it-is s) = it-is s
from-told not-known = unknown too-little-fuel

Pairs : Set
Pairs = List (Nat × Nat)

count-of : Priced → String
count-of nothing   = "none\n"
count-of (just js) = primShowNat (size js) & "\n"

-- One way to ask: its report, the verdict on it, the outcome, and the keys of the status
record Way : Set where
  constructor way
  field
    unknowns : Nat
    its      : Report unknowns (Nat × Nat)
    verdict  : Verdict
    settled  : Outcome (Nat × Nat)
    counted  : Priced

shown : Char → Way → String
shown 'q' w = showVerdict (Way.verdict w) & showAll (nat ⊗ nat) (found (Way.its w))
shown 'o' w = showStatus (status (Way.settled w)) & showAll (nat ⊗ nat) (answers (Way.settled w))
shown 'j' w = showVerdict (Way.verdict w) & "\n"
shown 'a' w = showAll (nat ⊗ nat) (found (Way.its w))
shown 'v' w = primShowNat (visits (Way.its w)) & "\n"
shown 'l' w = primShowNat (looked (Way.its w)) & "\n"
shown 'k' w = primShowNat (Way.unknowns w) & "\n"
shown 'e' w = count-of (Way.counted w)
shown _   w = bad

but-first : List ID → List ID
but-first []       = []
but-first (_ ∷ ks) = ks

module _ (k m t : Nat) (P : Point) where

  by-evidence : Evidence → Way
  by-evidence v = way (size (support P)) (report-on k m t P) (judge (priced v P) (report-on k m t P)) (finish (priced v P) (report-on k m t P)) (priced v P)

  with-list : List ID → Way
  with-list js = way (size (support P)) (report-on k m t P) (judge (just js) (report-on k m t P)) (finish (just js) (report-on k m t P)) (just js)

  as-landed : Tree (Nat × Nat) → Way
  as-landed T = way (size (keys-of P)) (report-at k m t P) (from-told (snd (quick′ k m (hints-for t P) T))) (whole′ k m (hints-for t P) T) (just (keys-of P))

  free : Bool → Way
  free b = way (size (support P)) (report-on k m t P) (rule b) (outcome (found (report-on k m t P)) (ended b)) (just (support P))
    where
    rule : Bool → Verdict
    rule true  = it-is exhausted
    rule false = unknown too-little-fuel
    ended : Bool → Status
    ended true  = exhausted
    ended false = cut

  asked : Char → Char → Tree (Nat × Nat) → String
  asked 'n' d T = shown d (by-evidence none)
  asked 'a' d T = shown d (by-evidence all-draws)
  asked 's' d T = shown d (by-evidence the-sum's)
  asked 'f' d T = shown d (as-landed T)
  asked 'z' d T = shown d (free (at-most (size (support P)) m))
  asked 'x' d T = shown d (with-list (but-first (support P)))
  asked _   d T = bad

on-route : Char → Char → (k m : Nat) → Route → Tree (Nat × Nat) → String
on-route e d k m (hints-for t P) T = asked k m t P e d T
on-route e d k m plain           T = bad

-- The numbers arrive with the last one first.
respond : Char → Char → Char → Maybe (List Nat) → String
respond q e d (just (m ∷ k ∷ c ∷ b ∷ u ∷ t ∷ [])) = by q
  where
  γ = (((tt , numᴸ t) , numᴸ u) , numᴸ b) , numᴸ c
  δ = (tt , numᴸ b) , numᴸ t
  by : Char → String
  by 'w' = on-route e d k m (route wider-offer [] γ) (tree wider-offer [] γ)
  by 'c' = on-route e d k m (route carried-offer [] γ) (tree carried-offer [] γ)
  by 'd' = on-route e d k m (route weighed-offer [] δ) (tree weighed-offer [] δ)
  by _   = bad
respond _ _ _ _ = bad

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []                      = ""
  each ([] ∷ ls)               = each ls
  each ((q ∷ e ∷ d ∷ cs) ∷ ls) = respond q e d (numbers 6 cs []) & each ls
  each (_ ∷ ls)                = bad & each ls
