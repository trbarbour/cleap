{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26O, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a query, a way, the evidence,
-- what is asked, and the numbers t, u, b, c, the solver's budget and the fuel, such as
-- `wxsq 4 3 4 2 99 6`.
--
--   w  CA19F's `wider`   c  CA20F's `carried`   d  CA19F's `weighed-in` (without u and c)
--   l t e u h  CA25A's queries; u and b are its n and a, without c
--
--   f  CA19F, with the evidence of all draws
--   m  CA25A's client     o  CA23Q     b  CA23Q with both indexes
--   r  one key more, without an index     g  with the index for gathering     i  with the solver's     x  with both
--   y  `x`, with the first key from CA19F's list of all draws     z  the same from `leader-of`
--
--   n  no evidence     a  all draws     s  the sum's keys
--
--   q  the answers and the verdict     o  the settled outcome     k  the number of the solver's keys
module CA26O.Program where

open import Kics.Base
open import Kics.Runtime using (ID; Supply; Outcome; outcome; Status; Tree; exhausted; cut)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA15E.Prune using (Told; not-known) renaming (it-is to told-is)
open import CA18B.Hints using (size)
open import CA19F.Program using (Point; keys-of)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree) renaming (quick to quick-landed)
open import CA19F.Queries using (wider-offer; weighed-offer)
open import CA20F.Judge using (Verdict; it-is; unknown; no-evidence; too-little-fuel)
open import CA20F.Use using (Evidence; none; all-draws; the-sum's)
open import CA20F.Queries using (carried-offer)
open import CA22O.Use using (Indexes; indexes; gathering; sum-keys; counted; made-on; from-outcome)
open import CA23Q.Use using (quick-one; whole-one; told-late)
open import CA25A.Queries using (late-offer; late-twice-offer; early-offer; spare-offer; shown-offer)
open import CA25A.Use using (led-by; safe)
open import CA26O.Use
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

showTold : Told → String
showTold (told-is s) = showStatus s
showTold not-known   = "unknown"

shown : List (Nat × Nat) × Verdict → String
shown q = listed (fst q) & " " & showVerdict (snd q) & "\n"

shown-landed : List (Nat × Nat) × Told → String
shown-landed q = listed (fst q) & " " & showTold (snd q) & "\n"

outcome-shown : Outcome (Nat × Nat) → String
outcome-shown (outcome xs s) = showStatus s & listed xs & "\n"

neither gathers solves both : Indexes
neither = indexes false false
gathers = indexes true false
solves  = indexes false true
both    = indexes true true

-- The controls: only the way to the first key is another one.
module _ (k m : Nat) (first-of : Point → List ID) where

  control-with : Evidence → Nat → Point → List ID → List (Nat × Nat) × Verdict
  control-with v t P ks = once (told-late m (counted true v P ks)) (made-on k m true (led-by (first-of P) ks) t P)

  control : Evidence → Route → Tree (Nat × Nat) → List (Nat × Nat) × Verdict
  control v (hints-for t P) T = once (control-with v t P) (sum-keys true P)
  control v plain           T = quick-led k m both v plain T

many : List ID → String
many ks = primShowNat (size ks) & "\n"

led-keys : Indexes → (Point → List ID) → Point → List ID
led-keys x first-of P = led-by (first-of P) (sum-keys (gathering x) P)

keys-for : Char → Point → String
keys-for 'f' P = many (keys-of P)
keys-for 'o' P = many (sum-keys false P)
keys-for 'b' P = many (sum-keys true P)
keys-for 'r' P = many (led-keys neither (leader (gathering neither)) P)
keys-for 'g' P = many (led-keys gathers (leader (gathering gathers)) P)
keys-for 'i' P = many (led-keys solves (leader (gathering solves)) P)
keys-for 'x' P = many (led-keys both (leader (gathering both)) P)
keys-for 'y' P = many (led-keys both keys-of P)
keys-for 'z' P = many (led-keys both (leader false) P)
keys-for _   P = bad

keys-on : Char → Route → String
keys-on w (hints-for t P) = keys-for w P
keys-on w plain           = bad

all-draws? : Evidence → Bool
all-draws? all-draws = true
all-draws? none      = false
all-draws? the-sum's = false

module _ (k m : Nat) where

  whole-of quick-of : Char → Evidence → Route → Tree (Nat × Nat) → String
  whole-of 'o' v r T = outcome-shown (whole-one k m neither v r T)
  whole-of 'b' v r T = outcome-shown (whole-one k m both v r T)
  whole-of 'r' v r T = outcome-shown (whole-led k m neither v r T)
  whole-of 'g' v r T = outcome-shown (whole-led k m gathers v r T)
  whole-of 'i' v r T = outcome-shown (whole-led k m solves v r T)
  whole-of 'x' v r T = outcome-shown (whole-led k m both v r T)
  whole-of _   v r T = bad
  quick-of 'f' v r T = if-all (all-draws? v)
    where
    if-all : Bool → String
    if-all true  = shown-landed (quick-landed k m r T)
    if-all false = bad
  quick-of 'm' v r T = shown (safe k m v r T)
  quick-of 'o' v r T = shown (quick-one k m neither v r T)
  quick-of 'b' v r T = shown (quick-one k m both v r T)
  quick-of 'r' v r T = shown (quick-led k m neither v r T)
  quick-of 'g' v r T = shown (quick-led k m gathers v r T)
  quick-of 'i' v r T = shown (quick-led k m solves v r T)
  quick-of 'x' v r T = shown (quick-led k m both v r T)
  quick-of 'y' v r T = shown (control k m keys-of v r T)
  quick-of 'z' v r T = shown (control k m (leader false) v r T)
  quick-of _   v r T = bad

  asked : Char → Evidence → Char → Route → Tree (Nat × Nat) → String
  asked w v 'q' r T = quick-of w v r T
  asked w v 'o' r T = whole-of w v r T
  asked w v 'k' r T = keys-on w r
  asked w v _   r T = bad

-- The numbers arrive with the last one first.
respond : (query way evidence demand : Char) → Maybe (List Nat) → String
respond q w v d (just (m ∷ k ∷ c ∷ b ∷ u ∷ t ∷ [])) = by-evidence v
  where
  ask : {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} → Evidence → Offer e f → Envᴸ Δ → String
  ask v o γ = asked k m w v d (route o [] γ) (tree o [] γ)
  three : Envᴸ (∅ ▸ nat ▸ nat ▸ nat)
  three = ((tt , numᴸ t) , numᴸ u) , numᴸ b
  four : Envᴸ (∅ ▸ nat ▸ nat ▸ nat ▸ nat)
  four = three , numᴸ c
  by : Char → Evidence → String
  by 'w' v = ask v wider-offer four
  by 'c' v = ask v carried-offer four
  by 'd' v = ask v weighed-offer ((tt , numᴸ b) , numᴸ t)
  by 'l' v = ask v late-offer three
  by 't' v = ask v late-twice-offer three
  by 'e' v = ask v early-offer three
  by 'u' v = ask v spare-offer three
  by 'h' v = ask v shown-offer three
  by _   v = bad
  by-evidence : Char → String
  by-evidence 'n' = by q none
  by-evidence 'a' = by q all-draws
  by-evidence 's' = by q the-sum's
  by-evidence _   = bad
respond _ _ _ _ _ = bad

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []                          = ""
  each ([] ∷ ls)                   = each ls
  each ((q ∷ w ∷ v ∷ d ∷ cs) ∷ ls) = respond q w v d (numbers 6 cs []) & each ls
  each (_ ∷ ls)                    = bad & each ls
