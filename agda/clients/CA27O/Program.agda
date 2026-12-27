{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27O, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a query, a client, what is
-- asked, and the numbers t, u, b, c, the solver's budget and the fuel, such as
-- `wsbxq 4 3 4 2 99 6`.
--
--   w  CA19F's `wider`    c  CA20F's `carried`    d  CA19F's `weighed-in` (without u and c)
--   b  CA19F's `bundle` (without u)               a  `around` (without u)
--   z  `nothing-due` (without b and c)            f  `forked` (without u)
--   l t e u h  CA25A's queries; u and b are its n and a, without c
--
-- A client is three letters. `i--` is the installed one, `CA19F.Client`. The others have the
-- mode, e for exact and s for improved; the indexes, n for neither, g for gathering, v for
-- the solver, b for both; and the way to the first key, l from CA19F's list, w by a walk,
-- x by an index.
--
--   q  the answers and what is told     o  the settled outcome
--   g  the answers and what is told, and then the settled status by a second question, if nothing is told
--   r  the search without a package, for `i--` only
module CA27O.Program where

open import Kics.Base
open import Kics.Runtime using (Supply; Outcome; outcome; status; Status; Tree; exhausted; cut; search)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA15E.Prune using (Told; not-known) renaming (it-is to told-is)
open import CA19F.Package using (Offer; Route; route; tree)
import CA19F.Client as Client
open import CA19F.Queries using (wider-offer; weighed-offer; bundle-offer)
open import CA20F.Judge using (Verdict; it-is; unknown; no-evidence; too-little-fuel)
open import CA20F.Use using (Evidence; all-draws; the-sum's)
open import CA20F.Queries using (carried-offer)
open import CA22O.Use using (Indexes; indexes)
open import CA25A.Queries using (late-offer; late-twice-offer; early-offer; spare-offer; shown-offer)
open import CA27O.Queries using (around-offer; nothing-due-offer; forked-offer)
open import CA27O.Use
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

bad : String
bad = "not a request\n"

Pairs : Set
Pairs = List (Nat × Nat)

listed : Pairs → String
listed []             = ""
listed ((x , y) ∷ xs) = " (" & primShowNat x & "," & primShowNat y & ")" & listed xs

showStatus : Status → String
showStatus exhausted = "exhausted"
showStatus cut       = "cut"

showTold : Told → String
showTold (told-is s) = showStatus s
showTold not-known   = "unknown"

showVerdict : Verdict → String
showVerdict (it-is s)                 = showStatus s
showVerdict (unknown no-evidence)     = "unknown: no evidence"
showVerdict (unknown too-little-fuel) = "unknown: too little fuel"

outcome-shown : Outcome (Nat × Nat) → String
outcome-shown (outcome xs s) = showStatus s & listed xs & "\n"

-- The settled status is asked for only if nothing is told.
told-then : Outcome (Nat × Nat) → Told → String
told-then o (told-is s) = showStatus s
told-then o not-known   = "unknown, settled as " & showStatus (status o)

verdict-then : Outcome (Nat × Nat) → Verdict → String
verdict-then o (it-is s) = showStatus s
verdict-then o w         = showVerdict w & ", settled as " & showStatus (status o)

-- A reply is one argument, and so it is computed once.
module _ {A : Set} (show : A → String) (show-then : Outcome (Nat × Nat) → A → String) where

  shown : Pairs × A → String
  shown (xs , a) = listed xs & " " & show a & "\n"

  shown-then : Outcome (Nat × Nat) → Pairs × A → String
  shown-then o (xs , a) = listed xs & " " & show-then o a & "\n"

data Who : Set where
  installed : Who
  repaired  : Evidence → Indexes → Recovery → Who
  nobody    : Who

who : (mode index recovery : Char) → Who
who 'i' '-' '-' = installed
who m   i   r   = by-mode m
  where
  with-all : Evidence → Indexes → Char → Who
  with-all v x 'l' = repaired v x from-list
  with-all v x 'w' = repaired v x by-walk
  with-all v x 'x' = repaired v x by-index
  with-all v x _   = nobody
  by-index-of : Evidence → Char → Who
  by-index-of v 'n' = with-all v (indexes false false) r
  by-index-of v 'g' = with-all v (indexes true false) r
  by-index-of v 'v' = with-all v (indexes false true) r
  by-index-of v 'b' = with-all v (indexes true true) r
  by-index-of v _   = nobody
  by-mode : Char → Who
  by-mode 'e' = by-index-of all-draws i
  by-mode 's' = by-index-of the-sum's i
  by-mode _   = nobody

module _ (k m : Nat) (p : Route) (T : Tree (Nat × Nat)) where

  asked : Who → Char → String
  asked installed        'q' = shown showTold told-then (Client.quick k m p T)
  asked installed        'o' = outcome-shown (Client.whole k m p T)
  asked installed        'g' = shown-then showTold told-then (Client.whole k m p T) (Client.quick k m p T)
  asked installed        'r' = outcome-shown (search m [] T)
  asked (repaired v x r) 'q' = shown showVerdict verdict-then (quick-from k m r x v p T)
  asked (repaired v x r) 'o' = outcome-shown (whole-from k m r x v p T)
  asked (repaired v x r) 'g' = shown-then showVerdict verdict-then (whole-from k m r x v p T) (quick-from k m r x v p T)
  asked _                _   = bad

-- The numbers arrive with the last one first.
respond : Char → Who → Char → Maybe (List Nat) → String
respond q w d (just (m ∷ k ∷ c ∷ b ∷ u ∷ t ∷ [])) = by q
  where
  ask : {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} → Offer e f → Envᴸ Δ → String
  ask o γ = asked k m (route o [] γ) (tree o [] γ) w d
  two : Nat → Nat → Envᴸ (∅ ▸ nat ▸ nat)
  two x y = (tt , numᴸ x) , numᴸ y
  three : Nat → Nat → Nat → Envᴸ (∅ ▸ nat ▸ nat ▸ nat)
  three x y z = two x y , numᴸ z
  four : Envᴸ (∅ ▸ nat ▸ nat ▸ nat ▸ nat)
  four = three t u b , numᴸ c
  by : Char → String
  by 'w' = ask wider-offer four
  by 'c' = ask carried-offer four
  by 'd' = ask weighed-offer (two b t)
  by 'b' = ask bundle-offer (three b t c)
  by 'a' = ask around-offer (three t b c)
  by 'z' = ask nothing-due-offer (two t u)
  by 'f' = ask forked-offer (three t b c)
  by 'l' = ask late-offer (three t u b)
  by 't' = ask late-twice-offer (three t u b)
  by 'e' = ask early-offer (three t u b)
  by 'u' = ask spare-offer (three t u b)
  by 'h' = ask shown-offer (three t u b)
  by _   = bad
respond _ _ _ _ = bad

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []                                  = ""
  each ([] ∷ ls)                           = each ls
  each ((q ∷ m ∷ i ∷ r ∷ d ∷ cs) ∷ ls)     = respond q (who m i r) d (numbers 6 cs []) & each ls
  each (_ ∷ ls)                            = bad & each ls
