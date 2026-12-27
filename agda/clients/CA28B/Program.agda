{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28B, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a query, the solver's keys, the
-- evidence, what is asked, and the numbers t, u, b, c and the fuel, such as `lssh 1 2 2 0 1`.
-- The queries are those of CA27O.Program, with the same letters and numbers.
--
--   keys      a  of all draws    s  of the sum    f  of the sum, behind the first of all draws
--   evidence  n  none            a  all draws     s  the sum's keys
--
--   o  the first loss, one by one    h  by halving    x  by halving, from the longest announcement
--   l  the longest announcement      q  the limit that is read from the heights
--   k  a digit for each budget from 0 to that limit and two more: 1 if the status is known
module CA28B.Program where

open import Kics.Base
open import Kics.Runtime using (Supply)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA19F.Package using (Offer; Route; hints-for; plain; route)
open import CA19F.Queries using (wider-offer; weighed-offer; bundle-offer)
open import CA20F.Use using (Evidence; none; all-draws; the-sum's; priced)
open import CA20F.Queries using (carried-offer)
open import CA25A.Queries using (late-offer; late-twice-offer; early-offer; spare-offer; shown-offer)
open import CA27O.Queries using (around-offer; nothing-due-offer; forked-offer)
open import CA28B.Limit using (longest-announced; quick-limit)
open import CA28B.Use
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

bad : String
bad = "not a request\n"

showLoss : Loss → String
showLoss never    = "never\n"
showLoss (from j) = "from " & primShowNat j & "\n"

digit : Bool → String
digit true  = "1"
digit false = "0"

digits : (Nat → Bool) → (count j : Nat) → String
digits f zero    j = "\n"
digits f (suc n) j = digit (f j) & digits f n (suc j)

which-keys : Char → Maybe Keys
which-keys 'a' = just draws
which-keys 's' = just the-sum
which-keys 'f' = just with-first
which-keys _   = nothing

which-evidence : Char → Maybe Evidence
which-evidence 'n' = just none
which-evidence 'a' = just all-draws
which-evidence 's' = just the-sum's
which-evidence _   = nothing

module _ (c : Keys) (v : Evidence) (m : Nat) (r : Route) where

  limits : (exact : Bool) → Route → String
  limits true  (hints-for t P) = primShowNat (longest-announced (keys c P) m t P) & "\n"
  limits false (hints-for t P) = primShowNat (quick-limit P) & "\n"
  limits _     plain           = "0\n"

  each-budget : Route → String
  each-budget (hints-for t P) = digits (knows-with m t P (priced v P) (keys c P)) (3 + quick-limit P) 0
  each-budget plain           = "111\n"

  asked : Char → String
  asked 'o' = showLoss (first-loss one-by-one c v m r)
  asked 'h' = showLoss (first-loss halving c v m r)
  asked 'x' = showLoss (first-loss halving-exactly c v m r)
  asked 'l' = limits true r
  asked 'q' = limits false r
  asked 'k' = each-budget r
  asked _   = bad

-- The numbers arrive with the last one first.
respond : Char → Maybe Keys → Maybe Evidence → Char → Maybe (List Nat) → String
respond q (just ks) (just v) d (just (m ∷ c ∷ b ∷ u ∷ t ∷ [])) = by q
  where
  ask : {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} → Offer e f → Envᴸ Δ → String
  ask o γ = asked ks v m (route o [] γ) d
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
respond _ _ _ _ _ = bad

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []                              = ""
  each ([] ∷ ls)                       = each ls
  each ((q ∷ k ∷ v ∷ d ∷ cs) ∷ ls)     = respond q (which-keys k) (which-evidence v) d (numbers 5 cs []) & each ls
  each (_ ∷ ls)                        = bad & each ls
