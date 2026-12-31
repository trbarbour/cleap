{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36Q, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The
-- verified core doesn't import it. A line is a way and 17 numbers: x's bound, the target, z's bound, the
-- solver's budget and the fuel, then four statements of three numbers each: a kind and two values.
--   f  CA35Q's caller      o  CA36A's: the selected guard with the ordinary search
--   t  this step's, the solver for the target      d  with the exclusion when it's decided      s  when it's known
--   l  the selection alone
--   g  no selection: the ordinary search for the guard that is the only statement      h  the same as d, without the selection
--   n  one selection for all targets from 0 to t: how many rows there are, with the ordinary search      p  the same with d
module CA36Q.Program where

open import Kics.Base
open import Kics.Runtime using (Outcome; outcome; exhausted; cut; search)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA28O.Program using (whole-text; bad)
open import CA28O.Way using (all-on)
open import CA35B.Guarded using (except-at)
open import CA35B.Language
open import CA35Q.Caller using (Reply; complete; incomplete; unsupported) renaming (ask to ask-first)
open import CA36A.Caller using () renaming (ask to ask-ordinary; carry to carry-ordinary)
open import CA36A.Select
open import CA36B.Guard using (target-only; when-decided; when-known; ask-guard)
open import CA36Q.Caller using (ask; carry)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

shown : Reply → String
shown (complete rows)   = whole-text (outcome rows exhausted)
shown (incomplete rows) = whole-text (outcome rows cut)
shown unsupported       = "unsupported\n"

route : {r : Request} {b : Nat} → Selected r b → String
route (inl (by-names _ , _))             = "names\n"
route (inl (by-guard u v _ _ _ _ , _)) = "guard " & primShowNat u & " " & primShowNat v & "\n"
route (inl (no-way _ , _))               = "none\n"
route (inr _)                            = "none\n"

-- The selection is an argument, so it's made once.
rows-in : Reply → Nat → Maybe Nat
rows-in (complete rows) n = just (count rows)
  where
  count : List (Nat × Nat) → Nat
  count []       = n
  count (_ ∷ rs) = suc (count rs)
rows-in _               n = nothing

targets : (Nat → Reply) → Nat → Maybe Nat
targets reply zero    = rows-in (reply 0) 0
targets reply (suc t) = by (targets reply t)
  where
  by : Maybe Nat → Maybe Nat
  by nothing  = nothing
  by (just n) = rows-in (reply (suc t)) n

for-all : {r : Request} {b : Nat} → (Selected r b → Nat → Reply) → Selected r b → Nat → String
for-all f q t = by (targets (f q) t)
  where
  by : Maybe Nat → String
  by nothing  = "not all\n"
  by (just n) = primShowNat n & "\n"

-- The numbers arrive with the last one first.
statement : (kind u v : Nat) → Request → Maybe Request
statement 0 0 0 r = just r
statement 1 u 0 r = just (x-equals u ∷ r)
statement 2 u 0 r = just (x-differs u ∷ r)
statement 3 v 0 r = just (y-equals v ∷ r)
statement 4 v 0 r = just (y-differs v ∷ r)
statement 5 k 0 r = just (y-less k ∷ r)
statement 6 k 0 r = just (y-not-less k ∷ r)
statement 7 u v r = just (not-both u v ∷ r)
statement _ _ _ r = nothing

respond : Char → (b t c k m : Nat) → Request → String
respond 'f' b t c k m r = shown (ask-first k all-on [] r b t c m)
respond 'o' b t c k m r = shown (ask-ordinary k all-on [] r b t c m)
respond 't' b t c k m r = shown (ask target-only k all-on [] r b t c m)
respond 'd' b t c k m r = shown (ask when-decided k all-on [] r b t c m)
respond 's' b t c k m r = shown (ask when-known k all-on [] r b t c m)
respond 'l' b t c k m r = route (select r b)
respond 'n' b t c k m r = for-all (λ q t → carry-ordinary k all-on [] q t c m) (select r b) t
respond 'p' b t c k m r = for-all (λ q t → carry when-decided k all-on [] q t c m) (select r b) t
respond 'g' b t c k m (not-both u v ∷ []) = whole-text (search m [] (except-at [] b t c u v))
respond 'h' b t c k m (not-both u v ∷ []) = whole-text (ask-guard when-decided k m [] b t c u v [])
respond _   b t c k m r = bad

private
  and-then : Maybe Request → (Request → Maybe Request) → Maybe Request
  and-then nothing  f = nothing
  and-then (just r) f = f r

read : Char → Maybe (List Nat) → String
read w (just (v₄ ∷ u₄ ∷ s₄ ∷ v₃ ∷ u₃ ∷ s₃ ∷ v₂ ∷ u₂ ∷ s₂ ∷ v₁ ∷ u₁ ∷ s₁ ∷ m ∷ k ∷ c ∷ t ∷ b ∷ [])) =
  by (and-then (and-then (and-then (statement s₄ u₄ v₄ []) (statement s₃ u₃ v₃)) (statement s₂ u₂ v₂)) (statement s₁ u₁ v₁))
  where
  by : Maybe Request → String
  by nothing  = bad
  by (just r) = respond w b t c k m r
read _ _ = bad

line : List Char → String
line []       = ""
line (w ∷ cs) = read w (numbers 17 cs [])

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
