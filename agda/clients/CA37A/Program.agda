{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37A, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The
-- verified core doesn't import it. A line is a way and 17 numbers, as in CA36Q.Program: x's bound, the
-- target, z's bound, the solver's budget and the fuel, then four statements of three numbers each.
--   l  CA36A's selection, with its names      m  this step's
--   t, d, s  CA36Q's caller: the solver for the target, with the exclusion when decided, when known
--   T, D, S  this step's caller, in the same three ways
--   n  one selection for all targets from 0 to t: how many rows there are, with CA36A's selection      p  with this step's
--   c  candidates that are tried after CA35B's plan, and those that need their table read
module CA37A.Program where

open import Kics.Base
open import Kics.Runtime using (Outcome; outcome; exhausted; cut)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA28O.Program using (whole-text; bad)
open import CA28O.Way using (all-on)
open import CA31A.Stock using (Answer; yes; no)
open import CA34A.Asked using (Question; x-is; y-below-x; z-is) renaming (Said to Answers)
open import CA35B.Language
open import CA35Q.Caller using (Reply; complete; incomplete; unsupported)
open import CA36A.Select using (select; without)
open import CA36B.Guard using (Help; target-only; when-decided; when-known)
open import CA36Q.Program using (statement)
import CA36Q.Caller as Landed
open import CA37A.Caller
open import CA37A.Select
open import CA37A.Table using (table)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

shown : Reply → String
shown (complete rows)   = whole-text (outcome rows exhausted)
shown (incomplete rows) = whole-text (outcome rows cut)
shown unsupported       = "unsupported\n"

answers-text : Answers → String
answers-text []            = "\n"
answers-text ((q , a) ∷ l) = " " & (question q & (letter a & answers-text l))
  where
  question : Question → String
  question (x-is v)      = "x" & primShowNat v
  question (y-below-x k) = "d" & primShowNat k
  question (z-is v)      = "z" & primShowNat v
  letter : Answer → String
  letter yes = "y"
  letter no  = "n"

route-text : Route → String
route-text (names l)     = "names" & answers-text l
route-text (guard u v l) = "guard " & (primShowNat u & (" " & (primShowNat v & answers-text l)))
route-text no-route      = "none\n"

-- How many rows all targets up to t have
rows-in : Reply → Maybe Nat → Maybe Nat
rows-in (complete rows) (just n) = just (count rows)
  where
  count : List (Nat × Nat) → Nat
  count []       = n
  count (_ ∷ rs) = suc (count rs)
rows-in _               _        = nothing

targets : (Nat → Reply) → Nat → Maybe Nat
targets reply zero    = rows-in (reply 0) (just 0)
targets reply (suc t) = rows-in (reply (suc t)) (targets reply t)

total : Maybe Nat → String
total nothing  = "not all\n"
total (just n) = primShowNat n & "\n"

-- The route is an argument, so it's made once.
for-all : {A : Set} → (A → Nat → Reply) → A → Nat → String
for-all f q t = total (targets (f q) t)

tables : Request → Nat → String
tables r b = go r 0 0
  where
  go : Request → Nat → Nat → String
  go []                 m n = primShowNat m & (" " & (primShowNat n & "\n"))
  go (not-both u v ∷ l) m n = by (candidate r b (table (meant r) b) u v w) w
    where
    w = meant (without u v r) u v
    count : Bool → Nat
    count true  = suc n
    count false = n
    by : Maybe Answers → Bool → String
    by (just _) w = primShowNat (suc m) & (" " & (primShowNat (count w) & "\n"))
    by nothing  w = go l (suc m) (count w)
  go (_ ∷ l)            m n = go l m n

respond : Char → (b t c k m : Nat) → Request → String
respond 'l' b t c k m r = route-text (route-of (select r b))
respond 'm' b t c k m r = route-text (quick r b)
respond 't' b t c k m r = shown (Landed.ask target-only k all-on [] r b t c m)
respond 'd' b t c k m r = shown (Landed.ask when-decided k all-on [] r b t c m)
respond 's' b t c k m r = shown (Landed.ask when-known k all-on [] r b t c m)
respond 'T' b t c k m r = shown (ask target-only k all-on [] r b t c m)
respond 'D' b t c k m r = shown (ask when-decided k all-on [] r b t c m)
respond 'S' b t c k m r = shown (ask when-known k all-on [] r b t c m)
respond 'n' b t c k m r = for-all (λ q t → Landed.carry when-decided k all-on [] q t c m) (select r b) t
respond 'p' b t c k m r = for-all (λ q t → carry when-decided k all-on [] q b t c m) (quick r b) t
respond 'c' b t c k m r = tables r b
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
