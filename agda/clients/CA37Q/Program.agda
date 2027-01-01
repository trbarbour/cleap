{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37Q, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The
-- verified core doesn't import it. A line is a way and 17 numbers, as in CA36Q.Program.
--   r  CA37B's route, with its names      w  this step's
--   b  CA37B's caller, exclusion when decided
--   a  this step's caller, which picks the search
--   o, t, d, s  this step's route, whatever the rule says: the ordinary search, the solver for the target, with the exclusion when decided, when known
module CA37Q.Program where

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
open import CA36A.Wider using (Single; u; v; others)
open import CA36B.Guard using (target-only; when-decided; when-known)
open import CA36Q.Program using (statement)
open import CA37A.Select using (names; no-route) renaming (Route to Found; guard to guard-at)
open import CA37B.Choose
import CA37B.Caller as Landed
open import CA37Q.Caller
open import CA37Q.Wide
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

guard-text : String → Nat → Nat → Answers → String
guard-text w u v l = w & (" " & (primShowNat u & (" " & (primShowNat v & answers-text l))))

plan-text : {r : Request} {b : Nat} → Plan r b → String
plan-text (by-names n)           = "names" & answers-text (list n)
plan-text (by-guard u v _ n _ _) = guard-text "guard" u v (list n)
plan-text (no-way _)             = "none\n"

route-text : {r : Request} {b : Nat} → Route r b → String
route-text (selected (q , _)) = plan-text q
route-text (beside g)         = guard-text "guard" (u g) (v g) (list (others g))
route-text (beyond _)         = "none\n"

found-text : Found → String
found-text (names l)        = "names" & answers-text l
found-text (guard-at u v l) = guard-text "guard" u v l
found-text no-route         = "none\n"

respond : Char → (b t c k m : Nat) → Request → String
respond 'r' b t c k m r = route-text (choose r b)
respond 'w' b t c k m r = found-text (wide r b)
respond 'b' b t c k m r = shown (Landed.ask when-decided k all-on [] r b t c m)
respond 'o' b t c k m r = shown (carry k all-on [] ordinary (wide r b) b t c m)
respond 't' b t c k m r = shown (carry k all-on [] (solving target-only) (wide r b) b t c m)
respond 'd' b t c k m r = shown (carry k all-on [] (solving when-decided) (wide r b) b t c m)
respond 's' b t c k m r = shown (carry k all-on [] (solving when-known) (wide r b) b t c m)
respond 'a' b t c k m r = shown (ask k all-on [] r b t c m)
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
