{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34O, EXECUTABLE SUPPORT: what is printed for one line of the input. A line is
-- `<task><page><policy> <t> <b> <c> <fuel> <start> <at> <k> <until> <commands> <n> <rows> <refusals>`.
-- All but the last two, the budgets of rows and refusals, are as in CA33O.Program, with three more policies:
--
--   a  all rows that are left, and one after a refusal
--   c  one row, and after a refusal only if one more refusal is left behind it
--   s  one row, after counting down from n
--
-- An end is printed as the reason, the length that was wanted (0 if none was), and the commands, rows and
-- refusals that are left. The task n also gives the sum of the lengths of the refused pages. A line without
-- the last two numbers is one of CA33O.Program.
module CA34O.Program where

open import Kics.Base
open import Asking using (_&_)
open import CA13D.General using (size)
open import CA22M.Program using (words)
open import CA31O.Sequence using (So-far)
open import CA31O.Program using (end-shown ; all-numbers)
import CA33O.Program as Earlier
open Earlier using (named ; stands ; rows-shown ; answering)
open import CA34O.Budgeted
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_-_)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

ending : Taken → String
ending = by
  where
  told : String → Nat → Budget → So-far → String
  told why n (budget k R F) s = why & " " & primShowNat n & " " & primShowNat k & " " & primShowNat R & " " & primShowNat F & " " & stands s & end-shown s
  by : Taken → String
  by (_ for _ then x)     = "not an end\n"
  by (_ to _ again x)     = "not an end\n"
  by (no-more-rows s b)   = told "all" 0 b s
  by (no-grant s b _)     = told "zero" 0 b s
  by (no-command s b n _) = told "commands" n b s
  by (no-refusal s b n _) = told "refusals" n b s
  by (no-row s b n _)     = told "rows" n b s

shown : Taken → String
shown (vs for n then x) = primShowNat n & ":" & rows-shown vs & shown x
shown (r to n again x)  = primShowNat n & " " & named r & "; " & shown x
shown x                 = ending x

-- Each sum is made at once, so nothing waits.
count : (pages rows refusals grants in-vain : Nat) → Taken → String
count p r f g v (vs for n then x) = go (suc p) (size vs + r) (n + g)
  where
  go : Nat → Nat → Nat → String
  go zero    r       g       = ""
  go (suc p) zero    zero    = count (suc p) zero f zero v x
  go (suc p) zero    (suc g) = count (suc p) zero f (suc g) v x
  go (suc p) (suc r) zero    = count (suc p) (suc r) f zero v x
  go (suc p) (suc r) (suc g) = count (suc p) (suc r) f (suc g) v x
count p r f g v (_ to n again x)  = go (suc f) (n + v)
  where
  go : Nat → Nat → String
  go zero    v       = ""
  go (suc f) zero    = count p r (suc f) g zero x
  go (suc f) (suc v) = count p r (suc f) g (suc v) x
count p r f g v x                 = primShowNat p & " " & primShowNat r & " " & primShowNat f & " " & primShowNat g & " " & primShowNat v & " " & ending x

-- Always 1, but only after n steps. The commands that are left are an argument, so that no compiler can
-- share the count between two questions.
burn : (n k : Nat) → Nat
burn zero    k = suc (k - k)
burn (suc n) k = burn n k

slow : Nat → Policy
slow n (budget k _ _) _ = burn n k

policy-of : Char → Nat → Maybe Policy
policy-of 'a' n = just all-at-once
policy-of 'c' n = just careful
policy-of 's' n = just (slow n)
policy-of kind n = by (Earlier.policy-of kind n)
  where
  by : Maybe _ → Maybe Policy
  by (just f) = just (blind f)
  by nothing  = nothing

-- The same policy. GHC counts how often it is asked.
noted : Policy → Policy
noted f b l = f b l

respond : Char → Maybe Begun → String
respond _   nothing              = "not a request\n"
respond _   (just (not-begun r)) = "at the start " & named r & "\n"
respond 'a' (just (begun x))     = shown x
respond 'n' (just (begun x))     = count 0 0 0 0 0 x
respond _   _                    = "not a request\n"

program : String → String
program line = by-words (words (primStringToList line))
  where
  by-words : List (List Char) → String
  by-words ((task ∷ kind ∷ policy ∷ []) ∷ ws) with all-numbers ws
  ... | just (t ∷ b ∷ c ∷ fuel ∷ start ∷ at ∷ k ∷ until ∷ commands ∷ n ∷ R ∷ F ∷ []) = respond task (by (policy-of policy n))
    where
    by : Maybe Policy → Maybe Begun
    by (just f) = just (from-zero (noted f) (answering kind t b c fuel start at k until) 0 t b c fuel start (budget commands R F))
    by nothing  = nothing
  ... | _ = Earlier.program line
  by-words _ = Earlier.program line
