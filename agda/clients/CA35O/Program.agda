{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35O, EXECUTABLE SUPPORT: what is printed for one line of the input. A line is one of CA34O.Program
-- with one more number at its end, the limit on the work. What is new:
--
--   task     r  the transcript that CA34O's reader makes from there on. It is printed as CA34O.Program does
--   page     y  the right page with k more rows behind it, which are made only when they are looked at
--   policy   w  all rows that are left, but no more than can be checked with the work that is left
--
-- Behind the reason of a refusal its looks are printed. An end is printed as the reason, the length that was
-- wanted, the looks at an unfinished page, and what is left of commands, rows, refusals and work. The task n
-- also gives the sum of all looks at refused pages. A line without the last number is one of CA34O.Program.
module CA35O.Program where

open import Kics.Base
open import Asking using (_&_)
open import CA13D.General using (size)
open import CA22M.Program using (words)
open import CA29O.Page
open import CA31O.Sequence using (Row ; So-far)
open import CA31O.Program using (end-shown ; all-numbers)
open import CA33O.Adaptive using (Answerer)
open import CA33O.Program using (named ; stands ; rows-shown ; answering)
open import CA34O.Budgeted as Budgeted using (Budget ; budget)
import CA34O.Program as Earlier
open import CA35O.Metered
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_<_ ; _==_)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

ending : Why → So-far → Budget → (work : Nat) → String
ending y s (budget k R F) w = by y
  where
  told : String → Nat → Nat → String
  told why n v = why & " " & primShowNat n & " " & primShowNat v & " " & primShowNat k & " " & primShowNat R & " " & primShowNat F & " " & primShowNat w & " " & stands s & end-shown s
  by : Why → String
  by no-more-rows     = told "all" 0 0
  by no-grant         = told "zero" 0 0
  by (no-command n)   = told "commands" n 0
  by (no-refusal n)   = told "refusals" n 0
  by (no-row n)       = told "rows" n 0
  by (no-work n)      = told "work" n 0
  by (unfinished n v) = told "unfinished" n v

shown : Taken → String
shown (vs for n then x)         = primShowNat n & ":" & rows-shown vs & shown x
shown (r to n looks v again x)  = primShowNat n & " " & named r & " " & primShowNat v & "; " & shown x
shown (stops y s b w _)         = ending y s b w

-- Each sum is made at once, so nothing waits.
after : Nat → String → String
after zero    s = s
after (suc _) s = s

count : (pages rows refusals grants in-vain looks : Nat) → Taken → String
count p r f g v u (vs for n then x) = go (suc p) (size vs + r) (n + g)
  where
  go : Nat → Nat → Nat → String
  go p r g = after p (after r (after g (count p r f g v u x)))
count p r f g v u (_ to n looks c again x) = go (suc f) (n + v) (c + u)
  where
  go : Nat → Nat → Nat → String
  go f v u = after f (after v (after u (count p r f g v u x)))
count p r f g v u (stops y s b w _) = primShowNat p & " " & primShowNat r & " " & primShowNat f & " " & primShowNat g & " " & primShowNat v & " " & primShowNat u & " " & ending y s b w

-- k rows more. GHC counts how many are made.
further-rows : Nat → List Row
further-rows zero    = []
further-rows (suc k) = (0 , 0) ∷ further-rows k

responding : Char → (t b c fuel start at k until : Nat) → Answerer
responding 'y' t b c fuel start at k until left q@(asks _ _ _ _ _ s n) = by ((s == at) && not′ (left < until)) n (answering 'g' t b c fuel start at k until left q)
  where
  not′ : Bool → Bool
  not′ true  = false
  not′ false = true
  by : Bool → Nat → Page → Page
  by true (suc _) (page a vs next more end) = page a (vs ++ further-rows k) next more end
  by _    _       g                         = g
responding kind = answering kind

respond : Char → (Taken → Maybe Budgeted.Taken) → Maybe Begun → String
respond _   _ nothing              = "not a request\n"
respond _   _ (just (not-begun r)) = "at the start " & named r & "\n"
respond _   _ (just not-checked)   = "not checked\n"
respond 'a' _ (just (begun x))     = shown x
respond 'n' _ (just (begun x))     = count 0 0 0 0 0 0 x
respond 'r' f (just (begun x))     = by (f x)
  where
  by : Maybe Budgeted.Taken → String
  by (just y) = Earlier.shown y
  by nothing  = "not a request\n"
respond _   _ _                    = "not a request\n"

program : String → String
program line = by-words (words (primStringToList line))
  where
  by-words : List (List Char) → String
  by-words ((task ∷ kind ∷ policy ∷ []) ∷ ws) with all-numbers ws
  ... | just (t ∷ b ∷ c ∷ fuel ∷ start ∷ at ∷ k ∷ until ∷ commands ∷ n ∷ R ∷ F ∷ W ∷ []) = by policy
    where
    answer : Answerer
    answer = responding kind t b c fuel start at k until
    read : Policy → Begun
    read f = from-zero f answer 0 t b c fuel start (budget commands R F) W
    known : Maybe Budgeted.Policy → String
    known (just f) = respond task (λ x → just (resumed f answer x)) (just (read (blind (Earlier.noted f))))
    known nothing  = "not a request\n"
    by : Char → String
    by 'w' = respond task (λ _ → nothing) (just (read (affordable (blind Budgeted.all-at-once))))
    by c   = known (Earlier.policy-of c n)
  ... | _ = Earlier.program line
  by-words _ = Earlier.program line
