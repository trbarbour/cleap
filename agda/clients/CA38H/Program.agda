{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38H, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core doesn't import it. A line is a letter,
-- and then CA36R.Program's numbers. The two budgets of a turn are its credits for solves and for known answers.
--   V    after the letter come how many answers there are, and each one: 0 and two places, or 1 and three places, and then the number. The view is made from
--        them (`from-answers`), and no limits are known before. It prints both limits, 1 if the work is done and else 0, the solves of two members, how many
--        of them found nothing, how many known answers were used, and how many blocks show something
--   D    the same without a view, by CA37G's own program
--   Z    CA35S's client first, with the budget for probes and the credit that are given, and then the count from its limits with the view of its ledger. It
--        prints the client's limits, how many questions it paid, and then as V. Behind them comes what the view says: 0 and two places, or 1 and three
--   Y    the same, but not what the view says
--   o    the client alone, as CA36R.Program prints it
--   G    the same client, and then CA37G's own program from the same limits. It prints the same as Y
-- All places count from the oldest block, 0.
module CA38H.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13D.Arithmetic using (choose ; _≤ᵇ_)
open import CA15C.Finite using (size)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Ledger ; Limits ; lowest ; highest)
open import CA30R.Program using (shown)
open import CA36R.Program using (Request ; request ; read-all ; after-client) renaming (served to served-before)
open import CA37G.Packed using (meet-blocks ; members ; started ; unknown ; turns ; State ; low ; high ; paid ; empty ; work ; Work ; done ; still)
open import CA37G.Program using (firsts)
open import CA38G.OfBlocks using (module T ; named ; tagged-meet)
open import CA38H.OfBlocks using (counting ; known-in ; module Run)
open import CA38H.Skip using (module Skip)
open import CA38H.View
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

private variable
  j n : Nat

------------------------------------------------------------------------
-- What is printed

before : State {j} → Nat → List Nat → List Nat
before S k ns = low S ∷ high S ∷ finished (work S) ∷ paid S ∷ empty S ∷ 0 ∷ k ∷ ns
  where
  finished : Work → Nat
  finished (done _)  = 1
  finished (still _) = 0

module _ {j n : Nat} (V : View n) where
  open Skip (tagged-meet {j}) (known-in V)

  with-known : Skipping → Nat → List Nat → List Nat
  with-known S k ns = T.low (count S) ∷ T.high (count S) ∷ finished (T.work (count S)) ∷ T.paid (count S) ∷ T.empty (count S) ∷ skipped S ∷ k ∷ ns
    where
    finished : T.Work → Nat
    finished (T.done _)  = 1
    finished (T.still _) = 0

-- Each pair and each triple once, from the cells above the diagonal
entries : View n → List Nat
entries {n} V = rows n
  where
  triples : (a b : Nat) → List Nat → List Nat → List Nat
  triples a b []       ns = ns
  triples a b (x ∷ xs) ns = choose (suc b ≤ᵇ x) (1 ∷ a ∷ b ∷ x ∷ triples a b xs ns) (triples a b xs ns)
  cell : (a b : Nat) → Maybe Nothing → List Nat → List Nat
  cell a b nothing  ns = ns
  cell a b (just c) ns = choose (both c) (0 ∷ a ∷ b ∷ triples a b (with-third c) ns) (triples a b (with-third c) ns)
  row : (b a : Nat) → List Nat → List Nat
  row b zero    ns = ns
  row b (suc a) ns = cell a b (cell-at V a b) (row b a ns)
  rows : Nat → List Nat
  rows zero    = []
  rows (suc b) = row b b (rows b)

------------------------------------------------------------------------

told : List Answer → Request → List Nat
told es (request j n as _ _ _ gs) = by (from-answers es)
  where
  by : View n → List Nat
  by V = with-known V (counting V gs 0 (high (unknown as)) as) (size (named as)) []

after : (Family Nat n → Ledger n → Limits → Nat → List Nat) → Family (Block j) n → Maybe Nat → (probes credit : Nat) → List Nat
after f as p b c = after-client as p b c [] (λ ns t k _ qs → f ns t k (size qs)) (each tuples as)

with-ledger : Bool → Request → List Nat
with-ledger all (request j n as p b c gs) = after (λ _ t k paid → by k paid (from-ledger t)) as p b c
  where
  by : Limits → Nat → View n → List Nat
  by k paid V = lowest k ∷ highest k ∷ paid ∷ with-known V (counting V gs (lowest k) (highest k) as) (size (named as)) (choose all (entries V) [])

without : Request → List Nat
without (request j n as p b c gs) = after (λ _ _ k paid → lowest k ∷ highest k ∷ paid ∷ before (turns (firsts gs) (started (lowest k) (highest k) as)) (size (members as)) []) as p b c

from-none : Request → List Nat
from-none (request j n as _ _ _ gs) = before (turns (firsts gs) (unknown as)) (size (members as)) []

------------------------------------------------------------------------
-- What is read

read-answers : Nat → List Nat → Maybe (List Answer × List Nat)
read-answers zero    ns                       = just ([] , ns)
read-answers (suc m) (0 ∷ a ∷ b ∷ k ∷ ns)     = more (read-answers m ns)
  where
  more : Maybe (List Answer × List Nat) → Maybe (List Answer × List Nat)
  more nothing          = nothing
  more (just (es , ns)) = just ((two a b , k) ∷ es , ns)
read-answers (suc m) (1 ∷ a ∷ b ∷ c ∷ k ∷ ns) = more (read-answers m ns)
  where
  more : Maybe (List Answer × List Nat) → Maybe (List Answer × List Nat)
  more nothing          = nothing
  more (just (es , ns)) = just ((three a b c , k) ∷ es , ns)
read-answers (suc m) _                        = nothing

no-request : String
no-request = "not a request\n"

replied : (Request → String) → List Nat → String
replied f ns = by (read-all ns)
  where
  by : Maybe Request → String
  by nothing  = no-request
  by (just q) = f q

served : (Request → List Nat) → List Nat → String
served f = replied λ q → shown (f q)

line : List Char → String
line []       = ""
line (e ∷ cs) = by (numbers (suc (size cs)) cs)
  where
  with-answers : Maybe (List Answer × List Nat) → String
  with-answers nothing          = no-request
  with-answers (just (es , ns)) = served (told es) ns
  way : Char → List Nat → String
  way 'V' []       = no-request
  way 'V' (m ∷ ns) = with-answers (read-answers m ns)
  way 'D' ns       = served from-none ns
  way 'Z' ns       = served (with-ledger true) ns
  way 'Y' ns       = served (with-ledger false) ns
  way 'G' ns       = served without ns
  way 'o' ns       = replied (served-before 'o') ns
  way _   ns       = no-request
  by : Maybe (List Nat) → String
  by nothing   = no-request
  by (just ns) = way e ns

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every []       = ""
  every (l ∷ ls) = line l & every ls
