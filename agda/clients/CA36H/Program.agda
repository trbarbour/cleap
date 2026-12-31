{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36H, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   n, f, g, s    CA35S's client. After each part of the credit: its own limits only (n), its limits with a fresh verdict (f), or with what was carried and
--                 brought up to date by a glance (g) or a sweep (s)
--   N, F, G, S    the same for the test alone: the client has no question, and its limits say nothing
--   q             no client. The questions are given in groups, and after each group all three are printed in full
-- For the first eight, the first number says how many solves lie between two looks at the client's own limits (0: only between the rounds), and the second is the
-- budget for probes. Then comes the family as in CA31R.Program, and then how many parts the credit has, and these. The answer: the two limits after each part, and in the end
-- how many probes were paid and how many solves are left.
-- For q the family comes first. Then come how many groups there are, and for each one how many questions, and each question with 2 or 3 and its members, the newest block as 0.
-- The answer after each group: the fresh verdict, a glance and a sweep. A verdict is 0 and the number, 1, or 2 and how many pairs and how many triples are lacking. What is carried is 0
-- and the number, 1, 2 and how many pairs are owing, or 3, how many triples are owing and how many groups of four are unsure.
module CA36H.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA21J.Tuples using (Selection)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Ledger ; Limits ; from-to ; fresh)
open import CA30R.Program using (shown)
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31E.Resume using (meets)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (Step ; upper-first)
open import CA32D.Many using (if-gaining)
open import CA32E.Ready using (with-zeros)
open import CA32E.Right using (answered-with)
open import CA33D.Classes using (all-singles)
open import CA33F.Tail using (known ; ledger ; worth ; module Answer)
open import CA34H.Program using (period-of ; long ; how-many ; zeros-of)
open import CA35D.Triples using (Verdict ; number-is ; uncovered ; lacking ; verdict ; closed-by)
open import CA35K.Record using (all-orders ; module Keep)
open import CA35S.Probes using (module Probing)
open import CA35S.Triples using (look-for ; start)
open import CA36H.Carried hiding (left)
open import CA36H.Follow
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

private variable
  j n : Nat

private
  infixl 4 _then_
  _then_ : {A B : Set} → Maybe (A × List Nat) → (A → List Nat → Maybe B) → Maybe B
  nothing       then f = nothing
  just (x , ns) then f = f x ns

  a-number : List Nat → Maybe (Nat × List Nat)
  a-number []       = nothing
  a-number (n ∷ ns) = just (n , ns)

  name : (w : Nat) → List Nat → Maybe (Var w × List Nat)
  name w ns = a-number ns then λ x ns → found w x ns
    where
    found : (w : Nat) → Nat → List Nat → Maybe (Var w × List Nat)
    found zero    _       ns = nothing
    found (suc w) zero    ns = just (inl tt , ns)
    found (suc w) (suc x) ns = found w x ns then λ y ns → just (inr y , ns)

  -- The last position is read first.
  selection : (w j : Nat) → List Nat → Maybe (Selection w j × List Nat)
  selection w zero    ns = just (tt , ns)
  selection w (suc j) ns = name w ns then λ x ns → selection w j ns then λ s ns → just ((s , x) , ns)

  condition : (w : Nat) → Nat → List Nat → Maybe (Atom w × List Nat)
  condition w 0 ns = name w ns then λ x ns → just (x is false , ns)
  condition w 1 ns = name w ns then λ x ns → just (x is true , ns)
  condition w 2 ns = name w ns then λ x ns → name w ns then λ y ns → just (x ≐ y , ns)
  condition w 3 ns = name w ns then λ x ns → name w ns then λ y ns → just (x ≢ y , ns)
  condition w _ ns = nothing

  conditions : (w k : Nat) → List Nat → Maybe (Problem w × List Nat)
  conditions w zero    ns = just ([] , ns)
  conditions w (suc k) ns = a-number ns then λ r ns → condition w r ns then λ c ns → conditions w k ns then λ cs ns → just (c ∷ cs , ns)

  a-block : (j : Nat) → List Nat → Maybe (Block j × List Nat)
  a-block j ns = a-number ns then λ w ns → selection w j ns then λ s ns → a-number ns then λ k ns → conditions w k ns then λ cs ns → just (block w s cs , ns)

  a-family : (j n : Nat) → List Nat → Maybe (Family (Block j) n × List Nat)
  a-family j zero    ns = just (tt , ns)
  a-family j (suc n) ns = a-family j n ns then λ as ns → a-block j ns then λ a ns → just ((as , a) , ns)

data Blocks : Set where
  blocks : (j n : Nat) → Family (Block j) n → Blocks

private
  some-blocks : List Nat → Maybe (Blocks × List Nat)
  some-blocks ns = a-number ns then λ j ns → a-number ns then λ n ns → a-family j n ns then λ as ns → just (blocks j n as , ns)

  -- The parts are the rest of the line. Their number must be right.
  the-parts : List Nat → Maybe (List Nat)
  the-parts []       = nothing
  the-parts (k ∷ ns) = by k ns
    where
    by : Nat → List Nat → Maybe (List Nat)
    by zero    []       = just ns
    by (suc k) (_ ∷ ms) = by k ms
    by _       _        = nothing

  a-question : (n : Nat) → List Nat → Maybe (Question n × List Nat)
  a-question n ns = a-number ns then by
    where
    by : Nat → List Nat → Maybe (Question n × List Nat)
    by 2 ns = name n ns then λ a ns → name n ns then λ b ns → just (pair a b , ns)
    by 3 ns = name n ns then λ a ns → name n ns then λ b ns → name n ns then λ c ns → just (triple a b c , ns)
    by _ _  = nothing

  so-many : {A : Set} → Nat → (List Nat → Maybe (A × List Nat)) → List Nat → Maybe (List A × List Nat)
  so-many zero    one ns = just ([] , ns)
  so-many (suc k) one ns = one ns then λ x ns → so-many k one ns then λ xs ns → just (x ∷ xs , ns)

  a-group : (n : Nat) → List Nat → Maybe (List (Question n) × List Nat)
  a-group n ns = a-number ns then λ k ns → so-many k (a-question n) ns

  the-groups : (n : Nat) → List Nat → Maybe (List (List (Question n)))
  the-groups n ns = by (a-number ns then λ k ns → so-many k (a-group n) ns)
    where
    by : Maybe (List (List (Question n)) × List Nat) → Maybe (List (List (Question n)))
    by (just (gs , [])) = just gs
    by _                = nothing

------------------------------------------------------------------------
-- 1. All three, after each group of questions

in-numbers : Verdict n → List Nat → List Nat
in-numbers (number-is u)   ns = 0 ∷ u ∷ ns
in-numbers (uncovered _ _) ns = 1 ∷ ns
in-numbers (lacking q qs)  ns = 2 ∷ how-many (q ∷ qs) 0 0 ns

in-short : Carried n → List Nat → List Nat
in-short (counted u)          ns = 0 ∷ u ∷ ns
in-short (never _)            ns = 1 ∷ ns
in-short (pairing _ _ _ qs)   ns = 2 ∷ long qs ∷ ns
in-short (adding _ _ qs fs)   ns = 3 ∷ long qs ∷ long fs ∷ ns

side-by-side : Family (Block j) n → Family Nat n → Ledger n → List (List (Question n)) → List Nat
side-by-side as ns t gs = from t (untouched ns) (untouched ns) gs
  where
  from : Ledger _ → Carried _ → Carried _ → List (List (Question _)) → List Nat
  from t g s []         = []
  from t g s (qs ∷ gs) = now (answered-with joint tuples as ns qs t)
    where
    now : Ledger _ → List Nat
    now t = then-both (looked ns t glance g) (looked ns t sweep s)
      where
      then-both : Carried _ → Carried _ → List Nat
      then-both g s = in-numbers (verdict ns t) (in-short g (in-short s (from t g s gs)))

------------------------------------------------------------------------
-- 2. One way, after each part of the credit

data Way : Set where
  none afresh : Way
  carried-by  : How → Way

pushed : Limits → List Nat → List Nat
pushed (from-to l h) ns = l ∷ h ∷ ns

module _ {j n : Nat} (as : Family (Block j) n) (zeros : Hints n) (period : Maybe Nat) (allowed : Nat) (parts : List Nat) where

  -- CA35S's client
  with-client : Way → Family Nat n → List Nat
  with-client way ns = by way
    where
    open Following if-gaining 0 joint tuples as ns upper-first period

    ending : State × Nat → List Nat
    ending (s , left) = probed s ∷ left ∷ []

    plain : (State → Limits) → List Nat → State × Nat → List Nat
    plain see []       w = ending w
    plain see (a ∷ as) w = then-see (spend-more a w)
      where
      then-see : State × Nat → List Nat
      then-see w = pushed (see (fst w)) (plain see as w)

    carrying : How → List Nat → Followed → List Nat
    carrying how []       f = ending (reached f)
    carrying how (a ∷ as) f = then-see (onwards (a , how) f)
      where
      then-see : Followed → List Nat
      then-see f = pushed (limits-now f) (carrying how as f)

    by : Way → List Nat
    by none             = plain (λ s → best (client s)) parts (opening zeros allowed , 0)
    by afresh           = plain limits parts (opening zeros allowed , 0)
    by (carried-by how) = carrying how parts (opened-with zeros allowed)

  -- The test alone. Only the single blocks are known, so the number is between 0 and their sum.
  test-alone : Way → Family Nat n → List Nat
  test-alone way ns = by way
    where
    widest : Limits
    widest = from-to 0 (all-singles ns)
    open Answer joint tuples as ns using (learn)
    open Keep all-orders joint tuples as ns using (keep)
    open Probing {R = Step} (worth ns) (λ _ → widest) (λ _ _ → []) (λ _ → []) period learn keep (look-for ns)

    opened-alone : State × Nat
    opened-alone = begin (opened [] (known (with-zeros zeros (fresh ns)) 0 0)) start allowed , 0

    of-state : State → Ledger n
    of-state s = ledger (ledger-of (client s))

    ending : State × Nat → List Nat
    ending (s , left) = probed s ∷ left ∷ []

    plain : (State → Limits) → List Nat → State × Nat → List Nat
    plain see []       w = ending w
    plain see (a ∷ as) w = then-see (spend-more a w)
      where
      then-see : State × Nat → List Nat
      then-see w = pushed (see (fst w)) (plain see as w)

    carrying : How → List Nat → State × Nat → Carried n → List Nat
    carrying how []       w c = ending w
    carrying how (a ∷ as) w c = then-look (spend-more a w)
      where
      then-look : State × Nat → List Nat
      then-look w = then-see (looked ns (of-state (fst w)) how c)
        where
        then-see : Carried n → List Nat
        then-see c = pushed (closed-with (number-of c) widest) (carrying how as w c)

    by : Way → List Nat
    by none             = plain (λ _ → widest) parts opened-alone
    by afresh           = plain (λ s → closed-by (verdict ns (of-state s)) widest) parts opened-alone
    by (carried-by how) = carrying how parts opened-alone (untouched ns)

------------------------------------------------------------------------

served : Char → (period allowed : Nat) → Blocks → List Nat → String
served e p b (blocks j n as) parts = by e
  where
  client-by alone-by : Way → String
  client-by way = shown (with-client as (zeros-of as) (period-of p) b parts way (each tuples as))
  alone-by  way = shown (test-alone as (zeros-of as) (period-of p) b parts way (each tuples as))
  by : Char → String
  by 'n' = client-by none
  by 'f' = client-by afresh
  by 'g' = client-by (carried-by glance)
  by 's' = client-by (carried-by sweep)
  by 'N' = alone-by none
  by 'F' = alone-by afresh
  by 'G' = alone-by (carried-by glance)
  by 'S' = alone-by (carried-by sweep)
  by _   = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = by e (numbers (suc (long cs)) cs)
  where
  with-parts : Nat → Nat → Blocks → Maybe (List Nat) → String
  with-parts p b q nothing      = "not a request\n"
  with-parts p b q (just parts) = served e p b q parts

  answered : Nat → Nat → Maybe (Blocks × List Nat) → String
  answered p b nothing         = "not a request\n"
  answered p b (just (q , ns)) = with-parts p b q (the-parts ns)

  questioned : Maybe (Blocks × List Nat) → String
  questioned nothing                       = "not a request\n"
  questioned (just (blocks j n as , ns)) = go (the-groups n ns)
    where
    go : Maybe (List (List (Question n))) → String
    go nothing   = "not a request\n"
    go (just gs) = shown (from (each tuples as))
      where
      from : Family Nat n → List Nat
      from ns = side-by-side as ns (with-zeros (zeros-of as) (fresh ns)) gs

  by : Char → Maybe (List Nat) → String
  by 'q' (just ns)           = questioned (some-blocks ns)
  by _   (just (p ∷ b ∷ ns)) = answered p b (some-blocks ns)
  by _   _                   = "not a request\n"

program : String → String
program input = every-line (lines (primStringToList input))
  where
  every-line : List (List Char) → String
  every-line []       = ""
  every-line (l ∷ ls) = line l & every-line ls
