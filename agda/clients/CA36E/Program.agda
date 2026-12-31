{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36E, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core doesn't
-- import it. A request is a letter and then numbers. Each way first answers all pairs and triples that are needed.
--   e    this step's verdict, `at-least`, and how many candidates for four there are
--   d    CA35D's verdict for the same ledger
-- The first number says how many of the candidates are solved, the first ones first. Only `e` looks at it. Then comes the family as
-- in CA31R.Program. A verdict is 0 and the number, or 1, the five blocks that it names and how many more such groups there are, or 2 and how
-- many pairs and how many triples are lacking, or 3, four blocks and how many more fours are lacking. For CA35D's verdict four are named.
module CA36E.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Language using (Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA15C.Finite using (size)
open import CA21J.Tuples using (Selection)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Ledger ; fresh)
open import CA30R.Program using (shown)
open import CA32E.Ready using (with-zeros)
open import CA32E.Right using (answered-with)
open import CA34H.Program using (as-number ; zeros-of ; how-many)
open import CA35D.Program using (lacks) renaming (in-numbers to three-in-numbers)
import CA35D.Triples as Old
open import CA35R.Quadruples using (verdict-with)
open import CA36E.Quads
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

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

  first : {A : Set} → Nat → List A → List A
  first zero    _        = []
  first (suc k) []       = []
  first (suc k) (x ∷ xs) = x ∷ first k xs

in-numbers : {n : Nat} → Verdict n → List Nat → List Nat
in-numbers (number-is u)                   ns = 0 ∷ u ∷ ns
in-numbers (five-share (five a b c e o) fs) ns = 1 ∷ as-number a ∷ as-number b ∷ as-number c ∷ as-number e ∷ as-number o ∷ size fs ∷ ns
in-numbers (lacking q qs)                  ns = 2 ∷ how-many (q ∷ qs) 0 0 ns
in-numbers (lacking₄ (four a b c e) fs)    ns = 3 ∷ as-number a ∷ as-number b ∷ as-number c ∷ as-number e ∷ size fs ∷ ns

data Asked : Set where
  asked : (solves j n : Nat) → Family (Block j) n → Asked

module _ {j n : Nat} (as : Family (Block j) n) where

  -- All that is lacking by position is answered, and then something is done with the ledger.
  with-answers : (Family Nat n → Ledger n → List Nat) → List Nat
  with-answers f = from (each tuples as)
    where
    from : Family Nat n → List Nat
    from ns = by (with-zeros (zeros-of as) (fresh ns))
      where
      by : Ledger n → List Nat
      by t = f ns (answered-with joint tuples as ns (lacks (verdict-with (λ _ → []) ns t)) t)

  told : Nat → Family Nat n → Ledger n → List Nat
  told k ns t = by (uncovered-in ns t (all-groups t))
    where
    by : List (Four n) → List Nat
    by cs = with-some (solve-all as (first k cs))
      where
      with-some : Answers n → List Nat
      with-some st = in-numbers (verdict ns t st) (at-least ns t st ∷ size cs ∷ [])

read-all : List Nat → Maybe Asked
read-all ns = a-number ns then λ k ns → a-number ns then λ j ns → a-number ns then λ n ns → a-family j n ns then λ as ns → finished (asked k j n as) ns
  where
  finished : Asked → List Nat → Maybe Asked
  finished q []      = just q
  finished q (_ ∷ _) = nothing

served : Char → Maybe Asked → String
served 'e' (just (asked k j n as)) = shown (with-answers as (told as k))
served 'd' (just (asked k j n as)) = shown (with-answers as λ ns t → three-in-numbers (Old.verdict ns t) [])
served _   _                       = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = by (numbers (suc (size cs)) cs)
  where
  by : Maybe (List Nat) → String
  by nothing   = "not a request\n"
  by (just ns) = served e (read-all ns)

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every []       = ""
  every (l ∷ ls) = line l & every ls
