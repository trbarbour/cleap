{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35R, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core doesn't
-- import it. A request is a letter and then numbers. Each way first answers all
-- questions that are needed, whether or not four are named already.
--   t    CA35D's verdict
--   p    the certificate that is made: 0 and its entries, or 1, four blocks and the tuple that they share
--   m    the certificate is made and then used for this step's verdict
--   c    this step's verdict with the certificate of the request
--   n    the verdict if each of the four that are named is solved
-- First comes the certificate: how many entries, and for each the four blocks, how many places, and the places. Only `c`
-- looks at it. Then comes the family as in CA31R.Program. A verdict is 0 and the number, or 1, the four blocks that it names and how
-- many more such groups there are, or 2 and how many pairs and how many triples are lacking.
module CA35R.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Language using (Val ; Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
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
open import CA34H.Program using (as-number ; zeros-of)
open import CA35D.Program using (in-numbers ; lacks)
import CA35D.Triples as Old
open import CA35R.Quadruples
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

  places : (k : Nat) → List Nat → Maybe (List Nat × List Nat)
  places zero    ns = just ([] , ns)
  places (suc k) ns = a-number ns then λ a ns → places k ns then λ as ns → just (a ∷ as , ns)

  -- The members of the four are read as numbers, since the size of the family comes later.
  Raw : Set
  Raw = List Nat × List Nat

  raw-entries : (k : Nat) → List Nat → Maybe (List Raw × List Nat)
  raw-entries zero    ns = just ([] , ns)
  raw-entries (suc k) ns = places 4 ns then λ fs ns → a-number ns then λ l ns → places l ns then λ ps ns → raw-entries k ns then λ es ns → just ((fs , ps) ∷ es , ns)

  entries : (n : Nat) → List Raw → Maybe (List (Entry n) × List Nat)
  entries n []               = just ([] , [])
  entries n ((fs , ps) ∷ rs) = name n fs then λ a fs → name n fs then λ b fs → name n fs then λ c fs → name n fs then λ e _ → entries n rs then λ es ns → just ((four a b c e , ps) ∷ es , ns)

  record Asked : Set where
    constructor asked
    field
      {positions members} : Nat
      given  : List (Entry members)
      blocks : Family (Block positions) members

  read-all : List Nat → Maybe Asked
  read-all ns = a-number ns then λ k ns → raw-entries k ns then λ rs ns → a-number ns then λ j ns → a-number ns then λ n ns → a-family j n ns then λ as ns → entries n rs then λ es _ → finished es as ns
    where
    finished : {j n : Nat} → List (Entry n) → Family (Block j) n → List Nat → Maybe Asked
    finished es as []      = just (asked es as)
    finished es as (_ ∷ _) = nothing

  bits : (j : Nat) → Val j → List Nat → List Nat
  bits zero    v           ns = ns
  bits (suc j) (v , true)  ns = bits j v (1 ∷ ns)
  bits (suc j) (v , false) ns = bits j v (0 ∷ ns)

  the-four : {n : Nat} → Four n → List Nat → List Nat
  the-four (four a b c e) ns = as-number a ∷ as-number b ∷ as-number c ∷ as-number e ∷ ns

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

  in-list : List (Entry n) → List Nat
  in-list []             = []
  in-list ((f , c) ∷ es) = the-four f (size c ∷ (c ++ in-list es))

  what-is-made : Made as → List Nat
  what-is-made (certificate es) = 0 ∷ size es ∷ in-list es
  what-is-made (all-four f v)   = 1 ∷ the-four f (bits j v [])

  used : Family Nat n → Ledger n → Made as → List Nat
  used ns t (certificate es) = in-numbers (verdict as es ns t) []
  used ns t (all-four f v)   = 1 ∷ the-four f []

served : Char → Maybe Asked → String
served 't' (just (asked es as)) = shown (with-answers as λ ns t → in-numbers (Old.verdict ns t) [])
served 'p' (just (asked es as)) = shown (with-answers as λ ns t → what-is-made as (prepare as ns t))
served 'm' (just (asked es as)) = shown (with-answers as λ ns t → used as ns t (prepare as ns t))
served 'c' (just (asked es as)) = shown (with-answers as λ ns t → in-numbers (verdict as es ns t) [])
served 'n' (just (asked es as)) = shown (with-answers as λ ns t → in-numbers (verdict-with (not-empty as) ns t) [])
served _   _                    = "not a request\n"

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
