{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35H, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   h    at the start and after each part, what CA34S's certificate says and CA34H's whole verdict for the same ledger; then the
--        pairs that were known to be empty before the first solve, and all questions that were paid, in their order
--   k    what the certificate says, at the start and after each part
--   f    what the verdict says first, for the same client
-- The first number is 0 for all earlier blocks as the choice, and else those that gain are taken. The second says how many solves lie
-- between two looks at the limits (0: only between the rounds). The third is 0 if no pair is known to be empty, and else all pairs
-- are tested by position first. Then come the parts with their number first, and the family as in CA31R.Program.
--   What is said: 0 and the number, 1 and four blocks, 2 and a pair, or 3 and a triple. A whole verdict: 0 and the number, or 1, how many
-- fours and all of them, or 2, how many questions and all of them. A list of questions: how many, and each as above.
module CA35H.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Language using (Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA21J.Tuples using (Selection)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Program using (shown)
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (upper-first)
open import CA32D.Many using (Choice)
open import CA32R.Controls using (no-zeros)
open import CA33F.Tail using (Asked ; question)
open import CA33R.Program using (period-of ; choice-of ; zeros-of ; long ; as-number)
open import CA34H.Cliques using (Four ; four ; Verdict ; number-is ; crowded ; lacking ; verdict)
open import CA34S.Certificate
open import CA34S.Right using (pays)
open import CA35H.Observed
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

private variable
  n : Nat

record Asks : Set where
  constructor asks-of
  field
    positions size : Nat
    family         : Family (Block positions) size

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

  -- The parts, and what follows them
  parted : (k : Nat) → List Nat → Maybe (List Nat × List Nat)
  parted zero    ns = just ([] , ns)
  parted (suc k) ns = a-number ns then λ a ns → parted k ns then λ as ns → just (a ∷ as , ns)

private
  finished : Asks → List Nat → Maybe Asks
  finished q []      = just q
  finished q (_ ∷ _) = nothing

  read-all : List Nat → Maybe Asks
  read-all ns = a-number ns then λ j ns → a-number ns then λ n ns → a-family j n ns then λ as ns → finished (asks-of j n as) ns

------------------------------------------------------------------------
-- What is said, in numbers in front of others

of-four : Four n → List Nat → List Nat
of-four (four a b c e) ns = as-number a ∷ as-number b ∷ as-number c ∷ as-number e ∷ ns

of-question : Question n → List Nat → List Nat
of-question (pair a b)     ns = 2 ∷ as-number a ∷ as-number b ∷ ns
of-question (triple a b c) ns = 3 ∷ as-number a ∷ as-number b ∷ as-number c ∷ ns

said : Said n → List Nat → List Nat
said (number u)   ns = 0 ∷ u ∷ ns
said (together f) ns = 1 ∷ of-four f ns
said (asks q)     ns = of-question q ns

all-of : {A : Set} → (A → List Nat → List Nat) → List A → List Nat → List Nat
all-of f xs ns = long xs ∷ go xs
  where
  go : List _ → List Nat
  go []       = ns
  go (x ∷ xs) = f x (go xs)

in-full : Verdict n → List Nat → List Nat
in-full (number-is u)  ns = 0 ∷ u ∷ ns
in-full (crowded f fs) ns = 1 ∷ all-of of-four (f ∷ fs) ns
in-full (lacking q qs) ns = 2 ∷ all-of of-question (q ∷ qs) ns

known-empty : Hints n → List Nat → List Nat
known-empty = all-of λ ab → of-question (pair (fst ab) (snd ab))

module _ {j n : Nat} (which : Choice n) (period : Maybe Nat) (parts : List Nat) (as : Family (Block j) n) (zeros : Hints n) where

  private
    module _ (ns : Family Nat n) where
      module C = Stopping which 0 joint tuples as ns upper-first period

      along : (C.Client → List Nat → List Nat) → List Nat → C.Client × Nat → List Nat → List Nat
      along see ps w end = see (fst w) (more ps)
        where
        more : List Nat → List Nat
        more []       = end
        more (p ∷ ps) = along see ps (C.add p w) end

      kept fresh whole : C.Client → List Nat → List Nat
      kept  c = said (certificate-says (C.certificate-now c))
      fresh c = said (verdict-says (verdict ns (C.ledger-now c)))
      whole c = in-full (verdict ns (C.ledger-now c))

      opened : C.Client × Nat
      opened = C.start zeros , 0

  both only-kept only-fresh : List Nat
  both       = from (each tuples as)
    where
    from : Family Nat n → List Nat
    from ns = along ns (λ c rest → kept ns c (whole ns c rest)) parts (opened ns)
      (known-empty zeros (all-of (λ q → of-question (question q)) (pays joint tuples as ns which 0 upper-first period zeros parts) []))
  only-kept  = from (each tuples as)
    where
    from : Family Nat n → List Nat
    from ns = along ns (kept ns) parts (opened ns) []
  only-fresh = from (each tuples as)
    where
    from : Family Nat n → List Nat
    from ns = along ns (fresh ns) parts (opened ns) []

served : Char → (choice period tested : Nat) → List Nat → Asks → String
served e w p t parts (asks-of j n as) = by e (known t)
  where
  known : Nat → Hints n
  known zero    = no-zeros
  known (suc _) = zeros-of as
  by : Char → Hints n → String
  by 'h' zs = shown (both       (choice-of w) (period-of p) parts as zs)
  by 'k' zs = shown (only-kept  (choice-of w) (period-of p) parts as zs)
  by 'f' zs = shown (only-fresh (choice-of w) (period-of p) parts as zs)
  by _   _  = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = by (numbers (suc (long cs)) cs)
  where
  answered : Nat → Nat → Nat → List Nat → Maybe Asks → String
  answered w p t parts nothing  = "not a request\n"
  answered w p t parts (just q) = served e w p t parts q

  after-the-parts : Nat → Nat → Nat → Maybe (List Nat × List Nat) → String
  after-the-parts w p t nothing             = "not a request\n"
  after-the-parts w p t (just (parts , ns)) = answered w p t parts (read-all ns)

  by : Maybe (List Nat) → String
  by (just (w ∷ p ∷ t ∷ k ∷ ns)) = after-the-parts w p t (parted k ns)
  by _                           = "not a request\n"

program : String → String
program input = all (lines (primStringToList input))
  where
  all : List (List Char) → String
  all []       = ""
  all (l ∷ ls) = line l & all ls
