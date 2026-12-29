{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34S, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   c    CA33F's client with a look after each triple. All pairs are tested by position first
--   r    CA33R's client, with the certificate that is given classes
--   s    the same client with this step's certificate, which is given none
--   a    the same, but the certificate starts from the beginning after each solve
--   v    CA33F's client, and CA34H's whole verdict each time the limits are read
-- The first number is 0 for all earlier blocks as the choice, and else those that gain are taken. The
-- second says how many solves lie between two looks at the limits (0: only between the rounds). Then
-- come the parts with their number first, the family as in CA31R.Program, and a class for each
-- block, 0 to 2. Only r reads the classes.
--   The answer: for the opened client and after each part the best limits, how many solves were paid
-- and how many are left. For r the certificate follows as in CA33R.Program. For s and a: 0 and the number, or 1 and
-- the four blocks of which any two share something, or 2 and how many pairs there are to go, or 3 and how many triples.
module CA34S.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Language using (Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA21J.Tuples using (Selection)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Program using (shown)
open import CA31P.Hints using (Hints)
open import CA31R.Client
open import CA31R.Tight using (Step ; upper-first)
open import CA32D.Many using (Choice)
open import CA32E.Ready using (with-zeros)
open import CA33D.Classes using (Class ; first ; second ; third)
open import CA33F.Tail using (ledger ; worth ; module Answer ; bounds-of ; in-round ; one-then-tail) renaming (known to with-ledger)
open import CA33R.Program using (Classed ; classed ; period-of ; choice-of ; zeros-of ; long ; as-number) renaming (without to plain-client ; stopping to with-classes)
open import CA33R.Stop using (module Certified)
open import CA34H.Cliques using (four ; verdict ; closed-by)
open import CA34S.Certificate
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_-_)
open import Agda.Builtin.String using (String ; primStringToList)

private variable
  n : Nat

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

  a-class : List Nat → Maybe (Class × List Nat)
  a-class (0 ∷ ns) = just (first , ns)
  a-class (1 ∷ ns) = just (second , ns)
  a-class (2 ∷ ns) = just (third , ns)
  a-class _        = nothing

  the-classes : (n : Nat) → List Nat → Maybe (Family Class n × List Nat)
  the-classes zero    ns = just (tt , ns)
  the-classes (suc n) ns = the-classes n ns then λ cs ns → a-class ns then λ c ns → just ((cs , c) , ns)

private
  finished : Classed → List Nat → Maybe Classed
  finished q []      = just q
  finished q (_ ∷ _) = nothing

  read-all : List Nat → Maybe Classed
  read-all ns = a-number ns then λ j ns → a-number ns then λ n ns → a-family j n ns then λ as ns → the-classes n ns then λ cs ns → finished (classed j n as cs) ns

------------------------------------------------------------------------
in-numbers : Certificate n → List Nat → List Nat
in-numbers (counted u)            ns = 0 ∷ u ∷ ns
in-numbers (refused (four a b c e)) ns = 1 ∷ as-number a ∷ as-number b ∷ as-number c ∷ as-number e ∷ ns
in-numbers c@(pairing _ _ _ _)    ns = 2 ∷ long (asks-for c) ∷ ns
in-numbers c@(adding _ _ _ _)     ns = 3 ∷ long (asks-for c) ∷ ns

module _ {j n : Nat} (which : Choice n) (period : Maybe Nat) (parts : List Nat) (as : Family (Block j) n) (zeros : Hints n) where
  private
    -- For each of the clients
    module Along {C : Set} (add : Nat → C × Nat → C × Nat) (see : C → Limits) (more-of : C → List Nat → List Nat) where

      along : Nat → List Nat → C × Nat → List Nat
      along given ps w@(c , left) = lowest (see c) ∷ highest (see c) ∷ (given - left) ∷ left ∷ more-of c (more ps)
        where
        more : List Nat → List Nat
        more []       = []
        more (p ∷ ps) = along (given + p) ps (add p w)

  stopping : List Nat
  stopping = from (each tuples as)
    where
    from : Family Nat n → List Nat
    from ns = let module C = Stopping which 0 joint tuples as ns upper-first period in Along.along C.add C.best (λ c → in-numbers (C.certificate-now c)) 0 parts (C.start zeros , 0)

  -- With the same certificate, but all of it is made again after each solve.
  anew : List Nat
  anew = from (each tuples as)
    where
    from : Family Nat n → List Nat
    from ns = opening (with-zeros zeros (fresh ns))
      where
      module C = Certified {R = Step} (worth ns) (bounds-of which 0 ns) (in-round which 0 ns) (one-then-tail which 0 ns) period
                           (Answer.learn joint tuples as ns) (λ t _ → certificate ns (ledger t)) number-of asks-for
      opening : Ledger n → List Nat
      opening t = Along.along C.add C.best (λ c → in-numbers (snd (C.ledger-of c))) 0 parts (C.opened upper-first (with-ledger t 0 0 , certificate ns t) , 0)

  whole-verdict : List Nat
  whole-verdict = from (each tuples as)
    where
    from : Family Nat n → List Nat
    from ns = Along.along G.add W.best (λ _ ns → ns) 0 parts (B.opened upper-first (with-ledger (with-zeros zeros (fresh ns)) 0 0) , 0)
      where
      module W = Clients Step (worth ns)
      module B = W.Between (λ t → closed-by (verdict ns (ledger t)) (bounds-of which 0 ns t)) (in-round which 0 ns) (one-then-tail which 0 ns) period
      module G = B.Given (Answer.learn joint tuples as ns)

served : Char → (choice period : Nat) → List Nat → Classed → String
served 'c' w p parts (classed j n as cs) = shown (plain-client  (choice-of w) (period-of p) parts as cs (zeros-of as))
served 'r' w p parts (classed j n as cs) = shown (with-classes  (choice-of w) (period-of p) parts as cs (zeros-of as))
served 's' w p parts (classed j n as _)  = shown (stopping      (choice-of w) (period-of p) parts as (zeros-of as))
served 'a' w p parts (classed j n as _)  = shown (anew          (choice-of w) (period-of p) parts as (zeros-of as))
served 'v' w p parts (classed j n as _)  = shown (whole-verdict (choice-of w) (period-of p) parts as (zeros-of as))
served _   _ _ _     _                   = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = by (numbers (suc (long cs)) cs)
  where
  answered : Nat → Nat → List Nat → Maybe Classed → String
  answered w p parts nothing  = "not a request\n"
  answered w p parts (just q) = served e w p parts q

  after-the-parts : Nat → Nat → Maybe (List Nat × List Nat) → String
  after-the-parts w p nothing             = "not a request\n"
  after-the-parts w p (just (parts , ns)) = answered w p parts (read-all ns)

  by : Maybe (List Nat) → String
  by (just (w ∷ p ∷ k ∷ ns)) = after-the-parts w p (parted k ns)
  by _                       = "not a request\n"

program : String → String
program input = all (lines (primStringToList input))
  where
  all : List (List Char) → String
  all []       = ""
  all (l ∷ ls) = line l & all ls
