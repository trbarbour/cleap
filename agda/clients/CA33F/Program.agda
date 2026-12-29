{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33F, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   a, g    CA32R's client, with all earlier blocks, and with those that gain
--   A, G    the same with a stop in the tail
-- The first number is 1 if the end is looked into, and else 0. The second says how many triples
-- follow each look (nothing for a and g). Then come, as in CA32R.Program, zeros, the order of the rounds,
-- the checkpoints, the parts with their number first, and the family.
--   The answer: how many pairs are proved to be apart, and then for the opened client and after each part
-- the best limits, how many solves were paid and how many are left. If the end is looked into, then 1 if
-- the ledger is at rest for this choice, and else 0, and the number of pairs that aren't solved.
module CA33F.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose)
open import CA13H.Language using (Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA21J.Tuples using (Selection)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each ; everyone)
open import CA30R.Ledger
open import CA30R.Program using (Request ; request ; shown)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (Step ; three-first ; upper-first)
open import CA32D.Many using (Choice ; all-earlier ; if-gaining)
open import CA32E.Apart using (by-position)
open import CA32E.Ready using (module Zeros ; all-pairs)
open import CA32R.Combined using (module Combined)
open import CA33F.Rest using (at-rest)
open import CA33F.Tail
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

  finished : Request → List Nat → Maybe Request
  finished q []      = just q
  finished q (_ ∷ _) = nothing

  read : List Nat → Maybe Request
  read ns = a-number ns then λ j ns → a-number ns then λ n ns → a-family j n ns then λ as ns → finished (request j n as) ns

------------------------------------------------------------------------
period-of : Nat → Maybe Nat
period-of zero    = nothing
period-of (suc k) = just k

long : {A : Set} → List A → Nat
long []       = 0
long (_ ∷ xs) = suc (long xs)

module _ {j n : Nat} (audit : Nat) (steps : List Step) (period : Maybe Nat) (parts : List Nat) (as : Family (Block j) n) (which : Choice n) (zeros : Hints n) where
  private
    pair-of : Limits → List Nat → List Nat
    pair-of (from-to l h) ns = l ∷ h ∷ ns

    not-solved : Ledger n → Nat
    not-solved t = all (all-pairs n)
      where
      all : Hints n → Nat
      all []             = 0
      all ((a , b) ∷ ps) = choose (high (look t a b) ≤ᵇ low (look t a b)) 0 1 + all ps

    seen-in-the-end : Family Nat n → Ledger n → List Nat
    seen-in-the-end ns t = by audit
      where
      yes-no : Bool → Nat
      yes-no true  = 1
      yes-no false = 0
      by : Nat → List Nat
      by zero    = []
      by (suc _) = yes-no (at-rest which ns t) ∷ not-solved t ∷ []

    -- For either client
    module Along {C : Set} (add : Nat → C × Nat → C × Nat) (see : C → Limits) (ending : C → List Nat) where

      along : Nat → List Nat → C × Nat → List Nat
      along given ps w@(c , left) = pair-of (see c) ((given - left) ∷ left ∷ more ps)
        where
        more : List Nat → List Nat
        more []       = ending c
        more (p ∷ ps) = along (given + p) ps (add p w)

  before : List Nat
  before = long zeros ∷ from (each tuples as)
    where
    from : Family Nat n → List Nat
    from ns = let module C = Combined which joint tuples as ns steps period in Along.along C.add C.best (λ c → seen-in-the-end ns (C.ledger-of c)) 0 parts (C.start zeros , 0)

  dropping : Nat → List Nat
  dropping group = long zeros ∷ from (each tuples as)
    where
    from : Family Nat n → List Nat
    from ns = let module C = Dropping which group joint tuples as ns steps period in Along.along C.add C.best (λ c → seen-in-the-end ns (ledger (C.ledger-of c))) 0 parts (C.start zeros , 0)

zeros-if : {j : Nat} → Nat → Family (Block j) n → Hints n
zeros-if         0 as = []
zeros-if {n = n} _ as = Zeros.proved by-position as (all-pairs n)

steps-of : Nat → List Step
steps-of 0 = three-first
steps-of _ = upper-first

served : Char → (audit group zeros order period : Nat) → List Nat → Request → String
served 'a' e g z o p parts (request j n as) = shown (before   e (steps-of o) (period-of p) parts as all-earlier (zeros-if z as))
served 'g' e g z o p parts (request j n as) = shown (before   e (steps-of o) (period-of p) parts as if-gaining  (zeros-if z as))
served 'A' e g z o p parts (request j n as) = shown (dropping e (steps-of o) (period-of p) parts as all-earlier (zeros-if z as) g)
served 'G' e g z o p parts (request j n as) = shown (dropping e (steps-of o) (period-of p) parts as if-gaining  (zeros-if z as) g)
served _   _ _ _ _ _ _     _                = "not a request\n"

line : List Char → String
line []       = ""
line (c ∷ cs) = by (numbers (suc (long cs)) cs)
  where
  answered : (e g z o p : Nat) → List Nat → Maybe Request → String
  answered e g z o p parts nothing  = "not a request\n"
  answered e g z o p parts (just q) = served c e g z o p parts q

  after-the-parts : (e g z o p : Nat) → Maybe (List Nat × List Nat) → String
  after-the-parts e g z o p nothing             = "not a request\n"
  after-the-parts e g z o p (just (parts , ns)) = answered e g z o p parts (read ns)

  by : Maybe (List Nat) → String
  by (just (e ∷ g ∷ z ∷ o ∷ p ∷ k ∷ ns)) = after-the-parts e g z o p (parted k ns)
  by _                                   = "not a request\n"

program : String → String
program input = all (lines (primStringToList input))
  where
  all : List (List Char) → String
  all []       = ""
  all (l ∷ ls) = line l & all ls
