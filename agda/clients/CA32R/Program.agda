{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32R, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers. The letter
-- says how the upper limit is read off the ledger:
--   r    CA31R's client
--   a    many earlier blocks, and all of them
--   g    many earlier blocks, those that gain
-- The first number is 1 if all pairs are tested by position before the first solve, and else 0. The
-- second is 0 for CA30R's three rounds first, and 1 for the round for the upper limit before the
-- third. Then come the checkpoints (0: only between the rounds, k: also after every k solves), the
-- parts with their number first, and the family as in CA31R.Program.
--   The answer: how many pairs are proved to be apart, and then for the opened client and after each part
-- the best limits, how many solves were paid and how many are left.
module CA32R.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Language using (Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA21J.Tuples using (Selection)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Program using (Request ; request ; shown)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (Step ; three-first ; upper-first ; bounds ; module Tight)
open import CA32D.Many using (Choice ; all-earlier ; if-gaining)
open import CA32E.Apart using (by-position)
open import CA32E.Ready using (module Zeros ; with-zeros ; all-pairs)
open import CA32R.Combined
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

module _ {j n : Nat} (steps : List Step) (period : Maybe Nat) (parts : List Nat) (as : Family (Block j) n) where
  private
    pair-of : Limits → List Nat → List Nat
    pair-of (from-to l h) ns = l ∷ h ∷ ns

    -- For either client
    module Along {C : Set} (add : Nat → C × Nat → C × Nat) (see : C → Limits) where

      along : Nat → List Nat → C × Nat → List Nat
      along given ps w@(c , left) = pair-of (see c) ((given - left) ∷ left ∷ more ps)
        where
        more : List Nat → List Nat
        more []       = []
        more (p ∷ ps) = along (given + p) ps (add p w)

  -- `zeros` has a proof for each of its pairs.
  with-two : Hints n → List Nat
  with-two zeros = long zeros ∷ from (each tuples as)
    where
    from : Family Nat n → List Nat
    from ns = opened (with-zeros zeros (fresh ns))
      where
      module T = Tight joint tuples as ns steps period
      opened : Ledger n → List Nat
      opened t = Along.along T.add T.best 0 parts (T.next steps t (bounds ns t) , 0)

  with-many : Choice n → Hints n → List Nat
  with-many which zeros = long zeros ∷ from (each tuples as)
    where
    from : Family Nat n → List Nat
    from ns = let module C = Combined which joint tuples as ns steps period in Along.along C.add C.best 0 parts (C.start zeros , 0)

  zeros-if : Nat → Hints n
  zeros-if 0 = []
  zeros-if _ = Zeros.proved by-position as (all-pairs n)

steps-of : Nat → List Step
steps-of 0 = three-first
steps-of _ = upper-first

served : Char → (zeros order period : Nat) → List Nat → Request → String
served 'r' z o p parts (request j n as) = shown (with-two  (steps-of o) (period-of p) parts as             (zeros-if (steps-of o) (period-of p) parts as z))
served 'a' z o p parts (request j n as) = shown (with-many (steps-of o) (period-of p) parts as all-earlier (zeros-if (steps-of o) (period-of p) parts as z))
served 'g' z o p parts (request j n as) = shown (with-many (steps-of o) (period-of p) parts as if-gaining  (zeros-if (steps-of o) (period-of p) parts as z))
served _   _ _ _ _     _                = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = by (numbers (suc (long cs)) cs)
  where
  answered : (z o p : Nat) → List Nat → Maybe Request → String
  answered z o p parts nothing  = "not a request\n"
  answered z o p parts (just q) = served e z o p parts q

  after-the-parts : (z o p : Nat) → Maybe (List Nat × List Nat) → String
  after-the-parts z o p nothing             = "not a request\n"
  after-the-parts z o p (just (parts , ns)) = answered z o p parts (read ns)

  by : Maybe (List Nat) → String
  by (just (z ∷ o ∷ p ∷ k ∷ ns)) = after-the-parts z o p (parted k ns)
  by _                           = "not a request\n"

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every []       = ""
  every (l ∷ ls) = line l & every ls
