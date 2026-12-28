{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31F, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   b    both limits, and how many pairs and triples were solved
--   t    the same for each allowance from 0 to the given one
--   k    the low and the high number of each pair at the end, and whether all is calm
--   c    CA30R's own run, printed like `b`
-- The numbers are the rule (0: no sweep, 1: the near sweep, k: over all pairs, at most k - 1
-- times), how many solves are allowed, and then the family as in CA30R: the number of positions
-- and of blocks, and for each block how many names it has, the name at each position, how many
-- conditions it has, and each condition: 0 or 1 and a name for "is 0" or "is 1", 2 or 3 and two
-- names for "equal" or "different". Name 0 is the newest one.
module CA31F.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Language using (Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA21J.Tuples using (Selection)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each ; named)
open import CA30R.Ledger
open import CA30R.Program using (Request ; request ; shown)
open import CA30R.Spend using (State ; left ; ledger ; module Solve)
open import CA31F.Sweep
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_-_)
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

  finished : Request → List Nat → Maybe Request
  finished q []      = just q
  finished q (_ ∷ _) = nothing

  read : List Nat → Maybe Request
  read ns = a-number ns then λ j ns → a-number ns then λ n ns → a-family j n ns then λ as ns → finished (request j n as) ns

module _ {j n : Nat} (as : Family (Block j) n) where

  private
    ran : Rule → Family Nat n → Nat → State n × Limits
    ran rule ns allowed = both (Swept.run joint tuples as ns rule allowed)
      where
      both : Solve.Run joint tuples as ns → State n × Limits
      both (Solve.run-of s k) = s , k

    own : Family Nat n → Nat → State n × Limits
    own ns allowed = both (Solve.run joint tuples as ns allowed)
      where
      both : Solve.Run joint tuples as ns → State n × Limits
      both (Solve.run-of s k) = s , k

    told : Nat → State n × Limits → List Nat → List Nat
    told allowed (s , from-to l h) ns = l ∷ h ∷ (allowed - left s) ∷ ns

    with-numbers : (Family Nat n → List Nat) → List Nat
    with-numbers f = f (each tuples as)

    flat : {A : Set} → (A → List Nat) → List A → List Nat
    flat f []       = []
    flat f (x ∷ xs) = f x ++ flat f xs

    cells : Family Nat n → State n × Limits → List Nat
    cells ns (s , _) = by (ledger s)
      where
      as-number : Bool → Nat
      as-number true  = 1
      as-number false = 0
      by : Ledger n → List Nat
      by t = as-number (calm ns (everywhere n) t) ∷ flat (λ a → flat (λ b → low (look t a b) ∷ high (look t a b) ∷ []) (named n)) (named n)

  once every kept own-run : Rule → Nat → List Nat
  once    rule allowed = with-numbers λ ns → told allowed (ran rule ns allowed) []
  own-run rule allowed = with-numbers λ ns → told allowed (own ns allowed) []
  kept    rule allowed = with-numbers λ ns → cells ns (ran rule ns allowed)
  every   rule allowed = with-numbers λ ns → from ns allowed []
    where
    from : Family Nat n → Nat → List Nat → List Nat
    from ns zero    more = told 0 (ran rule ns 0) more
    from ns (suc k) more = from ns k (told (suc k) (ran rule ns (suc k)) more)

rule-of : Nat → Rule
rule-of 0       = no-sweep
rule-of 1       = near-sweep
rule-of (suc k) = full-sweep k

served : Char → Rule → Nat → Request → String
served 'b' rule allowed (request j n as) = shown (once as rule allowed)
served 't' rule allowed (request j n as) = shown (every as rule allowed)
served 'k' rule allowed (request j n as) = shown (kept as rule allowed)
served 'c' rule allowed (request j n as) = shown (own-run as rule allowed)
served _   _    _       _                = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = by (numbers (suc (length cs)) cs)
  where
  length : List Char → Nat
  length []       = 0
  length (_ ∷ cs) = suc (length cs)
  ask : Nat → Nat → Maybe Request → String
  ask rule allowed nothing  = "not a request\n"
  ask rule allowed (just q) = served e (rule-of rule) allowed q
  by : Maybe (List Nat) → String
  by (just (rule ∷ allowed ∷ ns)) = ask rule allowed (read ns)
  by _                            = "not a request\n"

program : String → String
program input = every-line (lines (primStringToList input))
  where
  every-line : List (List Char) → String
  every-line []       = ""
  every-line (l ∷ ls) = line l & every-line ls
