{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32D, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   b    CA31D's two limits, how many pairs and triples CA30R's way solved, and CA31D's after it
--   a    the limits of this step with all earlier blocks, how many CA31D's way solved, and how
--        many triples came after it
--   g    the same with the blocks that gain
--   t u  as a and g, but only the limits, for each allowance from 0 to the given one
--   e    the upper limits when all pairs and then all triples are solved: CA31D's and the two of
--        this step. Then the order of the plan
--   s    another kind of request, see `every-five`
-- The numbers are as in CA31D.Program: how many solves are allowed (`e` takes no notice), the
-- number of positions and the number of blocks. Then for each block how many names it has, the
-- name at each position, how many conditions it has, and each condition: 0 or 1 and a name for
-- "is 0" or "is 1", 2 or 3 and two names for "equal" or "different". Name 0 is the newest one.
module CA32D.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Language using (Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA21J.Tuples using (Selection)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each ; everyone)
open import CA30E.Plan using (Plan ; in-order)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; left ; module Solve)
open import CA31D.Two using (two-limits ; module Both)
open import CA32D.Controls using (as-given ; every-pair ; every-triple)
open import CA32D.Many
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_-_ ; _<_ ; _==_ ; div-helper ; mod-helper)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

record Request : Set where
  constructor request
  field
    positions blocks : Nat
    family : Family (Block positions) blocks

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

shown : List Nat → String
shown []       = "\n"
shown (n ∷ []) = primShowNat n & "\n"
shown (n ∷ ns) = primShowNat n & " " & shown ns

-- All that there is to know, for any members
module _ {X : Set} (meet : X → X → X) (number : X → Nat) {n : Nat} (xs : Family X n) (ns : Family Nat n) where

  all-solved : List (Question n) → Ledger n → Ledger n
  all-solved []       t = t
  all-solved (q ∷ qs) t = all-solved qs (Solve.solved meet number xs ns t q)

  pairs-solved : Ledger n
  pairs-solved = all-solved (every-pair (everyone n)) (fresh ns)

  -- The upper limits along a plan, when its triples are solved too
  three-uppers : Ledger n → Plan 0 n → List Nat
  three-uppers t P = with-ledger (all-solved (every-triple (in-order P (everyone n))) t)
    where
    with-ledger : Ledger n → List Nat
    with-ledger t = highest (two-limits ns t P) ∷ upper-with all-earlier ns t P ∷ upper-with if-gaining ns t P ∷ []

module _ {j n : Nat} (as : Family (Block j) n) where

  before : Nat → List Nat
  before allowed = by (each tuples as)
    where
    by : Family Nat n → List Nat
    by ns = told (Both.solve joint tuples as ns allowed)
      where
      told : Both.Result joint tuples as ns → List Nat
      told (Both.result u (Solve.run-of s (from-to l h))) = l ∷ h ∷ (allowed - u) ∷ (u - left s) ∷ []

  now-with : Choice n → Nat → List Nat
  now-with which allowed = by (each tuples as)
    where
    by : Family Nat n → List Nat
    by ns = told (Many.solve which joint tuples as ns allowed)
      where
      told : Many.Outcome which joint tuples as ns → List Nat
      told (Many.outcome u (Solve.run-of s (from-to l h))) = l ∷ h ∷ (allowed - u) ∷ (u - left s) ∷ []

  every-allowance : Choice n → Nat → List Nat
  every-allowance which zero    = both-of (Blocks.tighter which 0 as)
    where
    both-of : Limits → List Nat
    both-of (from-to l h) = l ∷ h ∷ []
  every-allowance which (suc k) = every-allowance which k ++ both-of (Blocks.tighter which (suc k) as)
    where
    both-of : Limits → List Nat
    both-of (from-to l h) = l ∷ h ∷ []

  everything : List Nat
  everything = by (each tuples as)
    where
    number-of : {n : Nat} → Var n → Nat
    number-of {suc n} (inl _) = 0
    number-of {suc n} (inr i) = suc (number-of i)
    names : {m : Nat} → Family (Var n) m → List Nat → List Nat
    names {zero}  _        ns = ns
    names {suc m} (ps , x) ns = names ps (number-of x ∷ ns)
    by : Family Nat n → List Nat
    by ns = with-pairs (pairs-solved joint tuples as ns)
      where
      with-plan : Ledger n → Plan 0 n → List Nat
      with-plan t P = three-uppers joint tuples as ns t P ++ names (in-order P (everyone n)) []
      with-pairs : Ledger n → List Nat
      with-pairs t = with-plan t (planned t)

------------------------------------------------------------------------
-- The same rule for sets that no block has to show. The request `s A` is for all families of
-- five sets of four things that begin with the set A, from 0 to 15, in the order given.

module Sets where

  Four : Set
  Four = Family Bool 4

  meet : Four → Four → Four
  meet = both
    where
    and : Bool → Bool → Bool
    and true  b = b
    and false _ = false
    both : {n : Nat} → Family Bool n → Family Bool n → Family Bool n
    both {zero}  _        _        = tt
    both {suc n} (as , a) (bs , b) = both as bs , and a b

  join : Four → Four → Four
  join = both
    where
    or : Bool → Bool → Bool
    or true  _ = true
    or false b = b
    both : {n : Nat} → Family Bool n → Family Bool n → Family Bool n
    both {zero}  _        _        = tt
    both {suc n} (as , a) (bs , b) = both as bs , or a b

  number : Four → Nat
  number = count
    where
    one-if : Bool → Nat
    one-if true  = 1
    one-if false = 0
    count : {n : Nat} → Family Bool n → Nat
    count {zero}  _        = 0
    count {suc n} (bs , b) = count bs + one-if b

  set : Nat → Four
  set = digits 4
    where
    digits : (n : Nat) → Nat → Family Bool n
    digits zero    k = tt
    digits (suc n) k = digits n (div-helper 0 1 k 1) , (0 < mod-helper 0 1 k 1)

  -- All families, those for which CA31D's limit is the number, the one with all earlier members,
  -- and the one with those that gain; those for which the second is below the first, the third
  -- below the second, and the second below the third; and those with a limit below the number
  record Tally : Set where
    constructor tally
    field
      families two-exact all-exact gaining-exact all-below gaining-below all-below-gaining wrong : Nat

  add-if : Bool → Nat → Nat
  add-if true  k = suc k
  add-if false k = k

  or-below : Nat → Nat → Nat → Nat → Bool
  or-below u a b c = by (a < u) (by (b < u) (c < u))
    where
    by : Bool → Bool → Bool
    by true  _ = true
    by false b = b

  one-family : Family Four 5 → Tally → Tally
  one-family xs@(((((_ , a) , b) , c) , d) , e) T = by (three-uppers meet number xs ns (pairs-solved meet number xs ns) (as-given 0 5)) (number (join a (join b (join c (join d e))))) T
    where
    ns = each number xs
    by : List Nat → Nat → Tally → Tally
    by (h ∷ h′ ∷ h″ ∷ []) u (tally f x y z p q r w) =
      tally (suc f) (add-if (h == u) x) (add-if (h′ == u) y) (add-if (h″ == u) z) (add-if (h′ < h) p) (add-if (h″ < h′) q) (add-if (h′ < h″) r) (add-if (or-below u h h′ h″) w)
    by _ u T = T

  all-with : {m : Nat} (k : Nat) → (Family Four (k + m) → Tally → Tally) → Family Four m → Tally → Tally
  all-with zero    f xs T = f xs T
  all-with (suc k) f xs T = each-set 16 T
    where
    each-set : Nat → Tally → Tally
    each-set zero    T = T
    each-set (suc i) T = each-set i (all-with k (λ ys → f (moved k ys)) (xs , set i) T)
      where
      moved : {m : Nat} (k : Nat) → Family Four (k + suc m) → Family Four (suc k + m)
      moved zero    ys       = ys
      moved (suc k) (ys , y) = moved k ys , y

  every-five : Nat → List Nat
  every-five a = told (all-with 4 one-family (tt , set a) (tally 0 0 0 0 0 0 0 0))
    where
    told : Tally → List Nat
    told (tally f x y z p q r w) = f ∷ x ∷ y ∷ z ∷ p ∷ q ∷ r ∷ w ∷ []

served : Char → Nat → Request → String
served 'b' allowed (request j n as) = shown (before as allowed)
served 'a' allowed (request j n as) = shown (now-with as all-earlier allowed)
served 'g' allowed (request j n as) = shown (now-with as if-gaining allowed)
served 't' allowed (request j n as) = shown (every-allowance as all-earlier allowed)
served 'u' allowed (request j n as) = shown (every-allowance as if-gaining allowed)
served 'e' allowed (request j n as) = shown (everything as)
served _   _       _                = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = by (numbers (suc (length cs)) cs)
  where
  length : List Char → Nat
  length []       = 0
  length (_ ∷ cs) = suc (length cs)
  ask : Nat → Maybe Request → String
  ask allowed nothing  = "not a request\n"
  ask allowed (just q) = served e allowed q
  for-sets : Char → List Nat → String
  for-sets 's' (a ∷ []) = shown (Sets.every-five a)
  for-sets _   _        = "not a request\n"
  by : Maybe (List Nat) → String
  by nothing                   = "not a request\n"
  by (just ns@(_ ∷ []))        = for-sets e ns
  by (just (allowed ∷ ns))     = ask allowed (read ns)
  by (just [])                 = "not a request\n"

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every []       = ""
  every (l ∷ ls) = line l & every ls
