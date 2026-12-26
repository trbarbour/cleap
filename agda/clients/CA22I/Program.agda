{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22I, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   b    the basic interval, by `CA22I.Bounds.interval`
--   c    the interval with checked blocks, by `checked-interval`
--   x    wrong on purpose: a stopped block is given up as soon as one of its rows fails
-- fuel, how many keys are requested, the keys, how many are decided, each with its key and 0 or
-- 1, and the plan in prefix form: 0, how many keys, the keys, how many guards and the guards
-- for a block, and 1, a key and the two sides for a split. A guard is 0 for equal or 1 for
-- different, and two terms: 0 and 1 are bits, and 2 and more are the positions 0 and more. The
-- program prints the two numbers and the status.
module CA22I.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Decisions ; Status ; exhausted ; cut)
open import CA14C.Program using (Keys ; Guards ; Atom ; Term ; Var ; bit ; var ; _≐_ ; _≠_ ; map)
open import CA12D.Program using (lines)
open import CA19B.Plan using (Plan ; block ; split ; tree)
open import CA20C.Ends using (ends ; ends-status)
open import CA22I.Bounds
open import CA22I.Controls using (strict)
open import Asking using (number)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat ; primStringAppend)

infixr 5 _&_
_&_ : String → String → String
_&_ = primStringAppend

-- The first argument bounds the length.
numbers : Nat → List Char → Maybe (List Nat)
numbers zero    _          = nothing
numbers (suc k) []         = just []
numbers (suc k) (' ' ∷ cs) with number cs
... | nothing         = nothing
... | just (n , rest) with numbers k rest
...   | nothing = nothing
...   | just ns = just (n ∷ ns)
numbers (suc k) (_ ∷ _)    = nothing

key : Nat → ID
key zero    = []
key (suc n) = true ∷ key n

truth : Nat → Bool
truth zero    = false
truth (suc _) = true

record Request : Set where
  constructor request
  field
    fuel  : Nat
    width : Nat
    keys  : Keys width
    given : Decisions
    plan  : Plan Nat

private
  wanted : (m : Nat) → List Nat → Maybe (Keys m × List Nat)
  wanted zero    ns       = just (tt , ns)
  wanted (suc m) []       = nothing
  wanted (suc m) (n ∷ ns) with wanted m ns
  ... | nothing        = nothing
  ... | just (ks , r) = just ((key n , ks) , r)

  decisions : Nat → List Nat → Maybe (Decisions × List Nat)
  decisions zero    ns           = just ([] , ns)
  decisions (suc p) (n ∷ b ∷ ns) with decisions p ns
  ... | nothing       = nothing
  ... | just (δ , r) = just ((key n , truth b) ∷ δ , r)
  decisions (suc p) _            = nothing

  position : (n : Nat) → Nat → Maybe (Var n)
  position zero    _       = nothing
  position (suc n) zero    = just (inl tt)
  position (suc n) (suc k) with position n k
  ... | nothing = nothing
  ... | just x  = just (inr x)

  term : (n : Nat) → Nat → Maybe (Term n)
  term n 0             = just (bit false)
  term n 1             = just (bit true)
  term n (suc (suc k)) with position n k
  ... | nothing = nothing
  ... | just x  = just (var x)

  atom : {n : Nat} → Nat → Maybe (Term n) → Maybe (Term n) → Maybe (Atom n)
  atom 0 (just s) (just t) = just (s ≐ t)
  atom 1 (just s) (just t) = just (s ≠ t)
  atom _ _        _        = nothing

  guards : (n g : Nat) → List Nat → Maybe (Guards n × List Nat)
  guards n zero    ns               = just ([] , ns)
  guards n (suc g) (o ∷ s ∷ t ∷ ns) with atom o (term n s) (term n t) | guards n g ns
  ... | just a | just (gs , r) = just (a ∷ gs , r)
  ... | _      | _              = nothing
  guards n (suc g) _                = nothing

  -- The first argument bounds the depth.
  parsed : Nat → List Nat → Maybe (Plan Nat × List Nat)
  parsed (suc d) (0 ∷ n ∷ ns) with wanted n ns
  ... | just (ks , g ∷ r) = blocked (guards n g r)
    where
    blocked : Maybe (Guards n × List Nat) → Maybe (Plan Nat × List Nat)
    blocked nothing         = nothing
    blocked (just (gs , r)) = just (block n ks gs (λ _ → 7) , r)
  ... | _                 = nothing
  parsed (suc d) (1 ∷ n ∷ ns) with parsed d ns
  ... | nothing = nothing
  ... | just (l , r) with parsed d r
  ...   | nothing        = nothing
  ...   | just (l′ , r′) = just (split (key n) l l′ , r′)
  parsed _       _            = nothing

  whole : (f m : Nat) → List Nat → Maybe Request
  whole f m ns with wanted m ns
  ... | nothing             = nothing
  ... | just (_ , [])       = nothing
  ... | just (ks , p ∷ r) with decisions p r
  ...   | nothing         = nothing
  ...   | just (δ , r′) with parsed (suc (length r′)) r′
    where
    length : List Nat → Nat
    length []       = 0
    length (_ ∷ ns) = suc (length ns)
  ...     | just (t , []) = just (request f m ks δ t)
  ...     | _             = nothing

  read : List Nat → Maybe Request
  read (f ∷ m ∷ ns) = whole f m ns
  read _            = nothing

-- Only the outermost block is judged, which is enough to be wrong.
given-up : (m : Nat) → Keys m → Nat → Decisions → Plan Nat → Nat
given-up m ws f δ (block n ks gs g) = most m ws δ (marked (strict n ks gs) δ (ends f δ (tree (block n ks gs g))))
given-up m ws f δ (split i p q)     = snd (checked-interval m ws f δ (split i p q))

shown : Nat × Nat → Status → String
shown (l , u) s = primShowNat l & " " & primShowNat u & word s
  where
  word : Status → String
  word exhausted = " exhausted\n"
  word cut       = " cut\n"

-- `interval` and `checked-interval` are `bounds` of these two lists.
report : (m : Nat) → Keys m → Decisions → List (Marked Nat) → String
report m ws δ es = shown (bounds m ws δ es) (ends-status (map snd es))

served : Char → Request → String
served 'b' (request f m ws δ p) = report m ws δ (plain (ends f δ (tree p)))
served 'c' (request f m ws δ p) = report m ws δ (checked f δ p)
served 'x' (request f m ws δ p) = primShowNat (given-up m ws f δ p) & "\n"
served _   _                    = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) with numbers (suc (length cs)) cs
  where
  length : List Char → Nat
  length []       = 0
  length (_ ∷ cs) = suc (length cs)
... | nothing = "not a request\n"
... | just ns with read ns
...   | nothing = "not a request\n"
...   | just q  = served e q

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
