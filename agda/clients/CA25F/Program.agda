{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25F, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   s    the k-th success in the order of the request, by `CA25F.Select.selected`
--   c    the bits of that row, and how many successes begin with its first bit, its first two
--        bits, and so on, all successes first, by `CA25F.Select.counted`
--   a    the number of successes whose first bit is false
--   t    the control: CA24L's table without the other rows, and the k-th of it
--   p    the k-th success in the order of the paths, by CA23P. It is the same one where the
--        two orders agree
--   x    wrong on purpose: `a`, with the first key taken as decided before the search
-- k, fuel, how many keys are requested, the keys, how many are decided, each with its key and
-- 0 or 1, and the tree in prefix form: 0 and a number for an answer, 1 for a failure, and 2,
-- a key and the two sides for a draw. An answer is its bits, the result, and its route as
-- lengths of keys with a bit.
module CA25F.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice)
open import CA14C.Program using (Keys ; Bits)
open import CA12D.Program using (lines)
open import CA19B.Plan using (Route)
open import CA22G.Exact using (_!_ ; mapped)
open import CA23P.Select using () renaming (selected to path-selected)
open import CA25F.Controls using (as-decided)
open import CA25F.Exact using (successes ; unnumbered)
open import CA25F.Select using (Won ; selected ; counted)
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

bit : Nat → Bool
bit zero    = false
bit (suc _) = true

record Request : Set where
  constructor request
  field
    place : Nat
    fuel  : Nat
    width : Nat
    keys  : Keys width
    given : Decisions
    plan  : Tree Nat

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
  ... | just (δ , r) = just ((key n , bit b) ∷ δ , r)
  decisions (suc p) _            = nothing

  -- The first argument bounds the depth.
  parsed : Nat → List Nat → Maybe (Tree Nat × List Nat)
  parsed (suc d) (0 ∷ v ∷ ns) = just (ret v , ns)
  parsed (suc d) (1 ∷ ns)     = just (fail , ns)
  parsed (suc d) (2 ∷ n ∷ ns) with parsed d ns
  ... | nothing = nothing
  ... | just (l , r) with parsed d r
  ...   | nothing        = nothing
  ...   | just (l′ , r′) = just (choice (key n) l l′ , r′)
  parsed _       _            = nothing

  whole : (k f m : Nat) → List Nat → Maybe Request
  whole k f m ns with wanted m ns
  ... | nothing             = nothing
  ... | just (_ , [])       = nothing
  ... | just (ks , p ∷ r) with decisions p r
  ...   | nothing         = nothing
  ...   | just (δ , r′) with parsed (suc (length r′)) r′
    where
    length : List Nat → Nat
    length []       = 0
    length (_ ∷ ns) = suc (length ns)
  ...     | just (t , []) = just (request k f m ks δ t)
  ...     | _             = nothing

  read : List Nat → Maybe Request
  read (k ∷ f ∷ m ∷ ns) = whole k f m ns
  read _                    = nothing

digit : Bool → String
digit false = "0"
digit true  = "1"

bits : (m : Nat) → Bits m → String
bits zero    _       = ""
bits (suc m) (b , ρ) = digit b & bits m ρ

route : Route → String
route []            = ""
route ((i , b) ∷ r) = " " & primShowNat (size i) & ":" & digit b & route r
  where
  size : ID → Nat
  size []      = 0
  size (_ ∷ i) = suc (size i)

shown : (m : Nat) → Maybe (Won m Nat) → String
shown m nothing            = "none\n"
shown m (just (ρ , r , v)) = bits m ρ & " " & primShowNat v & route r & "\n"

-- The counts of the beginnings of a row: `before` is what has been read, the last bit first.
beginnings : (List Bool → Nat) → (m : Nat) → Bits m → (List Bool → List Bool) → String
beginnings count zero    _       before = "\n"
beginnings count (suc m) (b , ρ) before = " " & primShowNat (count (before (b ∷ []))) & beginnings count m ρ (λ p → before (b ∷ p))

counts-shown : (List Bool → Nat) → (m : Nat) → Maybe (Won m Nat) → String
counts-shown count m nothing        = "none " & primShowNat (count []) & "\n"
counts-shown count m (just (ρ , _)) = bits m ρ & " " & primShowNat (count []) & beginnings count m ρ (λ p → p)

served : Char → Request → String
served 's' (request k f m ws δ t)             = shown m (selected m ws f δ t k)
served 'c' (request k f m ws δ t)             = counts-shown (counted m ws f δ t) m (selected m ws f δ t k)
served 'a' (request k f m ws δ t)             = primShowNat (counted m ws f δ t (false ∷ [])) & "\n"
served 't' (request k f m ws δ t)             = shown m (successes m ws f δ t ! k)
served 'p' (request k f m ws δ t)             = shown m (mapped unnumbered (path-selected m ws f δ t k))
served 'x' (request k f zero ws δ t)          = "0\n"
served 'x' (request k f (suc m) ws δ t)       = primShowNat (as-decided ws f δ t false) & "\n"
served _   _                                  = "not a request\n"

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
