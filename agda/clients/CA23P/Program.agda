{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23P, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   i    the k-th successful completion with the index, by `CA23P.Select.selected`
--   b    the same, and the rank of its row, by `CA23P.Select.ranked`
--   o    the control: CA22G's selection, which counts the open keys at each path
--   c    the same, and CA22G's rank of its row
--   l    the control: indexing into the list of all successful completions
--   w    wrong on purpose: the bits go to the open keys in the order of the index. It gives the
--        k-th row of a request on a single path, and doesn't look at the tree
-- k, fuel, how many keys are requested, the keys, how many are decided, each with its key and
-- 0 or 1, and the tree in prefix form: 0 and a number for an answer, 1 for a failure, and 2,
-- a key and the two sides for a draw. An answer is its bits, the number of the answer, the
-- result, and its route as lengths of keys with a bit.
module CA23P.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice)
open import CA14C.Program using (Keys ; Bits)
open import CA12D.Program using (lines)
open import CA19B.Plan using (Route)
open import CA20C.Ends using (ends)
open import CA22G.Success as G using (Success)
open import CA22G.Exact using (successes ; _!_)
open import CA23P.Controls using (by-index-order)
open import CA23P.Select using (selected ; ranked)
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
  read _                = nothing

digit-shown : Bool → String
digit-shown false = "0"
digit-shown true  = "1"

bits-shown : (m : Nat) → Bits m → String
bits-shown zero    _       = ""
bits-shown (suc m) (b , ρ) = digit-shown b & bits-shown m ρ

route : Route → String
route []            = ""
route ((i , b) ∷ r) = " " & primShowNat (length i) & ":" & digit-shown b & route r
  where
  length : ID → Nat
  length []      = 0
  length (_ ∷ i) = suc (length i)

rank-shown : Maybe Nat → String
rank-shown (just k) = primShowNat k
rank-shown nothing  = "none"

success-shown : (m : Nat) → (Bits m → String) → Maybe (Success m Nat) → String
success-shown m rank nothing                = "out of range\n"
success-shown m rank (just (ρ , r , n , v)) = bits-shown m ρ & " #" & primShowNat n & " =" & primShowNat v & route r & rank ρ & "\n"

served : Char → Request → String
served 'i' (request k f m ws δ t) = success-shown m (λ _ → "") (selected m ws f δ t k)
served 'b' (request k f m ws δ t) = success-shown m (λ ρ → " @" & rank-shown (ranked m ws f δ t ρ)) (selected m ws f δ t k)
served 'o' (request k f m ws δ t) = success-shown m (λ _ → "") (G.selected m ws f δ t k)
served 'c' (request k f m ws δ t) = success-shown m (λ ρ → " @" & rank-shown (G.ranked m ws f δ t ρ)) (G.selected m ws f δ t k)
served 'l' (request k f m ws δ t) = success-shown m (λ _ → "") (successes m ws δ 0 (ends f δ t) ! k)
served 'w' (request k f m ws δ t) = bits-shown m (by-index-order m ws δ k) & "\n"
served _   _                      = "not a request\n"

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
