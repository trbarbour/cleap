{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21G, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   s    the completion at a position, by `CA21G.Position.selected`, and the rank of its row
--   l    the control: indexing into the list of all completions
--   x    wrong on purpose: the row at that position of the lexicographic table
-- the position, fuel, how many keys are requested, the keys, how many are decided, each with
-- its key and 0 or 1, and the tree in prefix form: 0 for an answer, 1 for a failure, and 2, a
-- key and the two sides for a draw. An answer is its bits, how its path ends, its route as
-- lengths of keys with a bit, and the rank.
module CA21G.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice)
open import CA14C.Program using (Keys ; Bits)
open import CA12D.Program using (lines)
open import CA19B.Plan using (Route)
open import CA20C.Ends using (Kind ; won ; lost ; halted ; ends)
open import CA21G.Position
open import CA21G.Exact using (all-places ; _!_)
open import Agda.Builtin.Nat using (_<_)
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
  parsed (suc d) (0 ∷ ns)     = just (ret 7 , ns)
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

digit : Bool → String
digit false = "0"
digit true  = "1"

bits : (m : Nat) → Bits m → String
bits zero    _       = ""
bits (suc m) (b , ρ) = digit b & bits m ρ

fate-shown : Kind Nat → String
fate-shown (won _) = "won"
fate-shown lost    = "lost"
fate-shown halted  = "halted"

route : Route → String
route []            = ""
route ((i , b) ∷ r) = " " & primShowNat (size i) & ":" & digit b & route r
  where
  size : ID → Nat
  size []      = 0
  size (_ ∷ i) = suc (size i)

rank-shown : Maybe Nat → String
rank-shown (just k) = primShowNat k
rank-shown nothing  = "none"

place-shown : (m : Nat) → (Bits m → String) → Maybe (Place m Nat) → String
place-shown m rank nothing            = "out of range\n"
place-shown m rank (just (ρ , r , k)) = bits m ρ & " " & fate-shown k & route r & rank ρ & "\n"

served : Char → Request → String
served 's' (request k f m ws δ t) = place-shown m (λ ρ → " @" & rank-shown (ranked m ws f δ t ρ)) (selected m ws f δ t k)
served 'l' (request k f m ws δ t) = place-shown m (λ _ → "") (all-places m ws δ (ends f δ t) ! k)
served 'x' (request k f m ws δ t) = only (only-if (k < block m δ ws) (row-at m δ ws k))
  where
  only : Maybe (Bits m) → String
  only (just ρ) = bits m ρ & "\n"
  only nothing  = "out of range\n"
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
