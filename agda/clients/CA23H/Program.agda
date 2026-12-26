{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23H, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   p    the page, by `CA23H.Page.page`
--   r    the control: one selection of CA21G after the other
--   l    the control: make the list, and take the page from it
--   s    wrong on purpose: the true side of a crossed split is read from the old offset
--   x    wrong on purpose: the page of the table in the order of the rows
--   d    only the sizes of the blocks, added up
-- offset, length, fuel, how many keys are requested, the keys, how many are decided, each with
-- its key and 0 or 1, and the tree in prefix form: 0 and a number for an answer, 1 for a
-- failure, and 2, a key and the two sides for a draw.
module CA23H.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice)
open import CA14C.Program using (Keys ; Bits)
open import CA19B.Plan using (Route)
open import CA12D.Program using (lines)
open import CA18D.Word using (need)
open import CA20C.Ends using (Kind ; won ; lost ; halted ; ends)
open import CA21G.Position using (Place ; selected)
open import CA21G.Exact using (all-places)
open import CA23H.Page using (halves ; page)
open import CA23H.Exact using (take ; drop ; one-by-one)
open import CA23H.Controls using (lexicographic-page ; stale-page)
open import Asking using (number)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primStringAppend ; primShowNat)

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
    offs  : Nat
    len   : Nat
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

  whole : (o n f m : Nat) → List Nat → Maybe Request
  whole o n f m ns with wanted m ns
  ... | nothing             = nothing
  ... | just (_ , [])       = nothing
  ... | just (ks , p ∷ r) with decisions p r
  ...   | nothing         = nothing
  ...   | just (δ , r′) with parsed (suc (length r′)) r′
    where
    length : List Nat → Nat
    length []       = 0
    length (_ ∷ ns) = suc (length ns)
  ...     | just (t , []) = just (request o n f m ks δ t)
  ...     | _             = nothing

  read : List Nat → Maybe Request
  read (o ∷ n ∷ f ∷ m ∷ ns) = whole o n f m ns
  read _                    = nothing

digit : Bool → String
digit false = "0"
digit true  = "1"

bits : (m : Nat) → Bits m → String
bits zero    _       = ""
bits (suc m) (b , ρ) = digit b & bits m ρ

fate-shown : Kind Nat → String
fate-shown (won v) = "won " & primShowNat v
fate-shown lost    = "lost"
fate-shown halted  = "halted"

route-shown : Route → String
route-shown []            = ""
route-shown ((i , b) ∷ r) = " " & primShowNat (size i) & ":" & digit b & route-shown r
  where
  size : ID → Nat
  size []      = 0
  size (_ ∷ i) = suc (size i)

all-shown : {X : Set} → (X → String) → List X → String
all-shown g []       = "\n"
all-shown g (p ∷ ps) = g p & ";" & all-shown g ps

place-shown : (m : Nat) → Place m Nat → String
place-shown m (ρ , r , k) = bits m ρ & " " & fate-shown k & route-shown r

sum : List Nat → Nat
sum []       = 0
sum (n ∷ ns) = n + sum ns

served : Char → Request → String
served 'p' (request o n f m ws δ t) = all-shown (place-shown m) (page m ws f δ t o n)
served 'r' (request o n f m ws δ t) = all-shown (place-shown m) (one-by-one (selected m ws f δ t) o n)
served 'l' (request o n f m ws δ t) = all-shown (place-shown m) (take n (drop o (all-places m ws δ (ends f δ t))))
served 's' (request o n f m ws δ t) = all-shown (place-shown m) (stale-page m ws f δ t o n)
served 'x' (request o n f m ws δ t) = all-shown (bits m) (lexicographic-page m ws δ o n)
served 'd' (request o n f m ws δ t) = primShowNat (sum (halves (need m δ ws))) & "\n"
served _   _                        = "not a request\n"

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
