{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24Q, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   m    the page with more fuel, end by end, by `CA24Q.Refine.refined`
--   r    the control: row by row, by `CA24Q.Refine.row-by-row`
--   p    the control: each row as a page of its own, by `refined`
--   s    whether the page can begin and end where it does, and for each of its rows its number
--        among the winners before, the new winners in the old ends before its own, and its
--        number after. For a row that had won, the last is the sum of the other two.
--   x    wrong on purpose: the rows at the same numbers with more fuel
--   y    wrong on purpose: the first row carried over, and counting on from there
-- the offset, the length, fuel, the additional fuel, how many keys are requested, the keys, how
-- many are decided, each with its key and 0 or 1, and the tree in prefix form: 0 and a number
-- for an answer, 1 for a failure, and 2, a key and the two sides for a draw. A row is its new
-- position, its bits, how its path ends, and its route as lengths of keys with a bit. A
-- semicolon follows each row.
module CA24Q.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice)
open import CA14C.Program using (Keys ; Bits)
open import CA12D.Program using (lines)
open import CA19B.Plan using (Route)
open import CA20C.Ends using (End ; Kind ; won ; lost ; halted)
open import CA21G.Position using (block)
open import CA23E.Carry using (carry)
open import CA23E.Wins using (win-index ; gained)
open import CA24Q.Refine using (Moved ; refined ; row-by-row ; clean)
open import CA24Q.Controls using (reread ; count-on)
open import Asking using (number)
open import Agda.Builtin.Nat using (_<_)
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
    from  : Nat
    many  : Nat
    fuel  : Nat
    more  : Nat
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

  whole : (k n f g m : Nat) → List Nat → Maybe Request
  whole k n f g m ns with wanted m ns
  ... | nothing             = nothing
  ... | just (_ , [])       = nothing
  ... | just (ks , p ∷ r) with decisions p r
  ...   | nothing         = nothing
  ...   | just (δ , r′) with parsed (suc (length r′)) r′
    where
    length : List Nat → Nat
    length []       = 0
    length (_ ∷ ns) = suc (length ns)
  ...     | just (t , []) = just (request k n f g m ks δ t)
  ...     | _             = nothing

  read : List Nat → Maybe Request
  read (k ∷ n ∷ f ∷ g ∷ m ∷ ns) = whole k n f g m ns
  read _                        = nothing

digit : Bool → String
digit false = "0"
digit true  = "1"

bits : (m : Nat) → Bits m → String
bits zero    _       = ""
bits (suc m) (b , ρ) = digit b & bits m ρ

fate-shown : Kind Nat → String
fate-shown (won v) = "won=" & primShowNat v
fate-shown lost    = "lost"
fate-shown halted  = "halted"

route : Route → String
route []            = ""
route ((i , b) ∷ r) = " " & primShowNat (size i) & ":" & digit b & route r
  where
  size : ID → Nat
  size []      = 0
  size (_ ∷ i) = suc (size i)

path-shown : End Nat → String
path-shown (r , k) = fate-shown k & route r

rows-shown : (m : Nat) → List (Moved m Nat) → String
rows-shown m []             = "\n"
rows-shown m ((k , p) ∷ ps) = primShowNat k & " " & bits m (fst p) & " " & path-shown (snd p) & ";" & rows-shown m ps

-- One pass down the tree for each row
singly : (m : Nat) → Keys m → (f g : Nat) → Decisions → Tree Nat → (off len : Nat) → List (Moved m Nat)
singly m ws f g δ t off zero      = []
singly m ws f g δ t off (suc len) = refined m ws f g δ t off 1 ++ singly m ws f g δ t (suc off) len

positions-shown : List Nat → String
positions-shown []       = "\n"
positions-shown (k ∷ ks) = primShowNat k & ";" & positions-shown ks

-- The rows from `k` on, as many as asked for and present
winners-shown : (m : Nat) → Keys m → (f g : Nat) → Decisions → Tree Nat → (n k : Nat) → String
winners-shown m ws f g δ t zero    k = "\n"
winners-shown m ws f g δ t (suc n) k = at (k < block m δ ws)
  where
  at : Bool → String
  at false = "\n"
  at true  = primShowNat (win-index m ws f δ t k) & "+" & primShowNat (gained m ws f g δ t k) & ":" & primShowNat (win-index m ws (f + g) δ t (carry m ws f g δ t k)) & ";"
           & winners-shown m ws f g δ t n (suc k)

served : Char → Request → String
served 'm' (request k n f g m ws δ t) = rows-shown m (refined m ws f g δ t k n)
served 'r' (request k n f g m ws δ t) = rows-shown m (row-by-row m ws f g δ t k n)
served 'p' (request k n f g m ws δ t) = rows-shown m (singly m ws f g δ t k n)
served 's' (request k n f g m ws δ t) = digit (clean m ws f δ t k) & digit (clean m ws f δ t (k + n)) & " " & winners-shown m ws f g δ t n k
served 'x' (request k n f g m ws δ t) = rows-shown m (reread m ws f g δ t k n)
served 'y' (request k n f g m ws δ t) = positions-shown (count-on m ws f g δ t k n)
served _   _                          = "not a request\n"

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
