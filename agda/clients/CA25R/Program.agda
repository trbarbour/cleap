{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25R, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   d    `CA25R.Decide.judge`: "kept", or the first row that leaves the page
--        with its numbers before and after, and then 1 if the rows are in order
--   o    `CA25R.Decide.leaves`: only the first answer, which needs no rows if the bounds are clean
--   e    the control: the same two answers from CA24Q's landed positions, without its bounds
--   m    the page with more fuel, by `CA25R.Rank.gone`
--   r    the control: the same page by CA24Q's `refined`
--   x    wrong on purpose: only the first and the last row are looked at, 1 for kept
--   y    wrong on purpose: whether the rows are in one piece anywhere, 1 for kept
-- the offset, the length, fuel, the additional fuel, how many keys are requested, the keys, how
-- many are decided, each with its key and 0 or 1, and the tree in prefix form: 0 and a number
-- for an answer, 1 for a failure, and 2, a key and the two sides for a draw. A row is its new
-- position, its bits, how its path ends, and its route as lengths of keys with a bit. A
-- semicolon follows each row.
module CA25R.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA12D.Program using (lines)
open import CA19B.Plan using (Route)
open import CA20C.Ends using (End ; Kind ; won ; lost ; halted)
open import CA24Q.Refine using (Moved ; refined)
open import CA25R.Controls using (ends-stay ; one-piece)
open import CA25R.Decide using (leaves ; judge ; judged)
open import CA25R.Rank using (gone ; new-positions)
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

kept-or-not : Maybe (Nat × Nat) → String
kept-or-not nothing        = "kept"
kept-or-not (just (k , j)) = primShowNat k & ">" & primShowNat j

both-shown : Maybe (Nat × Nat) × Bool → String
both-shown (a , b) = kept-or-not a & " " & digit b & "\n"

from-list : (off len : Nat) → List Nat → String
from-list off len js = both-shown (judged off len js)

served : Char → Request → String
served 'd' (request k n f g m ws δ t) = both-shown (judge m ws f g δ t k n)
served 'o' (request k n f g m ws δ t) = kept-or-not (leaves m ws f g δ t k n) & "\n"
served 'e' (request k n f g m ws δ t) = from-list k n (map fst (refined m ws f g δ t k n))
served 'm' (request k n f g m ws δ t) = rows-shown m (gone m ws f g δ t k n)
served 'r' (request k n f g m ws δ t) = rows-shown m (refined m ws f g δ t k n)
served 'x' (request k n f g m ws δ t) = digit (ends-stay k n (new-positions m ws f g δ t k n)) & "\n"
served 'y' (request k n f g m ws δ t) = digit (one-piece (new-positions m ws f g δ t k n)) & "\n"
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
