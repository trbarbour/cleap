{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26G, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   u    the rows that were halted and are won or lost now, by `CA26G.Update.updates`
--   l    the rows that are halted again, by `longer`
--   p    the old table with both put in, by `patched`
--   s    one unit after the other: the updates of each step, with the stopped paths kept
--   r    the control: the same, with the stopped paths found anew from the root for each step
--   t    the control: both tables of CA24L are made and compared, row by row
--   b    the control: one unit after the other, with two tables for each step
--   x    wrong on purpose: every row with another end
--   y    wrong on purpose: the updates numbered along the paths
-- the fuel before, the new units, how many keys are requested, the keys, how many are decided,
-- each with its key and 0 or 1, and the tree in prefix form: 0 and a number for an answer, 1
-- for a failure, and 2, a key and the two sides for a draw. A change is a number, how the row's
-- path ends, and its route as lengths of keys with a bit. A semicolon follows each change, and
-- a stroke each step.
module CA26G.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice)
open import CA14C.Program using (Keys ; map)
open import CA12D.Program using (lines)
open import CA19B.Plan using (Route)
open import CA20C.Ends using (End ; Kind ; won ; lost ; halted)
open import CA21G.Position using (Place)
open import CA24L.Slice using (table)
open import CA26G.Update using (Stop ; stops ; further ; Change ; updates ; patched ; settled ; out-of-fuel)
open import CA26G.Controls using (any-change ; along ; settle ; grow)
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

  whole : (f g m : Nat) → List Nat → Maybe Request
  whole f g m ns with wanted m ns
  ... | nothing             = nothing
  ... | just (_ , [])       = nothing
  ... | just (ks , p ∷ r) with decisions p r
  ...   | nothing         = nothing
  ...   | just (δ , r′) with parsed (suc (length r′)) r′
    where
    length : List Nat → Nat
    length []       = 0
    length (_ ∷ ns) = suc (length ns)
  ...     | just (t , []) = just (request f g m ks δ t)
  ...     | _             = nothing

  read : List Nat → Maybe Request
  read (f ∷ g ∷ m ∷ ns) = whole f g m ns
  read _                = nothing

digit : Bool → String
digit false = "0"
digit true  = "1"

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

end-shown : End Nat → String
end-shown (r , k) = fate-shown k & route r

each-shown : List (Change Nat) → String
each-shown []             = ""
each-shown ((k , e) ∷ us) = primShowNat k & " " & end-shown e & ";" & each-shown us

ends-of : {m : Nat} → List (Place m Nat) → String
ends-of []             = "\n"
ends-of ((_ , e) ∷ ps) = end-shown e & ";" & ends-of ps

-- The rows that were halted and are settled now, from two tables whose first row has the number `k`
filtered : {m : Nat} → Nat → List (Place m Nat) → List (Place m Nat) → List (Change Nat)
filtered k ((_ , _ , a) ∷ ps) ((_ , e) ∷ qs) = keep (out-of-fuel a && settled (snd e))
  where
  keep : Bool → List (Change Nat)
  keep true  = (k , e) ∷ filtered (suc k) ps qs
  keep false = filtered (suc k) ps qs
filtered k _ _ = []

-- `n` steps of one unit each
kept anew both-tables : (m : Nat) → Keys m → Decisions → Tree Nat → Nat → Nat → String
kept m ws δ t f n = go n (stops f δ t)
  where
  go : Nat → List (Stop Nat) → String
  go zero    ss = "\n"
  go (suc n) ss = each-shown (updates m ws δ 1 ss) & "|" & go n (further 1 ss)
anew m ws δ t f zero    = "\n"
anew m ws δ t f (suc n) = each-shown (updates m ws δ 1 (stops f δ t)) & "|" & anew m ws δ t (suc f) n
both-tables m ws δ t f zero    = "\n"
both-tables m ws δ t f (suc n) = each-shown (filtered 0 (table m ws f δ t) (table m ws (suc f) δ t)) & "|" & both-tables m ws δ t (suc f) n

renumbered : List Nat → List (Change Nat) → List (Change Nat)
renumbered (n ∷ ns) ((_ , e) ∷ us) = (n , e) ∷ renumbered ns us
renumbered _        _              = []

served : Char → Request → String
served 'u' (request f g m ws δ t) = each-shown (settle m ws f g δ t) & "\n"
served 'l' (request f g m ws δ t) = each-shown (grow m ws f g δ t) & "\n"
served 'p' (request f g m ws δ t) = ends-of (patched (settle m ws f g δ t ++ grow m ws f g δ t) 0 (table m ws f δ t))
served 's' (request f g m ws δ t) = kept m ws δ t f g
served 'r' (request f g m ws δ t) = anew m ws δ t f g
served 't' (request f g m ws δ t) = each-shown (filtered 0 (table m ws f δ t) (table m ws (f + g) δ t)) & "\n"
served 'b' (request f g m ws δ t) = both-tables m ws δ t f g
served 'x' (request f g m ws δ t) = each-shown (any-change m ws f g δ t) & "\n"
served 'y' (request f g m ws δ t) = each-shown (renumbered (along 0 (map fst us)) us) & "\n"
  where us = settle m ws f g δ t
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
