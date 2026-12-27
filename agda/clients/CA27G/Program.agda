{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27G, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   i    the answers at the given numbers, one after the other, from one index
--   h    what the index holds after them: places, cells, and paths in the cells
--   p    the control: the search once, and then CA25F's `pick` from the start for each number
--   s    the control: CA25F's `selected` for each number, with a search of its own
--   w    wrong on purpose: the index is made with one unit of fuel less
-- how many numbers are asked for, the numbers, fuel, how many keys are requested, the keys,
-- how many are decided, each with its key and 0 or 1, and the tree in prefix form: 0 and a
-- number for an answer, 1 for a failure, and 2, a key and the two sides for a draw. An answer
-- is its bits, the result, and its route as lengths of keys with a bit.
module CA27G.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA12D.Program using (lines)
open import CA19B.Plan using (Route)
open import CA22H.Index using (start)
open import CA23P.Select using (from-index)
open import CA25F.Select using (Path ; Won ; pick ; selected)
open import CA27G.Index using (Amount ; amount ; opened ; after ; answers ; held-by ; winning)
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
    asked : List Nat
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

  whole : (asked : List Nat) (f m : Nat) → List Nat → Maybe Request
  whole asked f m ns with wanted m ns
  ... | nothing             = nothing
  ... | just (_ , [])       = nothing
  ... | just (ks , p ∷ r) with decisions p r
  ...   | nothing         = nothing
  ...   | just (δ , r′) with parsed (suc (length r′)) r′
    where
    length : List Nat → Nat
    length []       = 0
    length (_ ∷ ns) = suc (length ns)
  ...     | just (t , []) = just (request asked f m ks δ t)
  ...     | _             = nothing

  taken : Nat → List Nat → Maybe (List Nat × List Nat)
  taken zero    ns       = just ([] , ns)
  taken (suc n) []       = nothing
  taken (suc n) (k ∷ ns) with taken n ns
  ... | nothing        = nothing
  ... | just (ks , r) = just (k ∷ ks , r)

  read : List Nat → Maybe Request
  read []       = nothing
  read (n ∷ ns) with taken n ns
  ... | just (ks , f ∷ m ∷ r) = whole ks f m r
  ... | _                     = nothing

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

shown : (m : Nat) → List (Maybe (Won m Nat)) → String
shown m []                      = "\n"
shown m (nothing ∷ as)          = "none;" & shown m as
shown m (just (ρ , r , v) ∷ as) = bits m ρ & " " & primShowNat v & route r & ";" & shown m as

amount-shown : Amount → String
amount-shown (amount p c n) = primShowNat p & " " & primShowNat c & " " & primShowNat n & "\n"

less : Nat → Nat
less zero    = zero
less (suc f) = f

served : Char → Request → String
served 'i' (request ks f m ws δ t) = shown m (answers (opened m ws f δ t) ks)
served 'h' (request ks f m ws δ t) = amount-shown (held-by (after ks (opened m ws f δ t)))
served 'p' (request ks f m ws δ t) = from (winning (from-index f δ (start m ws δ) t))
  where
  from : List (Path Nat) → String
  from cs = shown m (map (pick m δ ws cs) ks)
served 's' (request ks f m ws δ t) = shown m (map (selected m ws f δ t) ks)
served 'w' (request ks f m ws δ t) = shown m (answers (opened m ws (less f) δ t) ks)
served _   _                       = "not a request\n"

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
