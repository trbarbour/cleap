{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24L, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   p    a slice in the order of the request, by `CA24L.Slice.slice`
--   c    the same, and for each row its rank among the paths by CA21G, if selection there gives
--        the same path back
--   t    the control: the slice of the whole table, which is made from its start
--   b    the control: all completions in the order of the paths, sorted, then the slice
--   x    wrong on purpose: the rows of the request with the ends of the paths at their positions
--   y    wrong on purpose: a page of the paths, sorted afterwards
-- the offset, the length, fuel, how many keys are requested, the keys, how many are decided,
-- each with its key and 0 or 1, and the tree in prefix form: 0 and a number for an answer, 1
-- for a failure, and 2, a key and the two sides for a draw. A row is its bits, how its path
-- ends, and its route as lengths of keys with a bit. A semicolon follows each row.
module CA24L.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice)
open import CA14C.Program using (Keys ; Bits)
open import CA12D.Program using (lines)
open import CA19B.Plan using (Route)
open import CA20C.Ends using (End ; Kind ; won ; lost ; halted)
open import CA21G.Position using (Place ; ranked ; selected)
open import CA24L.Slice using (take ; slice ; table)
open import CA24L.Exact using (drop)
open import CA24L.Controls using (path-table ; sorted ; by-position ; sorted-page)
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

  whole : (k n f m : Nat) → List Nat → Maybe Request
  whole k n f m ns with wanted m ns
  ... | nothing             = nothing
  ... | just (_ , [])       = nothing
  ... | just (ks , p ∷ r) with decisions p r
  ...   | nothing         = nothing
  ...   | just (δ , r′) with parsed (suc (length r′)) r′
    where
    length : List Nat → Nat
    length []       = 0
    length (_ ∷ ns) = suc (length ns)
  ...     | just (t , []) = just (request k n f m ks δ t)
  ...     | _             = nothing

  read : List Nat → Maybe Request
  read (k ∷ n ∷ f ∷ m ∷ ns) = whole k n f m ns
  read _                = nothing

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

rows-shown : (m : Nat) → (Place m Nat → String) → List (Place m Nat) → String
rows-shown m more []       = "\n"
rows-shown m more (p ∷ ps) = bits m (fst p) & " " & path-shown (snd p) & more p & ";" & rows-shown m more ps

-- CA21G's way back
rank-shown : (m : Nat) → Keys m → Nat → Decisions → Tree Nat → Place m Nat → String
rank-shown m ws f δ t (ρ , _) = at (ranked m ws f δ t ρ)
  where
  found : Nat → Maybe (Place m Nat) → String
  found r nothing        = " none"
  found r (just (σ , e)) = " @" & primShowNat r & " " & bits m σ & " " & path-shown e
  at : Maybe Nat → String
  at nothing  = " none"
  at (just r) = found r (selected m ws f δ t r)

served : Char → Request → String
served 'p' (request k n f m ws δ t) = rows-shown m (λ _ → "") (slice m ws f δ t k n)
served 'c' (request k n f m ws δ t) = rows-shown m (rank-shown m ws f δ t) (slice m ws f δ t k n)
served 't' (request k n f m ws δ t) = rows-shown m (λ _ → "") (take n (drop k (table m ws f δ t)))
served 'b' (request k n f m ws δ t) = rows-shown m (λ _ → "") (take n (drop k (sorted m fst (path-table m ws f δ t))))
served 'x' (request k n f m ws δ t) = rows-shown m (λ _ → "") (by-position m ws f δ t k n)
served 'y' (request k n f m ws δ t) = rows-shown m (λ _ → "") (sorted-page m ws f δ t k n)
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
