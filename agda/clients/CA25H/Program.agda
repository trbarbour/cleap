{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25H, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   u    a page that is opened once and then brought up to date step by step, by
--        `CA25H.Follow.opened` and `refreshed`
--   r    the control: CA24L's slice, made again from its start for each step
--   p    CA23H's page of the paths at the same positions, made again for each step
--   x    wrong on purpose: a halted row starts again with the new units only
--   y    wrong on purpose: only the new part of a route is shown
-- the offset, the length, fuel at first, the fuel of a step, the number of steps, how many
-- keys are requested, the keys, how many are decided, each with its key and 0 or 1, and the
-- tree in prefix form: 0 and a number for an answer, 1 for a failure, and 2, a key and the
-- two sides for a draw. The page is printed at first and after each step, with a bar behind
-- it. A row is its bits, how its path ends, and its route as lengths of keys with a bit. A
-- semicolon follows each row.
module CA25H.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice)
open import CA14C.Program using (Keys ; Bits)
open import CA12D.Program using (lines)
open import CA19B.Plan using (Route)
open import CA20C.Ends using (End ; Kind ; won ; lost ; halted)
open import CA21G.Position using (Place)
open import CA23H.Page using (page)
open import CA24L.Slice using (slice)
open import CA25H.Controls using (started-again ; new-part)
open import CA25H.Follow using (Saved ; opened ; refreshed ; seen)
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
    steps : Nat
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

  whole : (k n f g c m : Nat) → List Nat → Maybe Request
  whole k n f g c m ns with wanted m ns
  ... | nothing             = nothing
  ... | just (_ , [])       = nothing
  ... | just (ks , p ∷ r) with decisions p r
  ...   | nothing         = nothing
  ...   | just (δ , r′) with parsed (suc (length r′)) r′
    where
    length : List Nat → Nat
    length []       = 0
    length (_ ∷ ns) = suc (length ns)
  ...     | just (t , []) = just (request k n f g c m ks δ t)
  ...     | _             = nothing

  read : List Nat → Maybe Request
  read (k ∷ n ∷ f ∷ g ∷ c ∷ m ∷ ns) = whole k n f g c m ns
  read _                            = nothing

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

rows-shown : (m : Nat) → List (Place m Nat) → String
rows-shown m []       = "|"
rows-shown m (p ∷ ps) = bits m (fst p) & " " & path-shown (snd p) & ";" & rows-shown m ps

-- One page, brought up to date `c` times by `go-on`
kept : (m : Nat) → (List (Saved m Nat) → List (Saved m Nat)) → (c : Nat) → List (Saved m Nat) → String
kept m go-on zero    ps = rows-shown m (seen ps) & "\n"
kept m go-on (suc c) ps = rows-shown m (seen ps) & kept m go-on c (go-on ps)

-- A new page at each amount of fuel
anew : (m : Nat) → (Nat → List (Place m Nat)) → (g c f : Nat) → String
anew m make g zero    f = rows-shown m (make f) & "\n"
anew m make g (suc c) f = rows-shown m (make f) & anew m make g c (f + g)

served : Char → Request → String
served 'u' (request k n f g c m ws δ t) = kept m (refreshed m ws δ g) c (opened m ws f δ t k n)
served 'r' (request k n f g c m ws δ t) = anew m (λ f → slice m ws f δ t k n) g c f
served 'p' (request k n f g c m ws δ t) = anew m (λ f → page m ws f δ t k n) g c f
served 'x' (request k n f g c m ws δ t) = kept m (started-again m ws δ t g) c (opened m ws f δ t k n)
served 'y' (request k n f g c m ws δ t) = kept m (new-part m ws δ g) c (opened m ws f δ t k n)
served _   _                            = "not a request\n"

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
