{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29C, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   r    at most q answers by the reader with the index, each with the bits of its route and its row
--   o    the same with CA19B's conditions
--   l    the same by CA23G's landed reader
--   x    wrong on purpose: the reader with conditions that leave the decisions out
--   e    the status
--   n    for each block that can be entered: the steps along bits of names, by the list and by the index
--   b    the same for the blocks that the reader gets to, for the q answers
--   c    names alone: how many conditions the entered blocks have, by the index
--   d    the same by CA19B's list
--   v    names and positions: the sum of the places in these conditions, by the index
--   w    the same by CA19B's list
--   p    positions alone: that sum if each place is bound to the first one and no name is looked at
--   k    the names alone, unread by either way: the bits of all of them together
-- The numbers: q, the fuel, how many keys are decided, each with its name and 0 or 1, and the plan
-- as in CA23F's program. Names are read in binary, as in CA27D's.
module CA29C.Program where

open import Kics.Base
open import Kics.Runtime using (Decisions ; Status ; exhausted ; cut)
open import CA11C.Size using () renaming (length to long)
open import CA12D.Program using (lines)
open import CA14C.Program using (Keys ; Bits ; Guards ; Atom ; Term ; Var ; var ; bit ; _≐_ ; _≠_)
open import CA15C.Finite using (size)
open import CA19B.Plan
open import CA19B.Told using (told)
open import CA23F.Program using (Reader ; one ; several ; guard ; numbers ; _>>=_)
open import CA23G.Reader using (read ; ends)
open import CA27D.Cost using (total ; each-key)
open import CA27D.Index using (indexed)
open import CA27D.Program using (name ; word ; decision ; row-shown)
open import CA29C.Cost using (listing ; indexing)
open import CA29C.Reader
open import CA29C.Whole using (bill)
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

-- The first argument bounds the depth, the second one is the route so far.
plan : Nat → String → Reader (Plan String)
plan (suc d) π (0 ∷ n ∷ ns) = word n ns >>= λ (ks , ns) → one ns >>= λ (k , ns) → several (guard n) k ns >>= λ (gs , ns) → just (block n ks gs (λ ρ → π & ":" & row-shown n ρ) , ns)
plan (suc d) π (1 ∷ i ∷ ns) = plan d (π & "0") ns >>= λ (p , ns) → plan d (π & "1") ns >>= λ (q , ns) → just (split (name i i) p q , ns)
plan _       _ _            = nothing

record Request : Set where
  constructor request
  field
    most  : Nat
    fuel  : Nat
    given : Decisions
    asks  : Plan String

whole : List Nat → Maybe Request
whole ns = one ns >>= λ (q , ns) → one ns >>= λ (f , ns) → one ns >>= λ (k , ns) → several decision k ns >>= λ (δ , ns) → plan (size ns) "" ns >>= λ (p , ns) → done ns (request q f δ p)
  where
  done : List Nat → Request → Maybe Request
  done []      r = just r
  done (_ ∷ _) r = nothing

------------------------------------------------------------------------
-- Conditions and places

place : (n : Nat) → Var n → Nat
place (suc n) (inl _) = 0
place (suc n) (inr x) = suc (place n x)

place-in : (n : Nat) → Term n → Nat
place-in n (var x) = place n x
place-in n (bit _) = 0

places : (n : Nat) → Guards n → Nat
places n []             = 0
places n ((s ≐ t) ∷ gs) = place-in n s + place-in n t + places n gs
places n ((s ≠ t) ∷ gs) = place-in n s + place-in n t + places n gs

to-first-place : Telling
to-first-place zero    δ _  = []
to-first-place (suc n) δ ks = go n (λ x → inr x)
  where
  go : (m : Nat) → (Var m → Var (suc n)) → Guards (suc n)
  go zero    to = []
  go (suc m) to = (var (inl tt) ≐ var (to (inl tt))) ∷ go m (λ x → to (inr x))

forgetful : Telling
forgetful n δ ks = indexed n [] ks

------------------------------------------------------------------------
-- What is printed

all-of : List String → String
all-of []       = "\n"
all-of (s ∷ ss) = s & all-of ss

status-shown : Status → String
status-shown exhausted = "exhausted\n"
status-shown cut       = "cut\n"

steps : Branch String → Entry → String
steps β nothing        = "- "
steps β (just (t , ε)) = primShowNat (listing (width β) ε (keys β)) & "/" & primShowNat (indexing (width β) ε (keys β)) & " "

each : (Branch String → Entry → String) → Decisions → List (Branch String) → String
each h δ []       = "\n"
each h δ (β ∷ βs) = h β (enter δ (route β)) & each h δ βs

summed : ((n : Nat) → Decisions → Keys n → Nat) → Decisions → Plan String → String
summed h δ p = primShowNat (go (branches p)) & "\n"
  where
  of-block : Branch String → Entry → Nat
  of-block β nothing        = 0
  of-block β (just (t , ε)) = h (width β) ε (keys β)
  go : List (Branch String) → Nat
  go []       = 0
  go (β ∷ βs) = of-block β (enter δ (route β)) + go βs

served : Char → Request → String
served 'r' (request q f δ p) = all-of (read-by indexed f δ p q)
served 'o' (request q f δ p) = all-of (read-by told f δ p q)
served 'l' (request q f δ p) = all-of (read f δ p q)
served 'x' (request q f δ p) = all-of (read-by forgetful f δ p q)
served 'e' (request q f δ p) = status-shown (ends f δ p)
served 'n' (request q f δ p) = each steps δ (branches p)
served 'b' (request q f δ p) = primShowNat (bill told listing f δ (branches p) q) & "/" & primShowNat (bill indexed indexing f δ (branches p) q) & "\n"
served 'c' (request q f δ p) = summed (λ n ε ks → size (indexed n ε ks)) δ p
served 'd' (request q f δ p) = summed (λ n ε ks → size (told n ε ks)) δ p
served 'v' (request q f δ p) = summed (λ n ε ks → places n (indexed n ε ks)) δ p
served 'w' (request q f δ p) = summed (λ n ε ks → places n (told n ε ks)) δ p
served 'p' (request q f δ p) = summed (λ n ε ks → places n (to-first-place n ε ks)) δ p
served 'k' (request q f δ p) = summed (λ n ε ks → total long (each-key n ks)) δ p
served _   _                 = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = answer (numbers (suc (size cs)) cs >>= whole)
  where
  answer : Maybe Request → String
  answer (just r) = served e r
  answer nothing  = "not a request\n"

program : String → String
program input = go (lines (primStringToList input))
  where
  go : List (List Char) → String
  go []       = ""
  go (l ∷ ls) = line l & go ls
