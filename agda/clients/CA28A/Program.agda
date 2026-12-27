{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28A, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   r    at most q answers by the ordered reader, each with the bits of its route and its row
--   e    the status
--   p    for each block: its price, or `-` if its route is against an earlier decision
--   n    for each block that can be entered: the number of conditions about keys
-- The numbers: q, the fuel, how many keys are decided, each with its key and 0 or 1, and the plan
-- as in CA23F's program. `ca28a/run.py` also builds this with the conditions before.
module CA28A.Program where

open import Kics.Base
open import Kics.Runtime using (Decisions ; Status ; exhausted ; cut)
open import CA12D.Program using (lines)
open import CA14C.Program using (Keys ; Bits ; Guards)
open import CA15C.Finite using (size)
open import CA18D.Word using (need)
open import CA19B.Plan
open import CA19B.Told using (told)
open import CA23F.Program using (Reader ; one ; key ; word ; several ; decision ; guard ; numbers ; _>>=_)
open import CA23G.Reader using (read ; ends)
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

digit : Bool → String
digit true  = "1"
digit false = "0"

row-shown : (n : Nat) → Bits n → String
row-shown zero    _       = " "
row-shown (suc n) (b , ρ) = digit b & row-shown n ρ

-- The first argument bounds the depth, the second one is the route so far.
plan : Nat → String → Reader (Plan String)
plan (suc d) π (0 ∷ n ∷ ns) = word n ns >>= λ (ks , ns) → one ns >>= λ (k , ns) → several (guard n) k ns >>= λ (gs , ns) → just (block n ks gs (λ ρ → π & ":" & row-shown n ρ) , ns)
plan (suc d) π (1 ∷ i ∷ ns) = plan d (π & "0") ns >>= λ (p , ns) → plan d (π & "1") ns >>= λ (q , ns) → just (split (key i) p q , ns)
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

all-of : List String → String
all-of []       = "\n"
all-of (s ∷ ss) = s & all-of ss

status-shown : Status → String
status-shown exhausted = "exhausted\n"
status-shown cut       = "cut\n"

price told-to : Branch String → Entry → String
price β nothing        = "- "
price β (just (t , ε)) = primShowNat (t + need (width β) ε (keys β)) & " "
told-to β nothing        = "- "
told-to β (just (t , ε)) = primShowNat (size (told (width β) ε (keys β))) & " "

each : (Branch String → Entry → String) → Decisions → List (Branch String) → String
each h δ []       = "\n"
each h δ (β ∷ βs) = h β (enter δ (route β)) & each h δ βs

served : Char → Request → String
served 'r' (request q f δ p) = all-of (read f δ p q)
served 'e' (request q f δ p) = status-shown (ends f δ p)
served 'p' (request q f δ p) = each price δ (branches p)
served 'n' (request q f δ p) = each told-to δ (branches p)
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
