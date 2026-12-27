{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27E, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   n    the two exponents: of the number of tuples, and of the number of rows for each tuple
--   l    the rows of the tuple by its extensions, in their order
--   t    whether a row shows the tuple, by one extension
--   e    one extension, with the hidden bits false and true in turns
--   k    how many extensions, all made
--   b    the number of rows of the tuple, by going through all rows of the store
--   i    how many satisfying rows there are, and how many don't come back from their tuple and their hidden bits
--   x    wrong on purpose: as l, without asking whether a coordinate is negated
-- The numbers: how many names, how many conditions, each with a kind and two numbers (0: the name
-- is this bit, 1: two names are equal, 2: they differ), how many coordinates, and for each its name
-- and the tuple's bit. The names are counted from the newest, which is 0, and rows are printed so.
module CA27E.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Brute using (brute ; same)
open import CA13H.Enumerate using (listed)
open import CA13H.Language using (Val ; Var ; Problem ; Atom ; _is_ ; _≐_ ; _≢_)
open import CA13H.Store using (Form ; Store ; solve)
open import CA15C.Finite using (size)
open import CA15D.Rows using (Row ; read)
open import CA21J.Tuples using (Selection ; picked)
open import CA24K.Classes using (as-row ; free-classes)
open import CA23F.Program using (Reader ; one ; several ; numbers ; truth ; _>>=_)
open import CA27E.Extend
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

record Request : Set where
  constructor request
  field
    names   : Nat
    holds   : Problem names
    width   : Nat
    shows   : Selection names width
    tuple   : Val width

position : (w : Nat) → Nat → Maybe (Var w)
position zero    _       = nothing
position (suc w) zero    = just (inl tt)
position (suc w) (suc k) = position w k >>= λ x → just (inr x)

atom : (w : Nat) → Reader (Atom w)
atom w (0 ∷ x ∷ b ∷ ns) = position w x >>= λ x → just ((x is truth b) , ns)
atom w (1 ∷ x ∷ y ∷ ns) = position w x >>= λ x → position w y >>= λ y → just ((x ≐ y) , ns)
atom w (2 ∷ x ∷ y ∷ ns) = position w x >>= λ x → position w y >>= λ y → just ((x ≢ y) , ns)
atom w _                = nothing

coordinates : (w j : Nat) → Reader (Selection w j × Val j)
coordinates w zero    ns = just ((tt , tt) , ns)
coordinates w (suc j) ns = coordinates w j ns >>= λ { ((s , v) , ns) → one ns >>= λ (x , ns) → position w x >>= λ x → one ns >>= λ (b , ns) → just (((s , x) , (v , truth b)) , ns) }

whole : List Nat → Maybe Request
whole ns = one ns >>= λ (w , ns) → one ns >>= λ (k , ns) → several (atom w) k ns >>= λ (ds , ns) → one ns >>= λ (j , ns) →
  coordinates w j ns >>= λ { ((s , v) , ns) → done ns (request w ds j s v) }
  where
  done : List Nat → Request → Maybe Request
  done []      r = just r
  done (_ ∷ _) r = nothing

row-shown : (w : Nat) → Val w → String
row-shown zero    _       = " "
row-shown (suc w) (ρ , b) = digit b & row-shown w ρ
  where
  digit : Bool → String
  digit true  = "1"
  digit false = "0"

rows-shown : (w : Nat) → List (Val w) → String
rows-shown w []       = "\n"
rows-shown w (ρ ∷ ρs) = row-shown w ρ & rows-shown w ρs

same-tuple : (j : Nat) → Val j → Val j → Bool
same-tuple zero    _       _       = true
same-tuple (suc j) (u , x) (v , y) = same x y && same-tuple j u v

in-turns : (n : Nat) → Bool → Val n
in-turns zero    b = tt
in-turns (suc n) b = in-turns n (same b false) , b

exponent : Maybe Nat → String
exponent nothing  = "none"
exponent (just n) = primShowNat n

matching : (w j : Nat) → Selection w j → Val j → List (Val w) → Nat → Nat
matching w j s v []       n = n
matching w j s v (ρ ∷ ρs) n = matching w j s v ρs (count (same-tuple j v (picked w j s ρ)) n)
  where
  count : Bool → Nat → Nat
  count true  n = suc n
  count false n = n

round-trips : (w j : Nat) (σ : Store w) (r : Row w j) → List (Val w) → Nat → Nat → String
round-trips w j σ r []       n bad = primShowNat n & " " & primShowNat bad & "\n"
round-trips w j σ r (ρ ∷ ρs) n bad = round-trips w j σ r ρs (suc n) (unless (same-tuple w ρ (extension w j σ r (read w j r ρ) (choices w j σ r ρ))) bad)
  where
  unless : Bool → Nat → Nat
  unless true  n = n
  unless false n = suc n

-- Forgets the sign of each selected form.
unsigned : (w j : Nat) → Store w → Store w
unsigned zero    j σ                    = tt
unsigned (suc w) j (σ , nothing)        = unsigned w j σ , nothing
unsigned (suc w) j (σ , just (p , nothing)) = unsigned w j σ , just (p , nothing)
unsigned (suc w) j (σ , just (p , just x))  = unsigned w j σ , just (false , just x)

-- All rows made to the last bit, and counted
made : (w : Nat) → List (Val w) → Nat → Nat
made w []       n = n
made w (ρ ∷ ρs) n = made w ρs (bits w ρ n)
  where
  bits : (w : Nat) → Val w → Nat → Nat
  bits zero    _       n = suc n
  bits (suc w) (ρ , true)  n = bits w ρ n
  bits (suc w) (ρ , false) n = bits w ρ n

by-store : (w j : Nat) → Maybe (Store w) → ((σ : Store w) → String) → String
by-store w j nothing  f = "no row\n"
by-store w j (just σ) f = f σ

served : Char → Request → String
served 'n' (request w ds j s v) = exponent (free-classes w j s ds) & " " & exponent (hidden-classes w j s ds) & "\n"
served 'l' (request w ds j s v) = by-store w j (solve w ds) λ σ → rows-shown w (extensions w j σ (as-row w j s) v)
served 'x' (request w ds j s v) = by-store w j (solve w ds) λ σ → rows-shown w (extensions w j (unsigned w j σ) (as-row w j s) v)
served 't' (request w ds j s v) = by-store w j (solve w ds) λ σ → yes-no (same-tuple j v (picked w j s (extension w j σ (as-row w j s) v (in-turns _ false))))
  where
  yes-no : Bool → String
  yes-no true  = "yes\n"
  yes-no false = "no\n"
served 'e' (request w ds j s v) = by-store w j (solve w ds) λ σ → row-shown w (extension w j σ (as-row w j s) v (in-turns _ false)) & "\n"
served 'k' (request w ds j s v) = by-store w j (solve w ds) λ σ → primShowNat (made w (extensions w j σ (as-row w j s) v) 0) & "\n"
served 'b' (request w ds j s v) = by-store w j (solve w ds) λ σ → primShowNat (matching w j s v (listed w σ) 0) & "\n"
served 'i' (request w ds j s v) = by-store w j (solve w ds) λ σ → round-trips w j σ (as-row w j s) (brute w ds) 0 0
served _   _                    = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = answer (numbers (suc (length cs)) cs >>= whole)
  where
  length : List Char → Nat
  length []       = 0
  length (_ ∷ cs) = suc (length cs)
  answer : Maybe Request → String
  answer (just r) = served e r
  answer nothing  = "not a request\n"

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
