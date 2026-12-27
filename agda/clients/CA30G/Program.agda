{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30G, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   w    the weight of the tuple by the first signed names and their pairs
--   c    the same by the second signed names, with the pairs turned from the first ones
--   l    the sum of what the first names mean, over the tuple's extensions
--   a    the weight of all rows, without any turn
--   x    wrong on purpose: as w, without any turn. If all names are free and not negated, this is CA29F alone
-- The numbers: how many free classes, for each of them 1 or 0 for negated or not, a name and its
-- weights for false and true, then for each a second sign and name, and then a request as
-- CA27E.Program reads it. The names are counted from the newest, which is 0, and the classes by
-- their oldest names, the newest first.
module CA30G.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Brute using (every)
open import CA13H.Language using (Val)
open import CA13H.Store using (Store ; solve)
open import CA14C.Project using (size)
open import CA18H.Lists using (total)
open import CA23F.Program using (Reader ; one ; several ; numbers ; truth ; _>>=_)
open import CA24K.Classes using (as-row)
open import CA27E.Extend using (extension ; hidden)
open import CA27E.Program using (Request ; request ; position) renaming (whole to CA27E-request)
open import CA29F.Weights using (Pair ; fibre ; whole)
open import CA30G.Represent
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

signed : Reader (Bool × Nat)
signed ns = one ns >>= λ (t , ns) → one ns >>= λ (x , ns) → just ((truth t , x) , ns)

with-pair : Reader ((Bool × Nat) × Pair)
with-pair ns = signed ns >>= λ (r , ns) → one ns >>= λ (p , ns) → one ns >>= λ (q , ns) → just ((r , (p , q)) , ns)

-- As many as there are classes, or nothing
names-in : (w n : Nat) → List (Bool × Nat) → Maybe (Names w n)
names-in w zero    []             = just tt
names-in w zero    (_ ∷ _)        = nothing
names-in w (suc n) []             = nothing
names-in w (suc n) ((t , x) ∷ rs) = names-in w n rs >>= λ R → position w x >>= λ x → just (R , (t , x))

pairs-in : (n : Nat) → List Pair → Maybe (Pairs n)
pairs-in zero    []       = just tt
pairs-in zero    (_ ∷ _)  = nothing
pairs-in (suc n) []       = nothing
pairs-in (suc n) (p ∷ ps) = pairs-in n ps >>= λ P → just (P , p)

firsts : {A B : Set} → List (A × B) → List A
firsts []             = []
firsts ((a , _) ∷ xs) = a ∷ firsts xs

seconds : {A B : Set} → List (A × B) → List B
seconds []             = []
seconds ((_ , b) ∷ xs) = b ∷ seconds xs

number : Nat → String
number n = primShowNat n & "\n"

maybe-number : Maybe Nat → String
maybe-number nothing  = "another class\n"
maybe-number (just n) = number n

record Asked : Set where
  constructor asked
  field
    first  : List ((Bool × Nat) × Pair)
    second : List (Bool × Nat)
    about  : Request

asked-in : List Nat → Maybe Asked
asked-in ns = one ns >>= λ (n , ns) → several with-pair n ns >>= λ (first , ns) → several signed n ns >>= λ (second , ns) → CA27E-request ns >>= λ r → just (asked first second r)

served : Char → Asked → String
served e (asked first second (request w ds j s v)) = by (solve w ds)
  where
  answer : Char → (σ : Store w) → Names w (free w σ) → Names w (free w σ) → Pairs (free w σ) → String
  answer 'w' σ R R′ P = maybe-number (fibre-by w j σ (as-row w j s) R P v)
  answer 'c' σ R R′ P = maybe-number (signs-of w σ R >>= λ S → signs-of w σ R′ >>= λ S′ → fibre-by w j σ (as-row w j s) R′ (oriented (free w σ) (between (free w σ) S S′) P) v)
  answer 'l' σ R R′ P = number (total (λ c → by-names w (free w σ) R P (extension w j σ (as-row w j s) v c)) (every (hidden w j σ (as-row w j s))))
  answer 'a' σ R R′ P = number (whole w σ (placed w σ P))
  answer 'x' σ R R′ P = number (fibre w j σ (as-row w j s) (placed w σ P) v)
  answer _   σ R R′ P = "not a request\n"
  shown : Maybe String → String
  shown (just t) = t
  shown nothing  = "not a request\n"
  by : Maybe (Store w) → String
  by nothing  = "no row\n"
  by (just σ) = shown (names-in w (free w σ) (firsts first) >>= λ R → names-in w (free w σ) second >>= λ R′ → pairs-in (free w σ) (seconds first) >>= λ P → just (answer e σ R R′ P))

line : List Char → String
line []       = ""
line (e ∷ cs) = answer (numbers (suc (size cs)) cs >>= asked-in)
  where
  answer : Maybe Asked → String
  answer (just r) = served e r
  answer nothing  = "not a request\n"

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
