{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23F, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   i    the two bounds, the status, and how many questions were asked
--   p    finishing by paths: the winners that CA21E counts at this fuel, and nothing else
--   x    wrong on purpose: one winner more for each stopped prefix
-- the fuel, how many keys are requested, the keys, how many are decided, each with its key and
-- 0 or 1, and the plan in prefix form: 1, a key and the two sides for a split, or 0, how many
-- keys, the keys, how many guards and the guards for a block. A guard is 0 for equal or 1 for
-- different, and two terms: 0 and 1 are bits, and from 2 on they are the block's positions.
module CA23F.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Decisions ; Status ; exhausted ; cut)
open import CA14C.Program using (Keys ; Bits ; Guards ; Atom ; Term ; Var ; var ; bit ; _≐_ ; _≠_ ; map)
open import CA12D.Program using (lines)
open import CA19B.Plan using (Plan ; block ; split ; tree)
open import CA20C.Ends using (Kind ; won ; lost ; halted ; ends)
open import CA20D.Account using (account)
open import CA21E.Fates using (winning ; count)
open import CA23F.Interval
open import Asking using (number ; _&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

private variable
  A B : Set

infixl 1 _>>=_
_>>=_ : Maybe A → (A → Maybe B) → Maybe B
just a  >>= f = f a
nothing >>= f = nothing

-- A reader takes some numbers from the front.
Reader : Set → Set
Reader A = List Nat → Maybe (A × List Nat)

one : Reader Nat
one []       = nothing
one (n ∷ ns) = just (n , ns)

key : Nat → ID
key zero    = []
key (suc n) = true ∷ key n

truth : Nat → Bool
truth zero    = false
truth (suc _) = true

word : (m : Nat) → Reader (Keys m)
word zero    ns = just (tt , ns)
word (suc m) ns = one ns >>= λ (i , ns) → word m ns >>= λ (is , ns) → just ((key i , is) , ns)

several : Reader A → Nat → Reader (List A)
several r zero    ns = just ([] , ns)
several r (suc k) ns = r ns >>= λ (a , ns) → several r k ns >>= λ (as , ns) → just (a ∷ as , ns)

decision : Reader (ID × Bool)
decision ns = one ns >>= λ (i , ns) → one ns >>= λ (b , ns) → just ((key i , truth b) , ns)

position : (n : Nat) → Nat → Maybe (Var n)
position zero    _       = nothing
position (suc n) zero    = just (inl tt)
position (suc n) (suc k) = position n k >>= λ x → just (inr x)

term : (n : Nat) → Reader (Term n)
term n (0 ∷ ns)           = just (bit false , ns)
term n (1 ∷ ns)           = just (bit true , ns)
term n (suc (suc k) ∷ ns) = position n k >>= λ x → just (var x , ns)
term n []                 = nothing

guard : (n : Nat) → Reader (Atom n)
guard n ns = one ns >>= λ (o , ns) → term n ns >>= λ (s , ns) → term n ns >>= λ (t , ns) → just (made (truth o) s t , ns)
  where
  made : Bool → Term n → Term n → Atom n
  made false s t = s ≐ t
  made true  s t = s ≠ t

-- The first argument bounds the depth.
plan : Nat → Reader (Plan Nat)
plan (suc d) (0 ∷ n ∷ ns) = word n ns >>= λ (ks , ns) → one ns >>= λ (k , ns) → several (guard n) k ns >>= λ (gs , ns) → just (block n ks gs (λ _ → 7) , ns)
plan (suc d) (1 ∷ i ∷ ns) = plan d ns >>= λ (p , ns) → plan d ns >>= λ (q , ns) → just (split (key i) p q , ns)
plan _       _            = nothing

record Request : Set where
  constructor request
  field
    fuel  : Nat
    width : Nat
    keys  : Keys width
    given : Decisions
    asks  : Plan Nat

whole : List Nat → Maybe Request
whole ns = one ns >>= λ (f , ns) → one ns >>= λ (m , ns) → word m ns >>= λ (ws , ns) → one ns >>= λ (k , ns) → several decision k ns >>= λ (δ , ns) →
  plan (length ns) ns >>= λ (p , ns) → done ns (request f m ws δ p)
  where
  length : List Nat → Nat
  length []       = 0
  length (_ ∷ ns) = suc (length ns)
  done : List Nat → Request → Maybe Request
  done []      r = just r
  done (_ ∷ _) r = nothing

status-shown : Status → String
status-shown exhausted = "exhausted"
status-shown cut       = "cut"

halts : List (Kind Nat) → Nat
halts []            = 0
halts (halted ∷ ks) = suc (halts ks)
halts (_ ∷ ks)      = halts ks

served : Char → Request → String
served 'i' (request f m ws δ p) = shown (reported m ws f δ p) (asked (account f δ [] p))
  where
  shown : Report → Nat → String
  shown (report (a to b) s) k = primShowNat a & " " & primShowNat b & " " & status-shown s & " " & primShowNat k & "\n"
served 'p' (request f m ws δ p) = primShowNat (winning (count m ws f δ (tree p))) & "\n"
served 'x' (request f m ws δ p) = primShowNat (winning (count m ws f δ (tree p)) + halts (map snd (ends f δ (tree p)))) & "\n"
served _   _                    = "not a request\n"

-- The first argument bounds the length.
numbers : Nat → List Char → Maybe (List Nat)
numbers zero    _          = nothing
numbers (suc k) []         = just []
numbers (suc k) (' ' ∷ cs) = number cs >>= λ (n , rest) → numbers k rest >>= λ ns → just (n ∷ ns)
numbers (suc k) (_ ∷ _)    = nothing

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
