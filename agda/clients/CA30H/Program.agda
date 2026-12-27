{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30H, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   b    rows with their routes, for all numbers together
--   r    the same by CA29G, one number after the other. The blocks are solved once.
--   p    the rows without routes, for all numbers together
--   c    the same by CA27P, one number after the other
--   x    wrong on purpose: `b`, with each row taken as decided before the search
-- how many numbers, the numbers, the fuel, how many keys are requested, the keys, how many are
-- decided, each with its key and 0 or 1, and the plan: 1, a key and the two sides for a split, or
-- 0, a number, how many keys the block draws, the keys, how many guards it has, and each guard as
-- 0 for = or 1 for ≠ and two terms. A term is 0 or 1 for a bit, or 2 and more for a position of
-- the block, from 2 on. A row is its bits, its route, its block's number and the drawn bits. A
-- semicolon follows each row, and a number without a row gives a dash.
module CA30H.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Decisions ; sameID)
open import CA12D.Program using (lines)
open import CA14C.Program using (Keys ; Bits ; Var ; Term ; Atom ; bit ; var ; _≐_ ; _≠_ ; Guards ; map)
open import CA19B.Plan using (Plan ; block ; split ; tree ; Route)
open import CA20C.Ends using (End)
open import CA22G.Exact using (mapped)
open import CA25F.Select using (Won)
open import CA26F.Program using (_&_ ; numbers ; bits) renaming (key to key-at)
open import CA27P.Blocks using (chosen ; result-of)
open import CA27P.Merge using (Solved ; Weighed)
open import CA29G.Route using (with-end ; solved ; routed)
open import CA30H.Batch
open import CA30H.Controls using (preset)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

record Request : Set where
  constructor request
  field
    wanted : List Nat
    fuel   : Nat
    width  : Nat
    keys   : Keys width
    given  : Decisions
    plan   : Plan String

private
  infixl 4 _then_
  _then_ : {A B : Set} → Maybe (A × List Nat) → (A → List Nat → Maybe B) → Maybe B
  nothing       then f = nothing
  just (x , ns) then f = f x ns

  key-word : (m : Nat) → List Nat → Maybe (Keys m × List Nat)
  key-word zero    ns       = just (tt , ns)
  key-word (suc m) []       = nothing
  key-word (suc m) (n ∷ ns) = key-word m ns then λ ks r → just ((key-at n , ks) , r)

  a-bit : Nat → Maybe Bool
  a-bit 0 = just false
  a-bit 1 = just true
  a-bit _ = nothing

  decisions : Nat → List Nat → Maybe (Decisions × List Nat)
  decisions zero    ns           = just ([] , ns)
  decisions (suc p) (n ∷ b ∷ ns) with a-bit b
  ... | nothing = nothing
  ... | just c  = decisions p ns then λ δ r → just ((key-at n , c) ∷ δ , r)
  decisions (suc p) _            = nothing

  position : (n : Nat) → Nat → Maybe (Var n)
  position zero    _       = nothing
  position (suc n) zero    = just (inl tt)
  position (suc n) (suc x) with position n x
  ... | nothing = nothing
  ... | just y  = just (inr y)

  term : (n : Nat) → List Nat → Maybe (Term n × List Nat)
  term n []             = nothing
  term n (0 ∷ ns)       = just (bit false , ns)
  term n (1 ∷ ns)       = just (bit true , ns)
  term n (suc (suc x) ∷ ns) with position n x
  ... | nothing = nothing
  ... | just y  = just (var y , ns)

  relation : {n : Nat} → Nat → Maybe (Term n → Term n → Atom n)
  relation 0 = just _≐_
  relation 1 = just _≠_
  relation _ = nothing

  conditions : (n g : Nat) → List Nat → Maybe (Guards n × List Nat)
  conditions n zero    ns       = just ([] , ns)
  conditions n (suc g) []       = nothing
  conditions n (suc g) (r ∷ ns) with relation {n} r
  ... | nothing = nothing
  ... | just R  = term n ns then λ s ns → term n ns then λ t ns → conditions n g ns then λ gs ns → just (R s t ∷ gs , ns)

  a-number : List Nat → Maybe (Nat × List Nat)
  a-number []       = nothing
  a-number (n ∷ ns) = just (n , ns)

  some-numbers : Nat → List Nat → Maybe (List Nat × List Nat)
  some-numbers zero    ns = just ([] , ns)
  some-numbers (suc k) ns = a-number ns then λ n ns → some-numbers k ns then λ ks r → just (n ∷ ks , r)

  -- The first argument bounds the depth.
  a-plan : Nat → List Nat → Maybe (Plan String × List Nat)
  a-plan (suc d) (0 ∷ v ∷ ns) = a-number ns then λ n ns → key-word n ns then λ ks ns → a-number ns then λ g ns → conditions n g ns then λ gs ns →
    just (block n ks gs (λ β → primShowNat v & ":" & bits n β) , ns)
  a-plan (suc d) (1 ∷ i ∷ ns) = a-plan d ns then λ p ns → a-plan d ns then λ q ns → just (split (key-at i) p q , ns)
  a-plan _       _            = nothing

  finished : Request → List Nat → Maybe Request
  finished q []      = just q
  finished q (_ ∷ _) = nothing

  length : List Nat → Nat
  length []       = 0
  length (_ ∷ ns) = suc (length ns)

  read : List Nat → Maybe Request
  read ns = a-number ns then λ a ns → some-numbers a ns then λ ks ns → a-number ns then λ f ns → a-number ns then λ m ns → key-word m ns then λ ws ns →
    a-number ns then λ p ns → decisions p ns then λ δ ns → a-plan (length ns) ns then λ p ns → finished (request ks f m ws δ p) ns

all-shown : {A : Set} → (A → String) → List (Maybe A) → String
all-shown show []             = "\n"
all-shown show (nothing ∷ rs) = "-;" & all-shown show rs
all-shown show (just r ∷ rs)  = show r & ";" & all-shown show rs

-- The keys of the request are numbers, so a route is shown by the place of each key among the
-- requested and decided ones, from 0 on.
place : List ID → ID → Nat
place []       i = 0
place (j ∷ js) i = if-same (sameID j i)
  where
  if-same : Bool → Nat
  if-same true  = 0
  if-same false = suc (place js i)

route-shown : List ID → Route → String
route-shown js []            = " "
route-shown js ((i , b) ∷ r) = primShowNat (place js i) & (if b) & route-shown js r
  where
  if : Bool → String
  if true  = "+"
  if false = "-"

shown : {m : Nat} → List ID → Won m String → String
shown {m} js (ρ , r , v) = bits m ρ & " " & route-shown js r & v

shown-bare : {m : Nat} → Bits m × String → String
shown-bare {m} (ρ , v) = bits m ρ & " " & v

key-list : (m : Nat) → Keys m → List ID
key-list zero    _        = []
key-list (suc m) (i , is) = i ∷ key-list m is

module _ (m : Nat) (ws : Keys m) (δ : Decisions) (f : Nat) (p : Plan String) where

  private
    js = key-list m ws ++ map fst δ

    Blocks : Set
    Blocks = List (Solved m (Weighed (Bits m → String)))

  together one-by-one rows-together rows-one-by-one wrongly : Blocks → List Nat → String
  together bs ks        = all-shown (shown js) (routed-all m ws δ f p bs ks)
  one-by-one bs ks      = all-shown (shown js) (map (routed m ws δ f p bs) ks)
  rows-together bs ks   = all-shown shown-bare (map (mapped (result-of m ws δ)) (listed ks (rows-of m bs ks)))
  rows-one-by-one bs ks = all-shown shown-bare (map (λ k → mapped (result-of m ws δ) (chosen m bs k)) ks)
  wrongly bs ks         = go (listed ks (rows-of m bs ks))
    where
    go : List (Maybe (Bits m × (Bits m → String))) → String
    go rs = all-shown (shown js) (listed rs (divided (found m ws δ f p) nobody (λ ρs → finish (with-end m ws δ f p) ρs (preset m ws δ f p ρs)) rs))

served : Char → Request → String
served 'b' (request ks f m ws δ p) = together m ws δ f p (solved m ws δ f p) ks
served 'r' (request ks f m ws δ p) = one-by-one m ws δ f p (solved m ws δ f p) ks
served 'p' (request ks f m ws δ p) = rows-together m ws δ f p (solved m ws δ f p) ks
served 'c' (request ks f m ws δ p) = rows-one-by-one m ws δ f p (solved m ws δ f p) ks
served 'x' (request ks f m ws δ p) = wrongly m ws δ f p (solved m ws δ f p) ks
served _   _                       = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) with numbers (suc (size cs)) cs
  where
  size : List Char → Nat
  size []       = 0
  size (_ ∷ cs) = suc (size cs)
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
