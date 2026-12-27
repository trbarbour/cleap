{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30T, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers. Rows with
-- their routes, for all numbers:
--   s    by the search, or "not covered" if the check doesn't find that the request covers the plan
--   r    one after the other, by the blocks
--   b    all together, by the blocks
--   w    the rule for any request, between r and b
--   v    the rule that also uses the search, with the check
-- And
--   z    what the two rules choose, w first, as one of s, r and b
--   x    wrong on purpose: the search, also where the check fails
--   y    wrong on purpose: numbers that repeat the one before are left out
-- For w, v and z three numbers come first, the limits. Then for all letters: how many numbers, the
-- numbers, the fuel, how many keys are requested, the keys, how many are decided, each with its
-- key and 0 or 1, and the plan: 1, a key and the two sides for a split, or 0, a number, how many
-- keys the block draws, the keys, how many guards it has, and each guard as 0 for = or 1 for ≠ and
-- two terms. A term is 0 or 1 for a bit, or 2 and more for a position of the block, from 2 on. A
-- row is its bits, its route, its block's number and the drawn bits. A semicolon follows each row,
-- and a number without a row gives a dash.
module CA30T.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Decisions ; sameID)
open import CA12D.Program using (lines)
open import CA14C.Program using (Keys ; Bits ; Var ; Term ; Atom ; bit ; var ; _≐_ ; _≠_ ; Guards ; map)
open import CA19B.Plan using (Plan ; block ; split ; tree ; Route)
open import CA20C.Ends using (ends)
open import CA20C.Partition using (covers)
open import CA22G.Exact using (mapped)
open import CA22H.Index using (start)
open import CA25F.Select using (Won)
open import CA26F.Program using (_&_ ; numbers ; bits) renaming (key to key-at)
open import CA27P.Blocks using (how-many)
open import CA29G.Route using (solved)
open import CA30T.Controls using (unchecked ; merged)
open import CA30T.Switch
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

key-list : (m : Nat) → Keys m → List ID
key-list zero    _        = []
key-list (suc m) (i , is) = i ∷ key-list m is

letter : {C : Set} → Way C → String
letter (by-search _) = "s"
letter one-by-one    = "r"
letter together      = "b"

module _ (m : Nat) (ws : Keys m) (δ : Decisions) (f : Nat) (p : Plan String) where

  printed : List (Maybe (Won m String)) → String
  printed = all-shown (shown (key-list m ws ++ map fst δ))

  proof : Maybe (Allowed m ws δ f p)
  proof = mapped (covers m ws δ p) (asks-only m ws δ p)

  if-proved : Maybe (Allowed m ws δ f p) → List Nat → String
  if-proved nothing  ks = "not covered\n"
  if-proved (just c) ks = printed (answers m ws δ f p (by-search c) ks)

  choices-of : Limits → List Nat → String
  choices-of u ks = go (two-way u (how-many m (solved m ws δ f p)) ks)
    where
    go : Way (Allowed m ws δ f p) → String
    go w = letter w & letter (short (at-most (Limits.held u) (ends f δ (tree p))) proof w) & "\n"

plain : Char → Request → Maybe String
plain 's' (request ks f m ws δ p) = just (if-proved m ws δ f p (proof m ws δ f p) ks)
plain 'r' (request ks f m ws δ p) = just (printed m ws δ f p (answers m ws δ f p one-by-one ks))
plain 'b' (request ks f m ws δ p) = just (printed m ws δ f p (answers m ws δ f p together ks))
plain 'x' (request ks f m ws δ p) = just (printed m ws δ f p (unchecked m ws δ f p ks))
plain 'y' (request ks f m ws δ p) = just (printed m ws δ f p (merged m ws δ f p ks))
plain _   _                       = nothing

limited : Char → Limits → Request → Maybe String
limited 'w' u (request ks f m ws δ p) = just (printed m ws δ f p (switched u m ws δ f p ks))
limited 'v' u (request ks f m ws δ p) = just (printed m ws δ f p (checked u m ws δ f p ks))
limited 'z' u (request ks f m ws δ p) = just (choices-of m ws δ f p u ks)
limited _   _ _                       = nothing

-- `w`, `v` and `z` have limits, and the others don't.
served : Char → List Nat → Maybe String
served e ns = go (has-limits e) ns
  where
  has-limits : Char → Bool
  has-limits 'w' = true
  has-limits 'v' = true
  has-limits 'z' = true
  has-limits _   = false
  with-request : (Request → Maybe String) → Maybe Request → Maybe String
  with-request g nothing  = nothing
  with-request g (just q) = g q
  go : Bool → List Nat → Maybe String
  go false ns                   = with-request (plain e) (read ns)
  go true  (a ∷ b ∷ c ∷ ns) = with-request (limited e (limits a b c)) (read ns)
  go true  _                    = nothing

line : List Char → String
line []       = ""
line (e ∷ cs) = answer (numbers (suc (size cs)) cs)
  where
  size : List Char → Nat
  size []       = 0
  size (_ ∷ cs) = suc (size cs)
  said : Maybe String → String
  said nothing  = "not a request\n"
  said (just s) = s
  answer : Maybe (List Nat) → String
  answer nothing   = "not a request\n"
  answer (just ns) = said (served e ns)

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
