{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28E, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   s    pages one after the other, by the cursor
--   f    the same pages by CA26F's `page`, each row from its number, the block solved once
--   k    the cursor passes all rows of the pages, and only the next one is shown, or `none`
--   o    only the first row, by its number: solving and opening
--   x    wrong on purpose: `s`, where a copied key keeps its bit
--   y    wrong on purpose: `s`, where the first row follows the last one
-- the start, how many pages, their lengths, how many keys are requested, the keys, how many are
-- decided, each with its key and 0 or 1, how many keys the block draws, the keys, how many guards
-- it has, and each guard as 0 for = or 1 for ≠ and two terms. A term is 0 or 1 for a bit, or 2 and
-- more for a position of the block, from 2 on. A row is its bits. A semicolon follows each row,
-- and a stroke each page.
module CA28E.Program where

open import Kics.Base
open import Kics.Runtime using (Decisions)
open import CA12D.Program using (lines)
open import CA13H.Language using (Val)
open import CA13H.Store using (Store)
open import CA14C.Program using (Keys ; Bits ; Var ; Term ; Atom ; bit ; var ; _≐_ ; _≠_ ; Guards)
open import CA15A.Translate using (row)
open import CA26F.Block using (solutions ; page ; row-of ; row-shown)
open import CA26F.Program using (_&_ ; numbers ; bits) renaming (key to key-at)
open import CA28E.Controls using (stale ; round-step)
open import CA28E.Cursor using (Cursor ; open-at ; advance ; pages)
open import CA28E.Exact using (total)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

record Request : Set where
  constructor request
  field
    start  : Nat
    sizes  : List Nat
    width  : Nat
    keys   : Keys width
    given  : Decisions
    size   : Nat
    draws  : Keys size
    guards : Guards size

private
  infixl 4 _then_
  _then_ : {A B : Set} → Maybe (A × List Nat) → (A → List Nat → Maybe B) → Maybe B
  nothing       then f = nothing
  just (x , ns) then f = f x ns

  wanted : (m : Nat) → List Nat → Maybe (Keys m × List Nat)
  wanted zero    ns       = just (tt , ns)
  wanted (suc m) []       = nothing
  wanted (suc m) (n ∷ ns) = wanted m ns then λ ks r → just ((key-at n , ks) , r)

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

  finished : Request → List Nat → Maybe Request
  finished q []      = just q
  finished q (_ ∷ _) = nothing

  lengths : Nat → List Nat → Maybe (List Nat × List Nat)
  lengths zero    ns       = just ([] , ns)
  lengths (suc p) []       = nothing
  lengths (suc p) (n ∷ ns) = lengths p ns then λ as r → just (n ∷ as , r)

  read : List Nat → Maybe Request
  read ns = a-number ns then λ k ns → a-number ns then λ p ns → lengths p ns then λ as ns → a-number ns then λ m ns → wanted m ns then λ ws ns →
    a-number ns then λ p ns → decisions p ns then λ δ ns → a-number ns then λ n ns → wanted n ns then λ ks ns →
    a-number ns then λ g ns → conditions n g ns then λ gs ns → finished (request k as m ws δ n ks gs) ns

one-shown : (m : Nat) → Maybe (Bits m) → String
one-shown m nothing  = "none\n"
one-shown m (just ρ) = bits m ρ & "\n"

page-shown : (m : Nat) → List (Bits m) → String
page-shown m []       = "|"
page-shown m (ρ ∷ ρs) = bits m ρ & ";" & page-shown m ρs

all-shown : (m : Nat) → List (List (Bits m)) → String
all-shown m []       = "\n"
all-shown m (p ∷ ps) = page-shown m p & all-shown m ps

by-number : (m : Nat) → List Nat → Nat → Maybe (Store m) → String
by-number m []       k s = "\n"
by-number m (n ∷ ns) k s = page-shown m (page m s k n) & by-number m ns (k + n) s

passed : (m : Nat) → Store m → Nat → Cursor m → Cursor m
passed m σ zero    c = c
passed m σ (suc n) c = passed m σ n (advance m σ c)

skipping : (m : Nat) → Nat → Nat → Maybe (Store m) → String
skipping m k n nothing  = "none\n"
skipping m k n (just σ) = one-shown m (row-shown m (passed m σ n (open-at m (just σ) k)))

by-step : ((m : Nat) → Store m → Val m → Maybe (Val m)) → (m : Nat) → List Nat → Nat → Maybe (Store m) → String
by-step step m ns k nothing  = all-shown m (pages m nothing ns nothing)
by-step step m ns k (just σ) = go ns (open-at m (just σ) k)
  where
  go    : List Nat → Cursor m → String
  go-in : Nat → List Nat → Cursor m → String
  go []       c = "\n"
  go (n ∷ ns) c = go-in n ns c
  go-in zero    ns c        = "|" & go ns c
  go-in (suc n) ns nothing  = "|" & go ns nothing
  go-in (suc n) ns (just ρ) = bits m (row m ρ) & ";" & go-in n ns (step m σ ρ)

by-cursor : (m : Nat) → List Nat → Nat → Maybe (Store m) → String
by-cursor m as k s = all-shown m (pages m s as (open-at m s k))

served : Char → Request → String
served 's' (request k as m ws δ n ks gs) = by-cursor m as k (solutions m ws δ n ks gs)
served 'f' (request k as m ws δ n ks gs) = by-number m as k (solutions m ws δ n ks gs)
served 'k' (request k as m ws δ n ks gs) = skipping m k (total m as) (solutions m ws δ n ks gs)
served 'o' (request k as m ws δ n ks gs) = one-shown m (row-of m (solutions m ws δ n ks gs) k)
served 'x' (request k as m ws δ n ks gs) = by-step stale m as k (solutions m ws δ n ks gs)
served 'y' (request k as m ws δ n ks gs) = by-step round-step m as k (solutions m ws δ n ks gs)
served _   _                             = "not a request\n"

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
