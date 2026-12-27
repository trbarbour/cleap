{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27P, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   r    rows by number, the blocks of the plan solved once for all of them
--   n    the number of each of these rows, found again from the row
--   f    the same rows by CA25F, which first finds all successful paths, once for all of them
--   c    only how many successful rows there are
--   s    only whether two of the plan's blocks share a row, by solving all pairs
--   p    the same for the blocks without the bits of their splits: a row that two blocks have, or `apart`
--   x    wrong on purpose: `r`, with the blocks numbered one after the other
--   y    wrong on purpose: `c`, with the first requested key decided as true before the search
-- the start, how many rows, the fuel, how many keys are requested, the keys, how many are decided,
-- each with its key and 0 or 1, and the plan: 1, a key and the two sides for a split, or 0, a
-- number, how many keys the block draws, the keys, how many guards it has, and each guard as 0 for
-- = or 1 for ≠ and two terms. A term is 0 or 1 for a bit, or 2 and more for a position of the
-- block, from 2 on. A row is its bits, its block's number and the drawn bits. A semicolon follows
-- each row or number.
module CA27P.Program where

open import Kics.Base
open import Kics.Runtime using (Decisions)
open import CA12D.Program using (lines)
open import CA14C.Program using (Keys ; Bits ; Var ; Term ; Atom ; bit ; var ; _≐_ ; _≠_ ; Guards ; map)
open import CA19B.Plan using (Plan ; block ; split ; tree)
open import CA22G.Exact using (mapped)
open import CA25F.Select using (Won ; Path ; pick ; won-paths)
open import CA26F.Block using (carried)
open import CA26F.Program using (_&_ ; numbers ; bits) renaming (key to key-at)
open import CA27P.Apart using (checked ; Shared ; Apart ; row-of-both)
open import CA27P.Blocks hiding (served ; numbered)
open import CA27P.Controls using (in-turn)
open import CA27P.Merge using (Solved ; Weighed)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

record Request : Set where
  constructor request
  field
    start  : Nat
    amount : Nat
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

  -- The first argument bounds the depth.
  a-plan : Nat → List Nat → Maybe (Plan String × List Nat)
  a-plan (suc d) (0 ∷ v ∷ ns) = a-number ns then λ n ns → wanted n ns then λ ks ns → a-number ns then λ g ns → conditions n g ns then λ gs ns →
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
  read ns = a-number ns then λ k ns → a-number ns then λ a ns → a-number ns then λ f ns → a-number ns then λ m ns → wanted m ns then λ ws ns →
    a-number ns then λ p ns → decisions p ns then λ δ ns → a-plan (length ns) ns then λ p ns → finished (request k a f m ws δ p) ns

rows-by : {A : Set} → (Nat → Maybe A) → (A → String) → (k n : Nat) → String
rows-by at show k zero    = "\n"
rows-by {A} at show k (suc n) = go (at k)
  where
  go : Maybe A → String
  go nothing  = "\n"
  go (just r) = show r & ";" & rows-by at show (suc k) n

shown : {m : Nat} → Bits m × String → String
shown {m} (ρ , v) = bits m ρ & " " & v

without-route : {m : Nat} → Won m String → Bits m × String
without-route (ρ , _ , v) = ρ , v

number-shown : Maybe Nat → String
number-shown nothing  = "none"
number-shown (just k) = primShowNat k

-- All blocks of a plan, with neither fuel nor splits
bare : (m : Nat) → Keys m → Decisions → Plan String → List (Block m ⊤)
bare m ws δ (block n ks gs g) = (carried m ws δ n ks gs , tt) ∷ []
bare m ws δ (split i p q)     = bare m ws δ p ++ bare m ws δ q

verdict : {X : Set} (m : Nat) {bs : List (Block m X)} → Shared m bs ⊎ Apart m bs → String
verdict m (inl s) = bits m (row-of-both s) & "\n"
verdict m (inr _) = "apart\n"

module _ (m : Nat) (ws : Keys m) (δ : Decisions) where

  by-blocks : List (Solved m (Weighed (Bits m → String))) → (k n : Nat) → String
  by-blocks bs = rows-by (λ k → mapped (result-of m ws δ) (chosen m bs k)) shown

  -- `CA25F.selected`, with its paths found once for all numbers
  by-paths : List (Path String) → (k n : Nat) → String
  by-paths cs = rows-by (λ k → mapped without-route (pick m δ ws cs k)) shown

  back : List (Solved m (Weighed (Bits m → String))) → (k n : Nat) → String
  back bs = rows-by (chosen m bs) (λ (ρ , _) → number-shown (number-of m bs ρ))

  one-by-one : List (Solved m (Weighed (Bits m → String))) → (k n : Nat) → String
  one-by-one bs = rows-by (λ k → mapped (result-of m ws δ) (in-turn m bs k)) shown

early : (m : Nat) → Keys m → Decisions → Nat → Plan String → Nat
early zero    ws       δ f p = 0
early (suc m) (i , is) δ f p = how-many (suc m) (solved-blocks (suc m) (blocks-of (suc m) (i , is) ((i , true) ∷ δ) f p))

served : Char → Request → String
served 'r' (request k a f m ws δ p) = by-blocks m ws δ (solved-blocks m (blocks-of m ws δ f p)) k a
served 'n' (request k a f m ws δ p) = back m ws δ (solved-blocks m (blocks-of m ws δ f p)) k a
served 'f' (request k a f m ws δ p) = by-paths m ws δ (won-paths m ws f δ (tree p)) k a
served 'c' (request k a f m ws δ p) = primShowNat (how-many m (solved-blocks m (blocks-of m ws δ f p))) & "\n"
served 's' (request k a f m ws δ p) = verdict m (checked m (blocks-of m ws δ f p))
served 'p' (request k a f m ws δ p) = verdict m (checked m (map (λ (gs , x) → told′ gs , x) (bare m ws δ p)))
  where
  open import CA19B.Told using (told)
  told′ : Guards m → Guards m
  told′ gs = told m δ ws ++ gs
served 'x' (request k a f m ws δ p) = one-by-one m ws δ (solved-blocks m (blocks-of m ws δ f p)) k a
served 'y' (request k a f m ws δ p) = primShowNat (early m ws δ f p) & "\n"
served _   _                        = "not a request\n"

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
