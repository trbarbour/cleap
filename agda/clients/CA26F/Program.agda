{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26F, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   p    a page of the winners by their numbers, `CA26F.Block.page`
--   c    the same, and for each row its number, by `CA26F.Block.number-of`
--   n    how many digits a number has, or `none`. The page asked for isn't looked at.
--   a    the number of every assignment, winner or not
--   t    the control: every assignment is tested, `CA26F.Exact.winners`, then the page is cut out
--   l    the control: CA19B's list for the carried conditions, then the page is cut out
--   x    wrong on purpose: CA22G's numbers, which follow the block's own order of draws
-- the offset, the length, how many keys are requested, the keys, how many are decided, each with
-- its key and 0 or 1, how many keys the block draws, the keys, how many guards it has, and each
-- guard as 0 for = or 1 for ≠ and two terms. A term is 0 or 1 for a bit, or 2 and more for a
-- position of the block, from 2 on. A row is its bits. A semicolon follows each row.
module CA26F.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Decisions)
open import CA13H.Store using (Store)
open import CA14C.Program using (Keys ; Bits ; Var ; Term ; Atom ; bit ; var ; _≐_ ; _≠_ ; Guards)
open import CA12D.Program using (lines)
open import CA18D.Word using (need)
open import CA19B.Plan using (block ; tree)
open import CA19B.Told using (solved)
open import CA20C.Order using (assignments)
open import CA22G.Success using (Success ; pick)
open import CA20C.Ends using (ends)
open import CA24L.Slice using (take)
open import CA24L.Exact using (drop)
open import CA26F.Block using (solutions ; digits ; number-of ; page ; carried)
open import CA26F.Exact using (winners)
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

record Request : Set where
  constructor request
  field
    from   : Nat
    many   : Nat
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
  wanted (suc m) (n ∷ ns) = wanted m ns then λ ks r → just ((key n , ks) , r)

  a-bit : Nat → Maybe Bool
  a-bit 0 = just false
  a-bit 1 = just true
  a-bit _ = nothing

  decisions : Nat → List Nat → Maybe (Decisions × List Nat)
  decisions zero    ns           = just ([] , ns)
  decisions (suc p) (n ∷ b ∷ ns) with a-bit b
  ... | nothing = nothing
  ... | just c  = decisions p ns then λ δ r → just ((key n , c) ∷ δ , r)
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

  read : List Nat → Maybe Request
  read ns = a-number ns then λ k ns → a-number ns then λ many ns → a-number ns then λ m ns → wanted m ns then λ ws ns →
    a-number ns then λ p ns → decisions p ns then λ δ ns → a-number ns then λ n ns → wanted n ns then λ ks ns →
    a-number ns then λ g ns → conditions n g ns then λ gs ns → finished (request k many m ws δ n ks gs) ns

digit : Bool → String
digit false = "0"
digit true  = "1"

bits : (m : Nat) → Bits m → String
bits zero    _       = ""
bits (suc m) (b , ρ) = digit b & bits m ρ

number-shown : Maybe Nat → String
number-shown nothing  = "none"
number-shown (just k) = primShowNat k

rows-shown : (m : Nat) → (Bits m → String) → List (Bits m) → String
rows-shown m more []       = "\n"
rows-shown m more (ρ ∷ ρs) = bits m ρ & more ρ & ";" & rows-shown m more ρs

plain : (m : Nat) → List (Bits m) → String
plain m = rows-shown m λ _ → ""

with-numbers : (m : Nat) → Maybe (Store m) → List (Bits m) → String
with-numbers m s = rows-shown m λ ρ → " " & number-shown (number-of m s ρ)

-- The solutions are made once for the page and for the numbers of its rows.
crossed : (m : Nat) → (k n : Nat) → Maybe (Store m) → String
crossed m k n s = with-numbers m s (page m s k n)

-- CA22G's rows from the number `k` on
by-paths : Request → String
by-paths (request k many m ws δ n ks gs) = go many k
  where
  E = ends (need n δ ks) δ (tree (block n ks gs λ _ → 0))
  shown : Maybe (Success m Nat) → String → String
  shown nothing        more = "\n"
  shown (just (ρ , _)) more = bits m ρ & ";" & more
  go : Nat → Nat → String
  go zero       k = "\n"
  go (suc many) k = shown (pick m ws δ 0 E k) (go many (suc k))

served : Char → Request → String
served 'p' (request k many m ws δ n ks gs) = plain m (page m (solutions m ws δ n ks gs) k many)
served 'c' (request k many m ws δ n ks gs) = crossed m k many (solutions m ws δ n ks gs)
served 'n' (request k many m ws δ n ks gs) = number-shown (digits m (solutions m ws δ n ks gs)) & "\n"
served 'a' (request k many m ws δ n ks gs) = with-numbers m (solutions m ws δ n ks gs) (assignments m ws δ)
served 't' (request k many m ws δ n ks gs) = plain m (take many (drop k (winners m ws δ n ks gs)))
served 'l' (request k many m ws δ n ks gs) = plain m (take many (drop k (solved m δ ws (carried m ws δ n ks gs))))
served 'x' q                               = by-paths q
served _   _                               = "not a request\n"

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
