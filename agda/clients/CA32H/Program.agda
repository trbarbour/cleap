{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32H, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input, in pieces: one for each reply. The verified core doesn't import it. A request is a letter
-- and then numbers. Rows with their routes, for all numbers:
--   b    all together, by CA30H
-- and in chunks, where first comes the size of a chunk less one:
--   k    by CA31H, with what GHC keeps
--   i    by CA31T, with one index of the splits and no level
-- and where after that comes how many levels may be kept:
--   t    the first levels
--   u    the levels where the numbers part
--   n    as `u`, but not the replies: the largest numbers of levels with both halves, of levels with
--        one and of blocks at the ends that a tree between two chunks has
-- and wrong on purpose, as `t`:
--   x    with the tree of the search without its first decisions
-- Then for all letters: how many numbers, the numbers, the fuel, how many keys are requested, the
-- keys, how many are decided, each with its key and 0 or 1, and the plan: 1, a key and the two
-- sides for a split, or 0, a number, how many keys the block draws, the keys, how many guards it
-- has, and each guard as 0 for = or 1 for ≠ and two terms. A term is 0 or 1 for a bit, or 2 and
-- more for a position of the block, from 2 on. A row is its bits, its route, its block's number
-- and the drawn bits. A semicolon follows each row, and a number without a row gives a dash.
module CA32H.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Decisions ; sameID)
open import CA12D.Program using (lines)
open import CA14C.Program using (Keys ; Bits ; Var ; Term ; Atom ; bit ; var ; _≐_ ; _≠_ ; Guards ; map)
open import CA19B.Plan using (Plan ; block ; split ; tree ; Route)
open import CA25F.Select using (Won)
open import CA26F.Program using (_&_ ; numbers ; bits) renaming (key to key-at)
open import CA29G.Route using (solved)
open import CA30H.Batch using (routed-all)
open import CA31H.Chunks using (Chunk ; all-of ; flat ; one-more-than ; in-kept-chunks)
open import CA31T.Index using (made)
open import CA31T.Readers using (with-one-index)
open import CA32H.Levels
open import CA32H.Pages
open import CA32H.Size
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_<_)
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

-- One piece for each reply, and one for the end of the line
all-shown : {A : Set} → (A → String) → List (Maybe A) → List String
all-shown show []             = "\n" ∷ []
all-shown show (nothing ∷ rs) = "-;" ∷ all-shown show rs
all-shown show (just r ∷ rs)  = (show r & ";") ∷ all-shown show rs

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

------------------------------------------------------------------------
-- The ways to answer

module _ (m : Nat) (ws : Keys m) (δ : Decisions) (f : Nat) (p : Plan String) where

  private
    largest : Nat → Nat → Nat
    largest j k = by (j < k)
      where
      by : Bool → Nat
      by true  = k
      by false = j

  -- After each chunk the tree is counted.
  sizes : (d s : Nat) → List Nat → Nat × (Nat × Nat)
  sizes d s ks = from (root m zero (solved m ws δ f p))
    where
    from : All-blocks m ws δ f p → Nat × (Nat × Nat)
    from R = go (no-levels d m zero R) [] (one-more-than s ks) (0 , 0 , 0)
      where
      go : Levels m ws δ f p d → List Nat → List (Chunk Nat) → Nat × (Nat × Nat) → Nat × (Nat × Nat)
      go t js []       most        = most
      go t js (c ∷ cs) (x , y , z) = with-tree (next-tree d m zero R t (js ++ all-of c))
        where
        with-tree : Levels m ws δ f p d → Nat × (Nat × Nat)
        with-tree t = go t (all-of c) cs (largest x (measured halvings d m zero t) , largest y (measured passed d m zero t) , largest z (measured entries d m zero t))

  -- The tree has other blocks than the ones in question.
  with-other-tree : (d s : Nat) → List Nat → List (Maybe (Won m String))
  with-other-tree d s ks = flat (steady-pages m ws δ f p (made m ws δ p) (root m zero (solved m ws δ f p)) (top-levels d m zero (root m zero (solved m ws [] f p))) (one-more-than s ks))

private
  names : {m : Nat} → Keys m → Decisions → List ID
  names {m} ws δ = key-list m ws ++ map fst δ

served : Char → Request → Maybe (List String)
served 'b' (request ks f m ws δ p) = just (all-shown (shown (names ws δ)) (routed-all m ws δ f p (solved m ws δ f p) ks))
served _   _                       = nothing

sized : Char → Nat → Request → Maybe (List String)
sized 'k' s (request ks f m ws δ p) = just (all-shown (shown (names ws δ)) (in-kept-chunks m ws δ f p s ks))
sized 'i' s (request ks f m ws δ p) = just (all-shown (shown (names ws δ)) (with-one-index m ws δ f p s ks))
sized _   _ _                       = nothing

levelled : Char → Nat → Nat → Request → Maybe (List String)
levelled 't' s d (request ks f m ws δ p) = just (all-shown (shown (names ws δ)) (with-top-levels m ws δ f p d s ks))
levelled 'u' s d (request ks f m ws δ p) = just (all-shown (shown (names ws δ)) (with-following-levels m ws δ f p d s ks))
levelled 'n' s d (request ks f m ws δ p) = just (three (sizes m ws δ f p d s ks))
  where
  three : Nat × (Nat × Nat) → List String
  three (x , y , z) = primShowNat x ∷ " " ∷ primShowNat y ∷ " " ∷ primShowNat z ∷ "\n" ∷ []
levelled 'x' s d (request ks f m ws δ p) = just (all-shown (shown (names ws δ)) (with-other-tree m ws δ f p d s ks))
levelled _   _ _ _                       = nothing

line : List Char → List String
line []       = []
line (e ∷ cs) = answer (numbers (suc (long cs)) cs)
  where
  long : List Char → Nat
  long []       = 0
  long (_ ∷ cs) = suc (long cs)
  extra : Char → Nat
  extra 'b' = 0
  extra 'k' = 1
  extra 'i' = 1
  extra _   = 2
  with-request : (Request → Maybe (List String)) → Maybe Request → Maybe (List String)
  with-request g nothing  = nothing
  with-request g (just q) = g q
  parsed : Nat → List Nat → Maybe (List String)
  parsed 0 ns           = with-request (served e) (read ns)
  parsed 1 (s ∷ ns)     = with-request (sized e s) (read ns)
  parsed 2 (s ∷ d ∷ ns) = with-request (levelled e s d) (read ns)
  parsed _ _            = nothing
  said : Maybe (List String) → List String
  said nothing   = "not a request\n" ∷ []
  said (just ss) = ss
  answer : Maybe (List Nat) → List String
  answer nothing   = "not a request\n" ∷ []
  answer (just ns) = said (parsed (extra e) ns)

program : String → List String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → List String
  each []       = []
  each (l ∷ ls) = line l ++ each ls
