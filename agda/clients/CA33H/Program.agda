{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33H, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input, in pieces: one for each reply. The verified core doesn't import it. A request is a letter
-- and then numbers. Rows with their routes, in chunks, where first comes the size of a chunk less one:
--   i    by CA31T, with one index of the splits and no level
-- and where after that comes how many levels may be kept:
--   u    by CA32H, the levels where the numbers part
--   n    as `u`, but not the replies: the largest numbers of levels with both halves, of levels with
--        one, and of blocks in the lists that a tree between two chunks has
-- and where then come how many earlier chunks count, and how many of their numbers a half needs:
--   v    with the rule for what gives way
--   m    as `v`, but the sizes
-- Then as in CA32H.Program: how many numbers, the numbers, the fuel, how many keys are requested, the
-- keys, how many are decided, each with its key and 0 or 1, and the plan. A row is its bits, its route, its
-- block's number and the drawn bits. A semicolon follows each row, and a number without a row gives a dash.
module CA33H.Program where

open import Kics.Base
open import Kics.Runtime using (ID ; Decisions ; sameID)
open import CA12D.Program using (lines)
open import CA14C.Program using (Keys ; Bits ; Var ; Term ; Atom ; bit ; var ; _≐_ ; _≠_ ; Guards ; map)
open import CA19B.Plan using (Plan ; block ; split ; tree ; Route)
open import CA25F.Select using (Won)
open import CA26F.Program using (_&_ ; numbers ; bits) renaming (key to key-at)
open import CA29G.Route using (solved)
open import CA31H.Chunks using (Chunk ; all-of ; flat ; one-more-than)
open import CA31T.Readers using (with-one-index)
open import CA32H.Levels
open import CA32H.Pages
open import CA32H.Size
open import CA33H.Pages
open import CA33H.Policy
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

  Sizes : Set
  Sizes = Nat × (Nat × Nat)

  -- After each chunk the tree is counted.
  counted : {d : Nat} → Levels m ws δ f p d → Sizes → Sizes
  counted {d} t (x , y , z) = largest x (measured halvings d m zero t) , largest y (measured passed d m zero t) , largest z (measured entries d m zero t)

  sizes-before : (d s : Nat) → List Nat → Sizes
  sizes-before d s ks = from (root m zero (solved m ws δ f p))
    where
    from : All-blocks m ws δ f p → Sizes
    from R = go (no-levels d m zero R) [] (one-more-than s ks) (0 , 0 , 0)
      where
      go : Levels m ws δ f p d → List Nat → List (Chunk Nat) → Sizes → Sizes
      go t js []       most = most
      go t js (c ∷ cs) most = with-tree (next-tree d m zero R t (js ++ all-of c))
        where
        with-tree : Levels m ws δ f p d → Sizes
        with-tree t = go t (all-of c) cs (counted {d} t most)

  sizes-now : (d w u s : Nat) → List Nat → Sizes
  sizes-now d w u s ks = from (root m zero (solved m ws δ f p))
    where
    from : All-blocks m ws δ f p → Sizes
    from R = go (no-levels d m zero R) [] (one-more-than s ks) (0 , 0 , 0)
      where
      go : Levels m ws δ f p d → List (List Nat) → List (Chunk Nat) → Sizes → Sizes
      go t old []       most = most
      go t old (c ∷ cs) most = with-tree (renewed-tree u d m zero R t (flat (all-of c ∷ old)))
        where
        with-tree : Levels m ws δ f p d → Sizes
        with-tree t = go t (newest w (all-of c ∷ old)) cs (counted {d} t most)

private
  names : {m : Nat} → Keys m → Decisions → List ID
  names {m} ws δ = key-list m ws ++ map fst δ

three : Nat × (Nat × Nat) → List String
three (x , y , z) = primShowNat x ∷ " " ∷ primShowNat y ∷ " " ∷ primShowNat z ∷ "\n" ∷ []

sized : Char → Nat → Request → Maybe (List String)
sized 'i' s (request ks f m ws δ p) = just (all-shown (shown (names ws δ)) (with-one-index m ws δ f p s ks))
sized _   _ _                       = nothing

levelled : Char → Nat → Nat → Request → Maybe (List String)
levelled 'u' s d (request ks f m ws δ p) = just (all-shown (shown (names ws δ)) (with-following-levels m ws δ f p d s ks))
levelled 'n' s d (request ks f m ws δ p) = just (three (sizes-before m ws δ f p d s ks))
levelled _   _ _ _                       = nothing

replaced : Char → (s d w u : Nat) → Request → Maybe (List String)
replaced 'v' s d w u (request ks f m ws δ p) = just (all-shown (shown (names ws δ)) (with-replacement m ws δ f p d w u s ks))
replaced 'm' s d w u (request ks f m ws δ p) = just (three (sizes-now m ws δ f p d w u s ks))
replaced _   _ _ _ _ _                       = nothing

line : List Char → List String
line []       = []
line (e ∷ cs) = answer (numbers (suc (long cs)) cs)
  where
  long : List Char → Nat
  long []       = 0
  long (_ ∷ cs) = suc (long cs)
  extra : Char → Nat
  extra 'i' = 1
  extra 'v' = 4
  extra 'm' = 4
  extra _   = 2
  with-request : (Request → Maybe (List String)) → Maybe Request → Maybe (List String)
  with-request g nothing  = nothing
  with-request g (just q) = g q
  parsed : Nat → List Nat → Maybe (List String)
  parsed 1 (s ∷ ns)     = with-request (sized e s) (read ns)
  parsed 2 (s ∷ d ∷ ns) = with-request (levelled e s d) (read ns)
  parsed 4 (s ∷ d ∷ w ∷ u ∷ ns) = with-request (replaced e s d w u) (read ns)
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
