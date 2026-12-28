{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30T, the part that runs: many numbers of one request, by one of three landed ways, and
-- rules that choose the way from the numbers alone. The way by the search is right only if the
-- request covers the plan, so a choice of it has to bring the proof. The check that finds it has
-- its proof beside it.
module CA30T.Switch where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_ ; _*_)
open import Kics.Runtime using (ID ; Decisions ; sameID)
open import CA14C.Program using (Keys ; Bits ; Var ; map)
open import CA18D.Word using (key-at ; shut ; sameID-sound)
open import CA19B.Plan using (Plan ; block ; split ; tree)
open import CA20C.Assign using (Named)
open import CA20C.Ends using (ends)
open import CA20C.Partition using (Covers ; Asks-only ; covers)
open import CA22G.Exact using (mapped)
open import CA22G.Success using (ladder)
open import CA22H.Index using (Index ; count ; start)
open import CA25F.Select using (Path ; Won)
open import CA27P.Blocks using (how-many)
open import CA27P.Merge using (Solved ; Weighed)
open import CA28H.Factors using (marks ; paths-by)
open import CA29G.Route using (solved ; routed)
open import CA30H.Batch using (routed-all)
open import CA30P.Shared using (mark ; once ; stopped)

private variable
  A X : Set

------------------------------------------------------------------------
-- 1. The ways. `C` is what the way by the search needs.

data Way (C : Set) : Set where
  by-search  : C → Way C
  one-by-one : Way C
  together   : Way C

module _ {A : Set} (m : Nat) (ws : Keys m) (δ : Decisions) (f : Nat) (p : Plan A) where

  Blocks : Set
  Blocks = List (Solved m (Weighed (Bits m → A)))

  Allowed : Set
  Allowed = Covers m ws δ (tree p)

  -- CA30P's selection. The search and the marks are made once for all numbers.
  from-paths : Bits m → List (Path A) → List Nat → List (Maybe (Won m A))
  from-paths us cs = map (mark once stopped m δ ws us cs)

  searched : Index → List Nat → List (Maybe (Won m A))
  searched t = from-paths (marks m ws t) (paths-by t (ladder (count t)) (ends f δ (tree p)))

  -- The blocks are solved once, and only if they are used.
  by : Way Allowed → Blocks → List Nat → List (Maybe (Won m A))
  by (by-search _) bs ks = searched (start m ws δ) ks
  by one-by-one    bs ks = map (routed m ws δ f p bs) ks
  by together      bs ks = routed-all m ws δ f p bs ks

  answers : Way Allowed → List Nat → List (Maybe (Won m A))
  answers w = by w (solved m ws δ f p)

------------------------------------------------------------------------
-- 2. What a rule looks at. First, how far apart the numbers are. Only numbers of rows count: one
-- past the end costs nothing in a batch.

record Extent : Set where
  constructor extent
  field
    amount lowest highest : Nat

least most : Bool → Nat → Nat → Nat
least true  a b = a
least false a b = b
most true  a b = b
most false a b = a

nearest : Nat → Extent → Extent
nearest k (extent zero    l h) = extent 1 k k
nearest k (extent (suc n) l h) = extent (suc (suc n)) (least (k < l) k l) (most (k < h) k h)

counted-in : Bool → Nat → Extent → Extent
counted-in true  k e = nearest k e
counted-in false k e = e

extent-of : (rows : Nat) → Extent → List Nat → Extent
extent-of rows e []       = e
extent-of rows e (k ∷ ks) = extent-of rows (counted-in (k < rows) k e) ks

nobody-yet : Extent
nobody-yet = extent 0 0 0

-- Second, whether the search has at most so many ends. It reads one more at most.
at-most : Nat → List X → Bool
at-most n       []       = true
at-most zero    (_ ∷ _)  = false
at-most (suc n) (_ ∷ xs) = at-most n xs

------------------------------------------------------------------------
-- 3. Does the request cover the plan? CA20C's condition on the plan, decided with its proof. A
-- `nothing` says only that this condition isn't met.

known-as : (i j : ID) → Maybe (j ≡ i)
known-as i j = go (sameID j i) refl
  where
  go : (b : Bool) → sameID j i ≡ b → Maybe (j ≡ i)
  go true  e = just (sameID-sound j i e)
  go false e = nothing

place-of : (m : Nat) (ws : Keys m) (i : ID) → Maybe (Named m ws i)
place-of zero    _        i = nothing
place-of (suc m) (j , js) i = first (known-as i j) (place-of m js i)
  where
  first : Maybe (j ≡ i) → Maybe (Named m js i) → Maybe (Named (suc m) (j , js) i)
  first (just e) _              = just (inl tt , e)
  first nothing  (just (x , e)) = just (inr x , e)
  first nothing  nothing        = nothing

Known : (m : Nat) → Keys m → Decisions → ID → Set
Known m ws δ i = Named m ws i ⊎ (shut δ i ≡ true)

known-key : (m : Nat) (ws : Keys m) (δ : Decisions) (i : ID) → Maybe (Known m ws δ i)
known-key m ws δ i = go (shut δ i) refl
  where
  go : (b : Bool) → shut δ i ≡ b → Maybe (Known m ws δ i)
  go true  e = just (inr e)
  go false e = mapped inl (place-of m ws i)

pair-of : {P Q : Set} → Maybe P → Maybe Q → Maybe (P × Q)
pair-of nothing  _        = nothing
pair-of (just p) nothing  = nothing
pair-of (just p) (just q) = just (p , q)

known-keys : (m : Nat) (ws : Keys m) (δ : Decisions) (n : Nat) (ks : Keys n) → Maybe ((x : Var n) → Known m ws δ (key-at n ks x))
known-keys m ws δ zero    _        = just λ ()
known-keys m ws δ (suc n) (i , is) = mapped (λ { (h , r) (inl tt) → h ; (h , r) (inr x) → r x }) (pair-of (known-key m ws δ i) (known-keys m ws δ n is))

asks-only : (m : Nat) (ws : Keys m) (δ : Decisions) (p : Plan A) → Maybe (Asks-only m ws δ p)
asks-only m ws δ (block n ks gs g) = known-keys m ws δ n ks
asks-only m ws δ (split i p q)     = pair-of (known-key m ws δ i) (pair-of (asks-only m ws δ p) (asks-only m ws δ q))

------------------------------------------------------------------------
-- 4. The rules. Few numbers, or numbers within a small part of the rows, are answered together.

record Limits : Set where
  constructor limits
  field
    few  : Nat    -- so many numbers of rows are answered together in any case
    part : Nat    -- or if this many times their distance is less than the number of rows
    held : Nat    -- the search is used if it has at most so many ends

either-way : {C : Set} → Bool → Way C
either-way true  = together
either-way false = one-by-one

both : Bool → Bool → Bool
both true  b = true
both false b = b

close : Limits → (rows : Nat) → Extent → Bool
close (limits few part held) rows (extent n l h) = both (n < suc few) (((h - l) * part) < rows)

two-way : {C : Set} → Limits → (rows : Nat) → List Nat → Way C
two-way u rows ks = either-way (close u rows (extent-of rows nobody-yet ks))

-- The proof is only asked for if the search is short.
short : {C : Set} → Bool → Maybe C → Way C → Way C
short true  (just c) w = by-search c
short true  nothing  w = w
short false _        w = w

module _ {A : Set} (u : Limits) (m : Nat) (ws : Keys m) (δ : Decisions) (f : Nat) (p : Plan A) where

  -- For every request
  switched-on : Blocks m ws δ f p → List Nat → List (Maybe (Won m A))
  switched-on bs ks = by m ws δ f p (two-way u (how-many m bs) ks) bs ks

  switched : List Nat → List (Maybe (Won m A))
  switched = switched-on (solved m ws δ f p)

  -- The search too, if it is short and the request is known to cover the plan
  with-search-on : Maybe (Allowed m ws δ f p) → Blocks m ws δ f p → List Nat → List (Maybe (Won m A))
  with-search-on c bs ks = by m ws δ f p (short (at-most (Limits.held u) (ends f δ (tree p))) c (two-way u (how-many m bs) ks)) bs ks

  with-search : Maybe (Allowed m ws δ f p) → List Nat → List (Maybe (Won m A))
  with-search c = with-search-on c (solved m ws δ f p)

  -- For a caller that has no proof: each key of the plan is looked for, once for each time it is
  -- written there, and not once for each path.
  checked : List Nat → List (Maybe (Won m A))
  checked = with-search (mapped (covers m ws δ p) (asks-only m ws δ p))

-- Read off the measurements of the report
usual : Limits
usual = limits 32 65536 32
