{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36D, what computes, first part: the members of a ledger in regions, and limits for each region alone. Two members are
-- apart if the ledger says that they share nothing, as in CA34H. A region is what hangs together by pairs that aren't
-- apart. A pair that isn't solved yet is no evidence, so it keeps its two members in one region.
--   Each region gets a ledger of its own, with what is known of its members, and CA35S's limits: those of CA32D, and if they don't
-- meet, what CA35D's verdict makes of them. Regions share no tuple, so their limits add up. One region with an open
-- question no longer hides the number of the others. Nothing is solved here.

module CA36D.Regions where

open import Kics.Base
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Var)
open import CA15C.Finite using (size)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (each ; everyone ; same)
open import CA30R.Ledger using (Cell ; cell ; low ; high ; thirds ; Ledger ; look ; Limits ; from-to ; lowest ; highest)
open import CA31E.Resume using (meets)
open import CA32D.Many using (Choice)
open import CA32R.Combined using (many-bounds)
open import CA34H.Cliques using (apart ; names)
open import CA35D.Triples using (verdict ; closed-by)

private variable
  A : Set
  m n : Nat

------------------------------------------------------------------------
-- 1. The regions

-- The newest member's own region, and the others. This is a data type on purpose: Agda replaces a match on a record by its fields, so
-- the compiled `with-own` would work out `grow` once for each field, and `regions-of` would take twice as long for each member.
data Grown (n : Nat) : Set where
  grown : List (Var n) → List (List (Var n)) → Grown n

with-own : Grown n → List (List (Var n))
with-own (grown h hs) = h ∷ hs

-- One region more: the newest member is apart from all of it, or not.
beside : List (Var n) → Bool → Grown n → Grown n
beside g true  (grown h hs) = grown h (g ∷ hs)
beside g false (grown h hs) = grown (h ++ g) hs

module _ (t : Ledger n) where

  -- Is this member apart from all of them?
  from-all : Var n → List (Var n) → Bool
  from-all i []       = true
  from-all i (m ∷ ms) = choose (apart t m i) (from-all i ms) false

  -- One member more: with all regions that it touches it makes one, and the others stay.
  grow : Var n → List (List (Var n)) → Grown n
  grow i []       = grown (i ∷ []) []
  grow i (g ∷ gs) = beside g (from-all i g) (grow i gs)

  regions-of : List (Var n) → List (List (Var n))
  regions-of []       = []
  regions-of (i ∷ ms) = with-own (grow i (regions-of ms))

  regions : List (List (Var n))
  regions = regions-of (names (everyone n))

------------------------------------------------------------------------
-- 2. The ledger of a region

-- The first one of the list is the newest member.
as-family : (ms : List A) → Family A (size ms)
as-family []       = tt
as-family (m ∷ ms) = as-family ms , m

one-further : Maybe (Var m) → Maybe (Var (suc m))
one-further nothing  = nothing
one-further (just i) = just (inr i)

-- The place of a member in the region
place-in : Family (Var n) m → Var n → Maybe (Var m)
place-in {m = zero}  _        a = nothing
place-in {m = suc m} (ps , p) a = choose (same a p) (just (inl tt)) (one-further (place-in ps a))

-- A solved triple under its new name. If its member is outside it isn't needed.
renamed : Maybe (Var m) → Nat → List (Var m × Nat) → List (Var m × Nat)
renamed nothing  v ts = ts
renamed (just i) v ts = (i , v) ∷ ts

module _ (t : Ledger n) (ps : Family (Var n) m) where

  inside : List (Var n × Nat) → List (Var m × Nat)
  inside []             = []
  inside ((a , v) ∷ ts) = renamed (place-in ps a) v (inside ts)

  cut : Cell n → Cell m
  cut c = cell (low c) (high c) (inside (thirds c))

  part : Ledger m
  part = each (λ a → each (λ b → cut (look t a b)) ps) ps

------------------------------------------------------------------------
-- 3. The limits

plus : Limits → Limits → Limits
plus k l = from-to (lowest k + lowest l) (highest k + highest l)

-- As CA35S reads them at one ledger
limits-at : Choice m → Family Nat m → Ledger m → Limits
limits-at which ns t = by (many-bounds which ns t)
  where
  by : Limits → Limits
  by k = choose (meets k) k (closed-by (verdict ns t) k)

module _ (which : {m : Nat} → Choice m) (ns : Family Nat n) (t : Ledger n) where

  limits-in : List (Var n) → Limits
  limits-in ms = limits-at which (each (at ns) (as-family ms)) (part t (as-family ms))

  all-in : List (List (Var n)) → Limits
  all-in []       = from-to 0 0
  all-in (g ∷ gs) = plus (limits-in g) (all-in gs)
