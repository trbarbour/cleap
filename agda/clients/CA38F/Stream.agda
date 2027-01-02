{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38F, what computes: CA37F's anchors, and all that they say, not only the largest. Nothing is solved.
--
-- For one anchor, each choice of the further members with a positive excess is a certificate. An excess is a LOWER bound: the five share at least
-- so many tuples, and maybe more. A certificate is kept under the five members in the order of their places, so the same five found from another
-- anchor has the same key. A key keeps its greatest excess.
--
-- `picks` goes into a part only if something positive is in it. To know that, each further member is kept with the largest entries from it on.
module CA38F.Stream where

open import Kics.Base
open import CA13D.Arithmetic using (choose ; _<_)
open import CA13H.Language using (Var)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (everyone)
open import CA30R.Ledger using (Ledger ; larger)
open import CA34H.Cliques using (names)
open import CA35E.Cycle using (same-var)
open import CA36E.Quads using (Answers ; Five ; five)
open import CA37F.Anchor

private variable
  A : Set
  n : Nat

------------------------------------------------------------------------
-- 1. Keys

only-in : List (Var n) → List (Var n) → List (Var n)
only-in ps []       = []
only-in ps (a ∷ as) = choose (one-of a ps) (a ∷ only-in ps as) (only-in ps as)

-- These members, each once, in the order of their places
in-place : List (Var n) → List (Var n)
in-place {n} ps = only-in ps (names (everyone n))

same-list : List (Var n) → List (Var n) → Bool
same-list []       []       = true
same-list []       (_ ∷ _)  = false
same-list (_ ∷ _)  []       = false
same-list (a ∷ as) (b ∷ bs) = choose (same-var _ a b) (same-list as bs) false

members : Found n → List (Var n)
members (found (five a b c e o) _) = a ∷ b ∷ c ∷ e ∷ o ∷ []

Certificate Book : Nat → Set
Certificate n = List (Var n) × Nat
Book n        = List (Certificate n)

certificate : Found n → Certificate n
certificate f = in-place (members f) , shares f

-- One entry for a key, with the greatest number
note : Certificate n → Book n → Book n
note (k , e) []            = (k , e) ∷ []
note (k , e) ((l , f) ∷ b) = choose (same-list k l) ((l , larger f e) ∷ b) ((l , f) ∷ note (k , e) b)

collect : List (Found n) → Book n → Book n
collect []       b = b
collect (f ∷ fs) b = collect fs (note (certificate f) b)

said : List (Var n) → Book n → Nat
said k []            = 0
said k ((l , f) ∷ b) = choose (same-list k l) f (said k b)

------------------------------------------------------------------------
-- 2. One anchor

-- A further member, and the largest `m` from it on
Ranked : Nat → Set
Ranked n = List (List (Entry n) × Entry n)

top : Ranked n → List (Entry n)
top []             = []
top ((es , _) ∷ _) = es

ranked : Nat → List (Entry n) → Ranked n
one-more : Nat → Entry n → Ranked n → Ranked n
ranked m []       = []
ranked m (e ∷ es) = one-more m e (ranked m es)
one-more m e rs = (put m e (top rs) , e) ∷ rs

entries : (Var n → Nat) → List (Var n) → List (Entry n)
entries r []       = []
entries r (b ∷ bs) = (r b , b) ∷ entries r bs

-- so many times p, less one
limit : Nat → Nat → Nat
limit p zero          = 0
limit p (suc zero)    = 0
limit p (suc (suc m)) = p + limit p (suc m)

into : Maybe A → List A → List A
into nothing  as = as
into (just a) as = a ∷ as

module _ (ns : Family Nat n) (t : Ledger n) (st : Answers n) where

  -- `k` more are wanted. Those chosen so far have `have` together, and more than `lim` is needed.
  picks : (ps : List (Var n)) (p lim : Nat) → Nat → Nat → List (Entry n) → Ranked n → List (Found n) → List (Found n)
  picks ps p lim zero    have cs rs                       rest = into (judged-by ns t st ps p cs) rest
  picks ps p lim (suc k) have cs []                       rest = rest
  picks ps p lim (suc k) have cs ((es , (v , b)) ∷ rs) rest = choose (lim < have + all-values (keep (suc k) es))
    (picks ps p lim k (have + v) (cs ++ (v , b) ∷ []) rs (picks ps p lim (suc k) have cs rs rest)) rest

  ----------------------------------------------------------------------
  -- 3. All anchors

  -- An anchor that shares something, its number, how many are wanted, and the others with what they share
  record Row : Set where
    constructor row
    field
      anchored : List (Var n)
      own      : Nat
      wanted   : Nat
      others   : Ranked n

  row-of : Nat → List (Var n) → List (Var n) → Maybe Nat → List Row → List Row
  row-of m ps os nothing            rs = rs
  row-of m ps os (just zero)        rs = rs
  row-of m ps os (just p@(suc _)) rs = row ps p m (ranked m (entries (λ b → at-least-of ns t st (b ∷ ps)) os)) ∷ rs

  rows : Nat → List (Split n) → List Row → List Row
  rows m []               rs = rs
  rows m ((ps , os) ∷ ss) rs = row-of m ps os (at-most-of ns t st ps) (rows m ss rs)

  rows-of : List Nat → List Row
  rows-of []       = []
  rows-of (r ∷ rs) = rows (5 - r) (choices r (names (everyone n)) []) (rows-of rs)
    where open import Agda.Builtin.Nat using (_-_)

  -- The largest of each anchor, as CA37F finds them
  largest : List Row → List (Found n) → List (Found n)
  largest []                  rest = rest
  largest (row ps p m os ∷ rs) rest = into (judged-by ns t st ps p (top os)) (largest rs rest)

  all-of-them : List Row → List (Found n)
  all-of-them []                   = []
  all-of-them (row ps p m os ∷ rs) = picks ps p (limit p m) m 0 [] os (all-of-them rs)

  -- First the largest of each anchor, and then all
  stream : List Row → List (Found n)
  stream rs = largest rs (all-of-them rs)

  -- Only the first `b` are looked at. Anchors after that aren't read.
  evidence : Nat → List Nat → Book n
  evidence b sizes = collect (keep b (stream (rows-of sizes))) []

------------------------------------------------------------------------
-- 4. Going on

leave : Nat → List A → List A
leave zero    as       = as
leave (suc b) []       = []
leave (suc b) (_ ∷ as) = leave b as
