{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31K, the part that runs: CA30K's pool with a table. For each entry that some session
-- refers to, the table has a row with its identity, how many sessions refer to it, and how
-- many places it has. The sum of the places is kept beside the rows. CA30K finds the same sum
-- by looking at all pairs of sessions, several times for each command.
--
-- A row says how many OTHER sessions refer to the entry, so a row without a reference can't be
-- written down. Each command is CA30K's own, with the same decisions, and the table is carried
-- beside its pool. No proof is here.
module CA31K.Table where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_ ; _==_)
open import CA13D.Arithmetic using (_≤ᵇ_)
open import CA14C.Program using (map)
open import CA14C.Project using () renaming (size to length)
open import CA28Q.Bounded using (Bounded ; evict)
open import CA30K.Pool public

private variable
  A : Set

------------------------------------------------------------------------
-- 1. The table

record Row : Set where
  constructor row
  field
    identity : Nat
    others   : Nat   -- one less than there are references
    width    : Nat   -- the places of the entry

record Table : Set where
  constructor table
  field
    rows  : List Row
    total : Nat

no-rows : Table
no-rows = table [] 0

-- Does a second session refer to this entry? One look at the rows
two-or-more : Nat → Bool
two-or-more zero    = false
two-or-more (suc _) = true

shared-in    : Nat → List Row → Bool
shared-in-if : Bool → Nat → Row → List Row → Bool
shared-in i []       = false
shared-in i (r ∷ rs) = shared-in-if (i == Row.identity r) i r rs
shared-in-if true  i r rs = two-or-more (Row.others r)
shared-in-if false i r rs = shared-in i rs

-- One reference more
again-in    : Nat → List Row → List Row
again-in-if : Bool → Nat → Row → List Row → List Row
again-in i []       = []
again-in i (r ∷ rs) = again-in-if (i == Row.identity r) i r rs
again-in-if true  i (row j n w) rs = row j (suc n) w ∷ rs
again-in-if false i r           rs = r ∷ again-in i rs

-- One reference less, and the places that this gives back. The row goes with the last one.
less-in    : Nat → List Row → List Row × Nat
less-in-if : Bool → Nat → Row → List Row → List Row × Nat
behind-row : Row → List Row × Nat → List Row × Nat
less-in i []       = [] , 0
less-in i (r ∷ rs) = less-in-if (i == Row.identity r) i r rs
less-in-if true  i (row j zero w)    rs = rs , w
less-in-if true  i (row j (suc n) w) rs = row j n w ∷ rs , 0
less-in-if false i r                 rs = behind-row r (less-in i rs)
behind-row r (rs , w) = r ∷ rs , w

-- The rows of these identities go, and their places are given back.
without-in    : List Nat → List Row → List Row × Nat
without-in-if : Bool → Row → List Row × Nat → List Row × Nat
without-in ns []       = [] , 0
without-in ns (r ∷ rs) = without-in-if (among (Row.identity r) ns) r (without-in ns rs)
without-in-if true  r (rs , w) = rs , Row.width r + w
without-in-if false r (rs , w) = r ∷ rs , w

private
  given-back : Nat → List Row × Nat → Table
  given-back t (rs , w) = table rs (t - w)

-- With the reference of a session, if it has one
shared-row : Maybe Nat → Table → Bool
shared-row nothing  t = false
shared-row (just i) t = shared-in i (Table.rows t)

again : Maybe Nat → Table → Table
again nothing  t              = t
again (just i) (table rs t) = table (again-in i rs) t

less : Maybe Nat → Table → Table
less nothing  t              = t
less (just i) (table rs t) = given-back t (less-in i rs)

without : List Nat → Table → Table
without ns (table rs t) = given-back t (without-in ns rs)

-- A new entry, with one reference
entered : Nat → Nat → Table → Table
entered i w (table rs t) = table (row i 0 w ∷ rs) (w + t)

------------------------------------------------------------------------
-- 2. Each command with its table

Tabled : Set → Set
Tabled A = Told A × Table

module _ {A : Set} (p : Policy) where

  private
    Found : Set
    Found = Tagged A × List (Tagged A)

  needs-by : Tagged A → Table → Nat → Nat
  needs-by T t k = beyond (shared-row (Tagged.entry T) t) (wants (Live.held (Tagged.on T)) k) (charge-of T)

  roomy-by    : (b i n : Nat) → Found → Table → Found × Table
  roomy-by-if : Bool → (b i n : Nat) → Found → Table → Found × Table
  after-by    : List Nat → Found → Table → Found × Table
  roomy-by b i n F t = roomy-by-if ((n + Table.total t) ≤ᵇ b) b i n F t
  roomy-by-if true  b i n F         t = F , t
  roomy-by-if false b i n (T , Ts) t = after-by (p b n (told-to i T Ts)) (T , Ts) t
  after-by ns (T , Ts) t = (emptied ns T , map (emptied ns) Ts) , without ns t

  -- The new entry is the first session's.
  first-width : List (Tagged A) → Nat
  first-width []      = 0
  first-width (T ∷ _) = charge-of T

  grown : Keeping → Nat → (old off : Table) → Told A → Tabled A
  grown stays i old off r       = r , old
  grown grows i old off (o , P) = (o , P) , entered i (first-width (Pool.sessions P)) off

  looked-up-by : (s b x i k : Nat) → Found × Table → Tabled A
  looked-up-by s b x i k ((T , Ts) , t) = beside-others (less (Tagged.entry T) t)
    where
    decided : Table → Keeping → Tabled A
    decided off c = grown c i t off (looked-up-as p s b x i k c (T , Ts))
    beside-others : Table → Tabled A
    beside-others off = decided off (keeping (wants (Live.held (Tagged.on T)) k) (charge-of T) (b - Table.total off))

  lookup-by : (s b x i k : Nat) → List (Tagged A) → Maybe Found → Table → Tabled A
  lookup-by s b x i k all nothing         t = (declined no-session , pool s b x i all) , t
  lookup-by s b x i k all (just (T , Ts)) t = looked-up-by s b x i k (roomy-by b i (needs-by T t k) (T , Ts) t)

  fork-table : Bool → Maybe Found → Table → Table
  fork-table true  (just (T , _)) t = again (Tagged.entry T) t
  fork-table true  nothing        t = t
  fork-table false _              t = t

  release-table : Maybe Found → Table → Table
  release-table nothing        t = t
  release-table (just (T , _)) t = less (Tagged.entry T) t

  smaller-by : (s b x i : Nat) → Bool → (n : Nat) (q : Question A) (S′ : Bounded A (Question.width q)) → List (Tagged A) → Table → Tabled A
  smaller-by s b x i true  n q S′ Ts off = smaller p s b x i true n q S′ Ts , entered i (Bounded.used S′) off
  smaller-by s b x i false n q S′ Ts off = smaller p s b x i false n q S′ Ts , off

  cleared-by : (s b x i : Nat) → List Bool → Found → Table → Tabled A
  cleared-by s b x i bs F@(tagged (live n q S) nothing , Ts) t = cleared-in p s b x i bs F , t
  cleared-by s b x i bs (tagged (live n q S) (just j) , Ts)  t = go (evict bs S) (less (just j) t)
    where
    go : Bounded A (Question.width q) → Table → Tabled A
    go S′ off = smaller-by s b x i ((Bounded.used S′ + Table.total off) ≤ᵇ b) n q S′ Ts off

  clear-by : (s b x i : Nat) → List Bool → List (Tagged A) → Maybe Found → Table → Tabled A
  clear-by s b x i bs all nothing  t = (declined no-session , pool s b x i all) , t
  clear-by s b x i bs all (just F) t = cleared-by s b x i bs F t

  told-by : Command A → Pool A → Table → Tabled A
  told-by (open-new q)  (pool s b x i all) t = on-open p s b x i (length all < s) all q , t
  told-by (fork n)     (pool s b x i all) t = go (length all < s) (taken name-of n all)
    where
    go : Bool → Maybe Found → Tabled A
    go c r = on-fork p s b x i c all r , fork-table c r t
  told-by (lookup n k) (pool s b x i all) t = lookup-by s b x i k all (taken name-of n all) t
  told-by (release n)  (pool s b x i all) t = go (taken name-of n all)
    where
    go : Maybe Found → Tabled A
    go r = on-release p s b x i all r , release-table r t
  told-by (clear n bs) (pool s b x i all) t = clear-by s b x i bs all (taken name-of n all) t

  -- One command's outcome, and what comes after it. The two cases say the same (`settled-is`).
  -- They are apart so that a compiled program brings the table up to date with each command.
  -- Otherwise releases that nobody asks about are put off, and hold on to the sessions before.
  settled : (Pool A → Table → List (Tabled A)) → Tabled A → List (Tabled A)
  settled next ((o , P) , table rs zero)    = ((o , P) , table rs zero) ∷ next P (table rs zero)
  settled next ((o , P) , table rs (suc n)) = ((o , P) , table rs (suc n)) ∷ next P (table rs (suc n))

  -- What is told, and the pool and the table behind each command
  history-by : List (Command A) → Pool A → Table → List (Tabled A)
  history-by []       P t = []
  history-by (c ∷ cs) P t = settled (history-by cs) (told-by c P t)
