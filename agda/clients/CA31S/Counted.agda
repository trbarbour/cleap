{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31S, the part that runs: CA31L's families with CA31K's table of entries. A longer
-- index for a family replaces the row of the one that was extended by a new row, which has one
-- reference for each member that is served. So the charge is never summed up over the sessions.
--
-- Each command is CA31L's own, with the same decisions, and the table is carried beside its
-- pool. No proof is here.
module CA31S.Counted where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_)
open import CA13D.Arithmetic using (_≤ᵇ_)
open import CA14C.Program using (map)
open import CA14C.Project using () renaming (size to length)
open import CA28Q.Bounded using (Bounded ; evict)
open import CA30K.Pool using (Question ; Live ; live ; taken ; wants ; Tagged ; tagged ; charge-of ; Keeping ; stays ; grows ; Command ; open-new ; fork ; lookup ; release ; clear ; declined ; no-session)
open import CA31K.Table public using (Row ; row ; Table ; table ; no-rows ; again ; less ; without ; entered)
open import CA31L.Common public

private variable
  A : Set

------------------------------------------------------------------------
-- 1. What a longer index does to the table

-- The row of the entry that is extended goes, with all its references, and gives its places back.
extended : Maybe Nat → Table → Table
extended nothing  t = t
extended (just j) t = without (j ∷ []) t

-- How many members beside the one that asks are served
how-many    : Nat → Maybe Nat → List (Member A) → Nat
how-many-if : Bool → Nat → Nat
how-many f e []       = 0
how-many f e (U ∷ Us) = how-many-if (served f e U) (how-many f e Us)
how-many-if true  n = suc n
how-many-if false n = n

-- A new entry with so many references beside the first one. The two cases say the same
-- (`for-all-is`). They are apart so that a compiled program counts the references when it next
-- looks at the table. Otherwise the count is put off, and holds on to the members before.
for-all : (i others width : Nat) → Table → Table
for-all i zero    w (table rs t) = table (row i zero w ∷ rs) (w + t)
for-all i (suc n) w (table rs t) = table (row i (suc n) w ∷ rs) (w + t)

------------------------------------------------------------------------
-- 2. Each command with its table

Tabled : Set → Set
Tabled A = Told A × Table

module _ {A : Set} where

  private
    Found : Set
    Found = Member A × List (Member A)

  first-width : List (Member A) → Nat
  first-width []      = 0
  first-width (M ∷ _) = charge-of (Member.session M)

  grown : Keeping → (i served : Nat) → (old off : Table) → Told A → Tabled A
  grown stays i n old off r       = r , old
  grown grows i n old off (o , P) = (o , P) , for-all i n (first-width (Commons.members P)) off

  looked-up-by : (s b x i k : Nat) → Found → Table → Tabled A
  looked-up-by s b x i k (M@(member T f) , Ms) t = beside-others (extended (Tagged.entry T) t)
    where
    decided : Table → Keeping → Tabled A
    decided off c = grown c i (how-many f (Tagged.entry T) Ms) t off (looked-up-as s b x i k c (M , Ms))
    beside-others : Table → Tabled A
    beside-others off = decided off (growth (wants (Live.held (Tagged.on T)) k) (charge-of T) (Table.total off) b)

  lookup-by : (s b x i k : Nat) → List (Member A) → Maybe Found → Table → Tabled A
  lookup-by s b x i k all nothing  t = (declined no-session , commons s b x i all) , t
  lookup-by s b x i k all (just F) t = looked-up-by s b x i k F t

  fork-table : Bool → Maybe Found → Table → Table
  fork-table true  (just (M , _)) t = again (entry-of M) t
  fork-table true  nothing        t = t
  fork-table false _              t = t

  release-table : Maybe Found → Table → Table
  release-table nothing        t = t
  release-table (just (M , _)) t = less (entry-of M) t

  smaller-by : (s b x i : Nat) → Bool → (n : Nat) (q : Question A) (S′ : Bounded A (Question.width q)) → Nat → List (Member A) → Table → Tabled A
  smaller-by s b x i true  n q S′ f Ms off = smaller s b x i true n q S′ f Ms , entered i (Bounded.used S′) off
  smaller-by s b x i false n q S′ f Ms off = smaller s b x i false n q S′ f Ms , off

  cleared-by : (s b x i : Nat) → List Bool → Found → Table → Tabled A
  cleared-by s b x i bs F@(member (tagged (live n q S) nothing) f , Ms) t = cleared-in s b x i bs F , t
  cleared-by s b x i bs (member (tagged (live n q S) (just j)) f , Ms)  t = go (evict bs S) (less (just j) t)
    where
    go : Bounded A (Question.width q) → Table → Tabled A
    go S′ off = smaller-by s b x i ((Bounded.used S′ + Table.total off) ≤ᵇ b) n q S′ f Ms off

  clear-by : (s b x i : Nat) → List Bool → List (Member A) → Maybe Found → Table → Tabled A
  clear-by s b x i bs all nothing  t = (declined no-session , commons s b x i all) , t
  clear-by s b x i bs all (just F) t = cleared-by s b x i bs F t

  told-by : Command A → Commons A → Table → Tabled A
  told-by (open-new q)  (commons s b x i all) t = on-open s b x i (length all < s) all q , t
  told-by (fork n)     (commons s b x i all) t = go (length all < s) (taken called n all)
    where
    go : Bool → Maybe Found → Tabled A
    go c r = on-fork s b x i c all r , fork-table c r t
  told-by (lookup n k) (commons s b x i all) t = lookup-by s b x i k all (taken called n all) t
  told-by (release n)  (commons s b x i all) t = go (taken called n all)
    where
    go : Maybe Found → Tabled A
    go r = on-release s b x i all r , release-table r t
  told-by (clear n bs) (commons s b x i all) t = clear-by s b x i bs all (taken called n all) t

  -- One command's outcome, and what comes after it. The two cases say the same (`onward-is`).
  -- They are apart so that a compiled program brings the table up to date with each command.
  -- Otherwise releases that nobody asks about are put off, and hold on to the members before.
  onward : (Commons A → Table → List (Tabled A)) → Tabled A → List (Tabled A)
  onward next ((o , P) , table rs zero)    = ((o , P) , table rs zero) ∷ next P (table rs zero)
  onward next ((o , P) , table rs (suc n)) = ((o , P) , table rs (suc n)) ∷ next P (table rs (suc n))

  -- What is told, and the pool and the table behind each command
  history-by : List (Command A) → Commons A → Table → List (Tabled A)
  history-by []       P t = []
  history-by (c ∷ cs) P t = onward (history-by cs) (told-by c P t)
