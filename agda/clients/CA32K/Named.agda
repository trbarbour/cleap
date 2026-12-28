{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32K, the part that runs: CA31S's families, but the sessions stand in a map under their
-- names, and their number is kept. So a command goes to its session by the digits of the name,
-- and never passes over the others. Only a longer index makes a pass over all sessions: it
-- goes to each member that it serves, and those are counted for its row.
--
-- The table, the identities, the decisions and what is told are CA31S's. No proof is here.
module CA32K.Named where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import CA13D.Arithmetic using (_≤ᵇ_)
open import CA28Q.Bounded using (Bounded ; Reply ; request ; evict ; bounded-by)
open import CA30K.Pool using (Question ; question ; Live ; live ; limited ; wants ; Tagged ; tagged ; Keeping ; stays ; grows ; Command ; open-new ; fork ; lookup ; release ; clear
  ; Outcome ; opened ; forked ; answered ; released ; cleared ; declined ; no-slot ; no-session ; shared)
open import CA31L.Common using (Member ; member ; called ; entry-of ; served ; given ; growth)
open import CA31S.Counted using (Table ; table ; no-rows ; again ; less ; entered ; extended ; for-all)
open import CA32K.Index public

private variable
  A : Set

record Named (A : Set) : Set where
  constructor named
  field
    slots    : Nat
    budget   : Nat
    next     : Nat
    fresh-id : Nat
    count    : Nat               -- how many sessions there are
    sessions : Index (Member A)  -- each under its name

nobody : (slots budget : Nat) → Named A
nobody s b = named s b 0 0 0 leaf

-- One for a member that a longer index serves
one-if : Bool → Nat
one-if true  = 1
one-if false = 0

serves : Nat → Maybe Nat → Member A → Nat
serves f e U = one-if (served f e U)

-- What is told, and the pool and the table behind it
Step : Set → Set
Step A = (Outcome A × Named A) × Table

module _ {A : Set} where

  -- A longer index goes to each member that it serves. The one that asks is one of them, and a
  -- row counts the others.
  looked-up-as : (s b x i m k : Nat) → Index (Member A) → Keeping → Member A → (old off : Table) → Step A
  looked-up-as s b x i m k T stays (member (tagged (live n q S) e) f) old off = same (request (limited 0 S) k)
    where
    same : Reply A (Question.width q) → Step A
    same (a , _) = (answered (Question.width q) a , named s b x i m T) , old
  looked-up-as s b x i m k T grows (member (tagged (live n q S) e) f) old off = longer (request (limited (Bounded.used S + wants S k) S) k)
    where
    longer : Reply A (Question.width q) → Step A
    longer (a , S′) = (answered (Question.width q) a , named s b x (suc i) m (each (given f e q S′ i) T)) , for-all i (total (serves f e) T - 1) (Bounded.used S′) off

  on-lookup : (s b x i m k : Nat) → Index (Member A) → Maybe (Member A) → Table → Step A
  on-lookup s b x i m k T nothing t = (declined no-session , named s b x i m T) , t
  on-lookup s b x i m k T (just M@(member (tagged (live n q S) e) f)) t = beside-others (extended e t)
    where
    beside-others : Table → Step A
    beside-others off = looked-up-as s b x i m k T (growth (wants S k) (Bounded.used S) (Table.total off) b) M t off

  on-fork : (s b x i m : Nat) → Index (Member A) → Bool → Maybe (Member A) → Table → Step A
  on-fork s b x i m T _     nothing                                 t = (declined no-session , named s b x i m T) , t
  on-fork s b x i m T false (just _)                                t = (declined no-slot , named s b x i m T) , t
  on-fork s b x i m T true  (just (member (tagged (live n q S) e) f)) t = (forked x shared , named s b (suc x) i (suc m) (put (path x) (member (tagged (live x q S) e) f) T)) , again e t

  on-open : (s b x i m : Nat) → Index (Member A) → Bool → Question A → Table → Step A
  on-open s b x i m T false q                      t = (declined no-slot , named s b x i m T) , t
  on-open s b x i m T true  q@(question w ws f δ r) t = (opened x , named s b (suc x) i (suc m) (put (path x) (member (tagged (live x q (bounded-by 0 w ws f δ r)) nothing) x) T)) , t

  on-release : (s b x i m : Nat) → Path → Index (Member A) → Maybe (Member A) → Table → Step A
  on-release s b x i m p T nothing  t = (declined no-session , named s b x i m T) , t
  on-release s b x i m p T (just M) t = (released , named s b x i (m - 1) (drop p T)) , less (entry-of M) t

  smaller : (s b x i m : Nat) → Path → Index (Member A) → Bool → (n : Nat) (q : Question A) (S′ : Bounded A (Question.width q)) → Nat → Table → Step A
  smaller s b x i m p T true  n q S′ f off = (cleared , named s b x (suc i) m (put p (member (tagged (live n q S′) (just i)) f) T)) , entered i (Bounded.used S′) off
  smaller s b x i m p T false n q S′ f off = (cleared , named s b x i m (put p (member (tagged (live n q (evict [] S′)) nothing) f) T)) , off

  on-clear : (s b x i m : Nat) → List Bool → Path → Index (Member A) → Maybe (Member A) → Table → Step A
  on-clear s b x i m bs p T nothing                                            t = (declined no-session , named s b x i m T) , t
  on-clear s b x i m bs p T (just (member (tagged (live n q S) nothing) f))  t = (cleared , named s b x i m T) , t
  on-clear s b x i m bs p T (just (member (tagged (live n q S) (just j)) f)) t = go (evict bs S) (less (just j) t)
    where
    go : Bounded A (Question.width q) → Table → Step A
    go S′ off = smaller s b x i m p T ((Bounded.used S′ + Table.total off) ≤ᵇ b) n q S′ f off

  step : Command A → Named A → Table → Step A
  step (open-new q)  (named s b x i m T) t = on-open s b x i m T (m < s) q t
  step (fork n)     (named s b x i m T) t = on-fork s b x i m T (m < s) (find T (path n)) t
  step (lookup n k) (named s b x i m T) t = on-lookup s b x i m k T (find T (path n)) t
  step (release n)  (named s b x i m T) t = go (path n)
    where
    go : Path → Step A
    go p = on-release s b x i m p T (find T p) t
  step (clear n bs) (named s b x i m T) t = go (path n)
    where
    go : Path → Step A
    go p = on-clear s b x i m bs p T (find T p) t

  -- One command's outcome, and what comes after it. The cases say the same (`onward-is`). They
  -- are apart so that a compiled program has the table and the number of sessions up to date
  -- after each command, as in CA31S.
  onward : (Named A → Table → List (Step A)) → Step A → List (Step A)
  onward next ((o , named s b x i zero T)    , table rs zero)    = ((o , named s b x i zero T) , table rs zero) ∷ next (named s b x i zero T) (table rs zero)
  onward next ((o , named s b x i zero T)    , table rs (suc w)) = ((o , named s b x i zero T) , table rs (suc w)) ∷ next (named s b x i zero T) (table rs (suc w))
  onward next ((o , named s b x i (suc m) T) , table rs zero)    = ((o , named s b x i (suc m) T) , table rs zero) ∷ next (named s b x i (suc m) T) (table rs zero)
  onward next ((o , named s b x i (suc m) T) , table rs (suc w)) = ((o , named s b x i (suc m) T) , table rs (suc w)) ∷ next (named s b x i (suc m) T) (table rs (suc w))

  steps : List (Command A) → Named A → Table → List (Step A)
  steps []       P t = []
  steps (c ∷ cs) P t = onward (steps cs) (step c P t)
