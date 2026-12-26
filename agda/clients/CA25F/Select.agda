{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25F, the part that runs: the k-th successful row in the order of the request,
-- whatever order the tree draws its keys in. The successful paths are found once, each with
-- the number of its rows. Then the request is read key by key: an open key's bit is false if
-- `k` is below the number of successes with false there. Its two numbers come from those of
-- the paths, so no row before the k-th is made. No proof is here.
module CA25F.Select where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Runtime using (ID ; Tree ; Decisions ; decided)
open import CA14C.Program using (Keys ; Bits ; same-bit)
open import CA18D.Word using (need)
open import CA19B.Plan using (Route)
open import CA19B.Table using (follow)
open import CA20C.Ends using (End ; won ; lost ; halted ; ends)
open import CA22G.Success using (ladder ; top ; rest)

private variable
  A : Set

------------------------------------------------------------------------
-- 1. Successful paths. A path holds all rows that agree with its route: 2^n of them, if n of
-- the open requested keys aren't on it. It has the powers of two from 2^n down to 1.

Path : Set → Set
Path A = Route × (A × List Nat)

paths : (m : Nat) → Keys m → Decisions → List (End A) → List (Path A)
paths m ws δ []                  = []
paths m ws δ ((r , won v) ∷ es)  = (r , v , ladder (need m (follow δ r) ws)) ∷ paths m ws δ es
paths m ws δ ((r , lost) ∷ es)   = paths m ws δ es
paths m ws δ ((r , halted) ∷ es) = paths m ws δ es

-- The number of their rows
total : List (Path A) → Nat
total []                  = 0
total ((_ , _ , ss) ∷ cs) = top ss + total cs

-- What is left of the paths if the open key `i` has the bit `b`. A path that drew the key
-- keeps all its rows or none, and any other path keeps half of them.
kept      : ID → Bool → List (Path A) → List (Path A)
kept-one  : Maybe Bool → Bool → Path A → List (Path A) → List (Path A)
kept-same : Bool → Path A → List (Path A) → List (Path A)
kept i b []             = []
kept i b ((r , p) ∷ cs) = kept-one (decided i r) b (r , p) (kept i b cs)
kept-one nothing  b (r , v , ss) cs = (r , v , rest ss) ∷ cs
kept-one (just c) b p            cs = kept-same (same-bit c b) p cs
kept-same true  p cs = p ∷ cs
kept-same false p cs = cs

------------------------------------------------------------------------
-- 2. One row, from the first requested key to the last

Won : Nat → Set → Set
Won m A = Bits m × (Route × A)

ahead : {m : Nat} → Bool → Maybe (Won m A) → Maybe (Won (suc m) A)
ahead b nothing        = nothing
ahead b (just (ρ , e)) = just ((b , ρ) , e)

-- With all keys read, a path that is left is the row's own.
nth : List (Path A) → Nat → Maybe (Won 0 A)
nth []                 k       = nothing
nth ((r , v , _) ∷ _)  zero    = just (tt , r , v)
nth (_ ∷ cs)           (suc k) = nth cs k

pick    : (m : Nat) → Decisions → Keys m → List (Path A) → Nat → Maybe (Won m A)
pickC   : Maybe Bool → (m : Nat) → Decisions → ID → Keys m → List (Path A) → Nat → Maybe (Won (suc m) A)
halves  : (m : Nat) → Decisions → ID → Keys m → List (Path A) → (left : List (Path A)) → (size k : Nat) → Maybe (Won (suc m) A)
pick-in : Bool → (m : Nat) → Decisions → ID → Keys m → List (Path A) → (left : List (Path A)) → (size k : Nat) → Maybe (Won (suc m) A)
pick zero    ε _        cs k = nth cs k
pick (suc m) ε (i , is) cs k = pickC (decided i ε) m ε i is cs k
pickC (just b) m ε i is cs k = ahead b (pick m ε is cs k)
pickC nothing  m ε i is cs k = halves m ε i is cs (kept i false cs) (total (kept i false cs)) k
halves m ε i is cs ls s k = pick-in (k < s) m ε i is cs ls s k
pick-in true  m ε i is cs ls s k = ahead false (pick m ((i , false) ∷ ε) is ls k)
pick-in false m ε i is cs ls s k = ahead true (pick m ((i , true) ∷ ε) is (kept i true cs) (k - s))

------------------------------------------------------------------------
-- 3. The number of successes whose first bits are given

count-from : (m : Nat) → Decisions → Keys m → List (Path A) → List Bool → Nat
count-at   : Maybe Bool → (m : Nat) → Decisions → ID → Keys m → List (Path A) → Bool → List Bool → Nat
if-same    : Bool → Nat → Nat
count-from m       ε ws       cs []      = total cs
count-from zero    ε ws       cs (_ ∷ _) = 0
count-from (suc m) ε (i , is) cs (b ∷ p) = count-at (decided i ε) m ε i is cs b p
count-at (just c) m ε i is cs b p = if-same (same-bit c b) (count-from m ε is cs p)
count-at nothing  m ε i is cs b p = count-from m ((i , b) ∷ ε) is (kept i b cs) p
if-same true  n = n
if-same false n = 0

------------------------------------------------------------------------
-- 4. What a caller uses

won-paths : (m : Nat) → Keys m → Nat → Decisions → Tree A → List (Path A)
won-paths m ws f δ t = paths m ws δ (ends f δ t)

selected : (m : Nat) → Keys m → Nat → Decisions → Tree A → Nat → Maybe (Won m A)
selected m ws f δ t = pick m δ ws (won-paths m ws f δ t)

counted : (m : Nat) → Keys m → Nat → Decisions → Tree A → List Bool → Nat
counted m ws f δ t = count-from m δ ws (won-paths m ws f δ t)
