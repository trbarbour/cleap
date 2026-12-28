{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31K, what the table means. For each identity, its row says how many sessions refer
-- to it and how many places it has (`Right.same`), no identity has two rows, and the total is
-- the sum of the rows. That is enough for the total to be CA30K's charge (`total-is-charge`).
-- Each operation on the table is right for what it does to the sessions.
module CA31K.Rows where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _==_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA13D.Arithmetic using (+-assoc ; +-comm)
open import CA14C.Program using (map)
open import CA14C.Project using () renaming (size to length)
open import Kics.Runtime using (_≤_ ; ≤-refl ; ≤-suc)
open import CA10E.Budgets using (≤-trans)
open import CA29I.Fresh using (All)
import CA29I.Pool as Each
open import CA28Q.Bounded using (Bounded)
open import CA30K.Pool
open import CA30K.Charge using (==-self ; ==-reads ; Alike ; Coherent ; content ; unknown ; Under)
open import CA31K.Table

private variable
  A : Set

------------------------------------------------------------------------
-- 1. What a table says of an identity, and what the sessions say

-- How many others refer to it, and its places
Says : Set
Says = Maybe (Nat × Nat)

pick : Bool → Nat × Nat → Says → Says
pick true  x r = just x
pick false x r = r

find : Nat → List Row → Says
find i []                = nothing
find i (row j n w ∷ rs) = pick (i == j) (n , w) (find i rs)

-- One session more refers to it. Its places are those of the last of them.
joined : Bool → Nat → Says → Says
joined false c r              = r
joined true  c nothing        = just (0 , c)
joined true  c (just (n , w)) = just (suc n , w)

asked : Nat → List (Tagged A) → Says
asked i []       = nothing
asked i (T ∷ Ts) = joined (is i (Tagged.entry T)) (charge-of T) (asked i Ts)

sum : List Row → Nat
sum []       = 0
sum (r ∷ rs) = Row.width r + sum rs

Distinct : List Row → Set
Distinct []       = ⊤
Distinct (r ∷ rs) = (find (Row.identity r) rs ≡ nothing) × Distinct rs

record Matches (Ts : List (Tagged A)) (rs : List Row) : Set where
  constructor matches
  field
    same : (i : Nat) → find i rs ≡ asked i Ts
    once : Distinct rs

record Right (Ts : List (Tagged A)) (t : Table) : Set where
  constructor right
  field
    rows-right : Matches Ts (Table.rows t)
    summed     : Table.total t ≡ sum (Table.rows t)
  open Matches rows-right public

nothing-yet : Right {A} [] no-rows
nothing-yet = right (matches (λ i → refl) tt) refl

------------------------------------------------------------------------
-- 2. One look answers what CA30K looks for among the sessions

there : Says → Bool
there nothing  = false
there (just _) = true

more-than-one : Says → Bool
more-than-one nothing        = false
more-than-one (just (n , _)) = two-or-more n

referred-is : (i : Nat) (Ts : List (Tagged A)) → referred i Ts ≡ there (asked i Ts)
referred-is i []       = refl
referred-is i (T ∷ Ts) = trans (cong (is i (Tagged.entry T) ||_) (referred-is i Ts)) (by (is i (Tagged.entry T)) (asked i Ts))
  where
  by : (b : Bool) (r : Says) → (b || there r) ≡ there (joined b (charge-of T) r)
  by false r        = refl
  by true  nothing  = refl
  by true  (just _) = refl

shared-in-is : (i : Nat) (rs : List Row) → shared-in i rs ≡ more-than-one (find i rs)
shared-in-is i []                = refl
shared-in-is i (row j n w ∷ rs) = by (i == j)
  where
  by : (b : Bool) → shared-in-if b i (row j n w) rs ≡ more-than-one (pick b (n , w) (find i rs))
  by true  = refl
  by false = shared-in-is i rs

more-joined : (c : Nat) (r : Says) → more-than-one (joined true c r) ≡ there r
more-joined c nothing  = refl
more-joined c (just _) = refl

shared-row-is : (T : Tagged A) (Ts : List (Tagged A)) (t : Table) → Right (T ∷ Ts) t → shared-row (Tagged.entry T) t ≡ has-other T Ts
shared-row-is (tagged S nothing)      Ts t R = refl
shared-row-is T@(tagged S (just i)) Ts t R =
  trans (shared-in-is i (Table.rows t)) (trans (cong more-than-one (Right.same R i))
    (trans (cong (λ b → more-than-one (joined b (charge-of T) (asked i Ts))) (==-self i)) (trans (more-joined (charge-of T) (asked i Ts)) (sym (referred-is i Ts)))))

nobody-has : (i : Nat) (Ts : List (Tagged A)) → referred i Ts ≡ false → asked i Ts ≡ nothing
nobody-has i Ts h = by (asked i Ts) (trans (sym (referred-is i Ts)) h)
  where
  by : (r : Says) → there r ≡ false → r ≡ nothing
  by nothing  h  = refl
  by (just _) ()

------------------------------------------------------------------------
-- 3. One reference less

lowered : Says → Says
lowered nothing            = nothing
lowered (just (zero , w))  = nothing
lowered (just (suc n , w)) = just (n , w)

last-width : Says → Nat
last-width nothing            = 0
last-width (just (zero , w))  = w
last-width (just (suc n , w)) = 0

private
  -- An identity that is found first is not found behind
  other : (i j : Nat) {x : Nat × Nat} {r : Says} → (i == j) ≡ false → pick (i == j) x r ≡ r
  other i j {x} {r} h = cong (λ b → pick b x r) h

  own : (i : Nat) {x : Nat × Nat} {r : Says} → pick (i == i) x r ≡ just x
  own i {x} {r} = cong (λ b → pick b x r) (==-self i)

  flipped : (i j : Nat) → (i == j) ≡ false → (j == i) ≡ false
  flipped i j h = trans (CA30K.Charge.==-flip j i) h

  push : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
  push a b c = trans (sym (+-assoc a b c)) (trans (cong (_+ c) (+-comm a b)) (+-assoc b a c))

less-other : (i j : Nat) (rs : List Row) → (j == i) ≡ false → find j (fst (less-in i rs)) ≡ find j rs
less-other i j []                h = refl
less-other i j (row k n w ∷ rs) h = by (i == k) refl n
  where
  by : (b : Bool) → (i == k) ≡ b → (n : Nat) → find j (fst (less-in-if b i (row k n w) rs)) ≡ find j (row k n w ∷ rs)
  by false e n = cong (pick (j == k) (n , w)) (less-other i j rs h)
  by true  e n with ==-reads i k e
  by true  e zero    | refl = sym (other j i h)
  by true  e (suc n) | refl = trans (other j i h) (sym (other j i h))

less-same : (i : Nat) (rs : List Row) → Distinct rs → find i (fst (less-in i rs)) ≡ lowered (find i rs)
less-same i []                d        = refl
less-same i (row k n w ∷ rs) (d , ds) = by (i == k) refl n
  where
  by : (b : Bool) → (i == k) ≡ b → (n : Nat) → find i (fst (less-in-if b i (row k n w) rs)) ≡ lowered (pick b (n , w) (find i rs))
  by false e n       = trans (other i k e) (less-same i rs ds)
  by true  e zero    = subst (λ j → find j rs ≡ nothing) (sym (==-reads i k e)) d
  by true  e (suc n) = cong (λ b → pick b (n , w) (find i rs)) e

less-distinct : (i : Nat) (rs : List Row) → Distinct rs → Distinct (fst (less-in i rs))
less-distinct i []                d        = tt
less-distinct i (row k n w ∷ rs) (d , ds) = by (i == k) refl n
  where
  by : (b : Bool) → (i == k) ≡ b → (n : Nat) → Distinct (fst (less-in-if b i (row k n w) rs))
  by false e n       = trans (less-other i k rs (flipped i k e)) d , less-distinct i rs ds
  by true  e zero    = ds
  by true  e (suc n) = d , ds

less-sum : (i : Nat) (rs : List Row) → sum rs ≡ snd (less-in i rs) + sum (fst (less-in i rs))
less-sum i []                = refl
less-sum i (row k n w ∷ rs) = by (i == k) n
  where
  by : (b : Bool) (n : Nat) → w + sum rs ≡ snd (less-in-if b i (row k n w) rs) + sum (fst (less-in-if b i (row k n w) rs))
  by true  zero    = refl
  by true  (suc n) = refl
  by false n       = trans (cong (w +_) (less-sum i rs)) (push w (snd (less-in i rs)) (sum (fst (less-in i rs))))

less-gives : (i : Nat) (rs : List Row) → snd (less-in i rs) ≡ last-width (find i rs)
less-gives i []                = refl
less-gives i (row k n w ∷ rs) = by (i == k) n
  where
  by : (b : Bool) (n : Nat) → snd (less-in-if b i (row k n w) rs) ≡ last-width (pick b (n , w) (find i rs))
  by true  zero    = refl
  by true  (suc n) = refl
  by false n       = less-gives i rs

private
  lowered-joined : (c : Nat) (r : Says) → lowered (joined true c r) ≡ r
  lowered-joined c nothing  = refl
  lowered-joined c (just _) = refl

  last-joined : (c : Nat) (r : Says) → last-width (joined true c r) ≡ if-first (there r) c
  last-joined c nothing  = refl
  last-joined c (just _) = refl

less-matches : (S : Each.Live A) (i : Nat) (Ts : List (Tagged A)) (rs : List Row) → Matches (tagged S (just i) ∷ Ts) rs → Matches Ts (fst (less-in i rs))
less-matches S i Ts rs (matches h d) = matches (λ j → by j (j == i) refl) (less-distinct i rs d)
  where
  c = Each.charge-of S
  by : (j : Nat) (b : Bool) → (j == i) ≡ b → find j (fst (less-in i rs)) ≡ asked j Ts
  by j false e = trans (less-other i j rs e) (trans (h j) (cong (λ b → joined b c (asked j Ts)) e))
  by j true  e with ==-reads j i e
  ... | refl = trans (less-same i rs d) (trans (cong lowered (trans (h i) (cong (λ b → joined b c (asked i Ts)) e))) (lowered-joined c (asked i Ts)))

less-is : (S : Each.Live A) (i : Nat) (Ts : List (Tagged A)) (rs : List Row) → Matches (tagged S (just i) ∷ Ts) rs → snd (less-in i rs) ≡ if-first (referred i Ts) (Each.charge-of S)
less-is S i Ts rs (matches h d) =
  trans (less-gives i rs) (trans (cong last-width (trans (h i) (cong (λ b → joined b c (asked i Ts)) (==-self i)))) (trans (last-joined c (asked i Ts)) (cong (λ b → if-first b c) (sym (referred-is i Ts)))))
  where c = Each.charge-of S

------------------------------------------------------------------------
-- 4. So the total is the charge

no-more : (rs : List Row) → ((i : Nat) → find i rs ≡ nothing) → sum rs ≡ 0
no-more []                h = refl
no-more (row j n w ∷ rs) h with trans (sym (own j)) (h j)
... | ()

sum-is-charge : (Ts : List (Tagged A)) (rs : List Row) → Matches Ts rs → sum rs ≡ charge Ts
sum-is-charge []                        rs (matches h d) = no-more rs h
sum-is-charge (tagged S nothing ∷ Ts)  rs (matches h d) = sum-is-charge Ts rs (matches h d)
sum-is-charge (tagged S (just i) ∷ Ts) rs M              =
  trans (less-sum i rs) (trans (cong (_+ sum (fst (less-in i rs))) (less-is S i Ts rs M)) (cong (if-first (referred i Ts) (Each.charge-of S) +_) (sum-is-charge Ts (fst (less-in i rs)) (less-matches S i Ts rs M))))

total-is-charge : (Ts : List (Tagged A)) (t : Table) → Right Ts t → Table.total t ≡ charge Ts
total-is-charge Ts t (right M s) = trans s (sum-is-charge Ts (Table.rows t) M)

-- There are at most as many rows as references. Each operation goes through the rows once.
less-length : (i : Nat) (rs : List Row) → length rs ≤ suc (length (fst (less-in i rs)))
less-length i []                = tt
less-length i (row k n w ∷ rs) = by (i == k) n
  where
  by : (b : Bool) (n : Nat) → length rs ≤ length (fst (less-in-if b i (row k n w) rs))
  by true  zero    = ≤-refl (length rs)
  by true  (suc n) = ≤-suc (length rs) (length rs) (≤-refl (length rs))
  by false n       = less-length i rs

rows-few : (Ts : List (Tagged A)) (rs : List Row) → Matches Ts rs → length rs ≤ references Ts
rows-few []                        []                (matches h d) = tt
rows-few []                        (row j n w ∷ rs) (matches h d) with trans (sym (own j)) (h j)
... | ()
rows-few (tagged S nothing ∷ Ts)  rs (matches h d) = rows-few Ts rs (matches h d)
rows-few (tagged S (just i) ∷ Ts) rs M              =
  ≤-trans (length rs) (suc (length (fst (less-in i rs)))) (suc (references Ts)) (less-length i rs) (rows-few Ts (fst (less-in i rs)) (less-matches S i Ts rs M))

------------------------------------------------------------------------
-- 5. Each operation is right

private
  take-off : (a b : Nat) → (a + b) - a ≡ b
  take-off zero    b = refl
  take-off (suc a) b = take-off a b

  taken-off : {t w r : Nat} → t ≡ w + r → t - w ≡ r
  taken-off {w = w} {r} refl = take-off w r

less-right : (T : Tagged A) (Ts : List (Tagged A)) (t : Table) → Right (T ∷ Ts) t → Right Ts (less (Tagged.entry T) t)
less-right (tagged S nothing)  Ts t            (right (matches h d) s) = right (matches h d) s
less-right (tagged S (just i)) Ts (table rs t) (right M s)             = right (less-matches S i Ts rs M) (taken-off (trans s (less-sum i rs)))

raised : Says → Says
raised nothing        = nothing
raised (just (n , w)) = just (suc n , w)

again-other : (i j : Nat) (rs : List Row) → (j == i) ≡ false → find j (again-in i rs) ≡ find j rs
again-other i j []                h = refl
again-other i j (row k n w ∷ rs) h = by (i == k) refl
  where
  by : (b : Bool) → (i == k) ≡ b → find j (again-in-if b i (row k n w) rs) ≡ find j (row k n w ∷ rs)
  by false e = cong (pick (j == k) (n , w)) (again-other i j rs h)
  by true  e with ==-reads i k e
  ... | refl = trans (other j i h) (sym (other j i h))

again-same : (i : Nat) (rs : List Row) → find i (again-in i rs) ≡ raised (find i rs)
again-same i []                = refl
again-same i (row k n w ∷ rs) = by (i == k) refl
  where
  by : (b : Bool) → (i == k) ≡ b → find i (again-in-if b i (row k n w) rs) ≡ raised (pick b (n , w) (find i rs))
  by false e = trans (other i k e) (again-same i rs)
  by true  e = cong (λ b → pick b (suc n , w) (find i rs)) e

again-distinct : (i : Nat) (rs : List Row) → Distinct rs → Distinct (again-in i rs)
again-distinct i []                d        = tt
again-distinct i (row k n w ∷ rs) (d , ds) = by (i == k) refl
  where
  by : (b : Bool) → (i == k) ≡ b → Distinct (again-in-if b i (row k n w) rs)
  by false e = trans (again-other i k rs (flipped i k e)) d , again-distinct i rs ds
  by true  e = d , ds

again-sum : (i : Nat) (rs : List Row) → sum (again-in i rs) ≡ sum rs
again-sum i []                = refl
again-sum i (row k n w ∷ rs) = by (i == k)
  where
  by : (b : Bool) → sum (again-in-if b i (row k n w) rs) ≡ w + sum rs
  by true  = refl
  by false = cong (w +_) (again-sum i rs)

-- A second session with the entry of the first one
again-right : (S S′ : Each.Live A) (e : Maybe Nat) (Ts : List (Tagged A)) (t : Table) → Right (tagged S e ∷ Ts) t → Right (tagged S′ e ∷ tagged S e ∷ Ts) (again e t)
again-right S S′ nothing  Ts t            (right (matches h d) s) = right (matches h d) s
again-right S S′ (just i) Ts (table rs t) (right (matches h d) s) = right (matches (λ j → by j (j == i) refl) (again-distinct i rs d)) (trans s (sym (again-sum i rs)))
  where
  c  = Each.charge-of S
  c′ = Each.charge-of S′
  twice : (r : Says) → raised (joined true c r) ≡ joined true c′ (joined true c r)
  twice nothing  = refl
  twice (just _) = refl
  by : (j : Nat) (b : Bool) → (j == i) ≡ b → find j (again-in i rs) ≡ joined (j == i) c′ (joined (j == i) c (asked j Ts))
  by j false e = trans (again-other i j rs e) (trans (h j) (sym (cong (λ b → joined b c′ (joined (j == i) c (asked j Ts))) e)))
  by j true  e with ==-reads j i e
  ... | refl = trans (again-same i rs) (trans (cong raised (h i)) (trans (cong (λ b → raised (joined b c (asked i Ts))) e) (trans (twice (asked i Ts)) (sym (cong (λ b → joined b c′ (joined b c (asked i Ts))) e)))))

entered-right : (S : Each.Live A) (i : Nat) (Ts : List (Tagged A)) (t : Table) → All (Under i) Ts → Right Ts t → Right (tagged S (just i) ∷ Ts) (entered i (Each.charge-of S) t)
entered-right S i Ts (table rs t) u (right (matches h d) s) = right (matches (λ j → by j (j == i) refl) (trans (h i) free , d)) (cong (Each.charge-of S +_) s)
  where
  c = Each.charge-of S
  free : asked i Ts ≡ nothing
  free = nobody-has i Ts (unknown i Ts u)
  by : (j : Nat) (b : Bool) → (j == i) ≡ b → pick b (0 , c) (find j rs) ≡ joined b c (asked j Ts)
  by j false e = h j
  by j true  e with ==-reads j i e
  ... | refl = sym (cong (joined true c) free)

-- Entries that are given up by all
unless : Bool → Says → Says
unless true  r = nothing
unless false r = r

private
  unless-nothing : (b : Bool) → unless b nothing ≡ nothing
  unless-nothing true  = refl
  unless-nothing false = refl

without-find : (ns : List Nat) (j : Nat) (rs : List Row) → find j (fst (without-in ns rs)) ≡ unless (among j ns) (find j rs)
without-find ns j []                = sym (unless-nothing (among j ns))
without-find ns j (row k n w ∷ rs) = by (among k ns) refl (j == k) refl
  where
  by : (a : Bool) → among k ns ≡ a → (b : Bool) → (j == k) ≡ b → find j (fst (without-in-if a (row k n w) (without-in ns rs))) ≡ unless (among j ns) (pick b (n , w) (find j rs))
  by true  a false e = without-find ns j rs
  by true  a true  e = trans (without-find ns j rs) (trans (cong (λ b → unless b (find j rs)) gone) (sym (cong (λ b → unless b (just (n , w))) gone)))
    where
    gone : among j ns ≡ true
    gone = subst (λ i → among i ns ≡ true) (sym (==-reads j k e)) a
  by false a false e = trans (other j k e) (without-find ns j rs)
  by false a true  e = trans (cong (λ b → pick b (n , w) (find j (fst (without-in ns rs)))) e) (sym (cong (λ b → unless b (just (n , w))) (subst (λ i → among i ns ≡ false) (sym (==-reads j k e)) a)))

without-distinct : (ns : List Nat) (rs : List Row) → Distinct rs → Distinct (fst (without-in ns rs))
without-distinct ns []                d        = tt
without-distinct ns (row k n w ∷ rs) (d , ds) = by (among k ns)
  where
  by : (a : Bool) → Distinct (fst (without-in-if a (row k n w) (without-in ns rs)))
  by true  = without-distinct ns rs ds
  by false = trans (without-find ns k rs) (trans (cong (unless (among k ns)) d) (unless-nothing (among k ns))) , without-distinct ns rs ds

without-sum : (ns : List Nat) (rs : List Row) → sum rs ≡ snd (without-in ns rs) + sum (fst (without-in ns rs))
without-sum ns []                = refl
without-sum ns (row k n w ∷ rs) = by (among k ns)
  where
  W = snd (without-in ns rs)
  Z = sum (fst (without-in ns rs))
  by : (a : Bool) → w + sum rs ≡ snd (without-in-if a (row k n w) (without-in ns rs)) + sum (fst (without-in-if a (row k n w) (without-in ns rs)))
  by true  = trans (cong (w +_) (without-sum ns rs)) (sym (+-assoc w W Z))
  by false = trans (cong (w +_) (without-sum ns rs)) (push w W Z)

emptied-asked : (ns : List Nat) (j : Nat) (Ts : List (Tagged A)) → asked j (map (emptied ns) Ts) ≡ unless (among j ns) (asked j Ts)
emptied-asked ns j []                            = sym (unless-nothing (among j ns))
emptied-asked ns j (tagged S nothing ∷ Ts)      = emptied-asked ns j Ts
emptied-asked ns j (T@(tagged S (just k)) ∷ Ts) = by (among k ns) refl (j == k) refl
  where
  c = charge-of T
  by : (a : Bool) → among k ns ≡ a → (b : Bool) → (j == k) ≡ b → joined (is j (Tagged.entry (emptied-if a T))) (charge-of (emptied-if a T)) (asked j (map (emptied ns) Ts)) ≡ unless (among j ns) (joined b c (asked j Ts))
  by true  a false e = emptied-asked ns j Ts
  by true  a true  e = trans (emptied-asked ns j Ts) (trans (cong (λ b → unless b (asked j Ts)) gone) (sym (cong (λ b → unless b (joined true c (asked j Ts))) gone)))
    where
    gone : among j ns ≡ true
    gone = subst (λ i → among i ns ≡ true) (sym (==-reads j k e)) a
  by false a false e = trans (cong (λ b → joined b c (asked j (map (emptied ns) Ts))) e) (emptied-asked ns j Ts)
  by false a true  e = trans (cong (λ b → joined b c (asked j (map (emptied ns) Ts))) e) (trans (cong (joined true c) (trans (emptied-asked ns j Ts) (cong (λ b → unless b (asked j Ts)) stays-in))) (sym (cong (λ b → unless b (joined true c (asked j Ts))) stays-in)))
    where
    stays-in : among j ns ≡ false
    stays-in = subst (λ i → among i ns ≡ false) (sym (==-reads j k e)) a

without-right : (ns : List Nat) (Ts : List (Tagged A)) (t : Table) → Right Ts t → Right (map (emptied ns) Ts) (without ns t)
without-right ns Ts (table rs t) (right (matches h d) s) =
  right (matches (λ j → trans (without-find ns j rs) (trans (cong (unless (among j ns)) (h j)) (sym (emptied-asked ns j Ts)))) (without-distinct ns rs d)) (taken-off (trans s (without-sum ns rs)))

------------------------------------------------------------------------
-- 6. The order of the sessions doesn't matter

private
  swap : (a b : Bool) (c d : Nat) (r : Says) → (a ≡ true → b ≡ true → c ≡ d) → joined a c (joined b d r) ≡ joined b d (joined a c r)
  swap false b     c d r        h = refl
  swap true  false c d r        h = refl
  swap true  true  c d nothing  h = cong (λ w → just (1 , w)) (sym (h refl refl))
  swap true  true  c d (just _) h = refl

  is-just : (i : Nat) (e : Maybe Nat) → is i e ≡ true → e ≡ just i
  is-just i nothing  ()
  is-just i (just j) h = cong just (sym (==-reads i j h))

  same-charge : (T U : Tagged A) → content T ≡ content U → charge-of T ≡ charge-of U
  same-charge (tagged (live _ _ _) _) (tagged (live _ _ _) _) h = cong (λ c → Bounded.used (snd c)) h

swap-asked : (i : Nat) (S T : Tagged A) (Ts : List (Tagged A)) → Alike S T → asked i (S ∷ T ∷ Ts) ≡ asked i (T ∷ S ∷ Ts)
swap-asked i S T Ts h = swap (is i (Tagged.entry S)) (is i (Tagged.entry T)) (charge-of S) (charge-of T) (asked i Ts) (λ a b → same-charge S T (h i (is-just i (Tagged.entry S) a) (is-just i (Tagged.entry T) b)))

Same-asked : List (Tagged A) → Maybe (Tagged A × List (Tagged A)) → Set
Same-asked all nothing         = ⊤
Same-asked all (just (T , Ts)) = (i : Nat) → asked i all ≡ asked i (T ∷ Ts)

taken-asked : (n : Nat) (all : List (Tagged A)) → Coherent all → Same-asked all (taken name-of n all)
taken-asked n []       h        = tt
taken-asked n (S ∷ Ss) (h , hs) = by (n == name-of S)
  where
  put : (r : Maybe (Tagged _ × List (Tagged _))) → CA29I.Fresh.All-found (Alike S) r → Same-asked Ss r → Same-asked (S ∷ Ss) (beside S r)
  put nothing         _        _ = tt
  put (just (T , Ts)) (g , gs) R = λ i → trans (cong (joined (is i (Tagged.entry S)) (charge-of S)) (R i)) (swap-asked i S T Ts g)
  by : (b : Bool) → Same-asked (S ∷ Ss) (Each.taken-if b name-of n S Ss)
  by true  = λ i → refl
  by false = put (taken name-of n Ss) (CA29I.Fresh.taken-all (Alike S) name-of n Ss h) (taken-asked n Ss hs)

reorder : (all : List (Tagged A)) (T : Tagged A) (Ts : List (Tagged A)) (t : Table) → ((i : Nat) → asked i all ≡ asked i (T ∷ Ts)) → Right all t → Right (T ∷ Ts) t
reorder all T Ts t g (right (matches h d) s) = right (matches (λ i → trans (h i) (g i)) d) s
