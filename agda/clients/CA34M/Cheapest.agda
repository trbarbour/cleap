{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34M, numbers only: all schedules of D transitions by pages of 1 to L.
--
--   `no-cheaper`    none needs less credit than CA33M's `least`;
--   `cheapest`, `only-these`   it needs just that if and only if its last page has min(D, L) transitions;
--   `any-before`    what comes before that last page may be any schedule;
--   `no-fewer`      none has fewer pages than `lengths`;
--   `first-within`  in none of the least credit is the first page longer than `first-most`, also if it has
--                   more pages than are needed;
--   `early-is`      `early` has the least credit, the fewest pages, and that first page.
module CA34M.Cheapest where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_; ≤-refl)
open import Agda.Builtin.Nat using (_-_; _<_; _*_)
open import CA11F.Machine using (length)
open import CA19J.Runs using (≤-trans; ≤-both; ≤-antisym; +-zero; +-suc; one-too-many)
open import CA21D.Checking using (smaller)
open import CA29K.Room using (larger)
open import CA33M.Planning
open import CA33M.Lengths
open import CA34M.Schedules

-- All pages but the last
firsts : List Nat → List Nat
firsts []           = []
firsts (_ ∷ [])     = []
firsts (n ∷ m ∷ ns) = n ∷ firsts (m ∷ ns)

apart : (n : Nat) (ns : List Nat) → (n ∷ ns ≡ firsts (n ∷ ns) ++ (last (n ∷ ns) ∷ [])) × (total (firsts (n ∷ ns)) ≡ before (n ∷ ns))
apart n []       = refl , refl
apart n (m ∷ ns) = cong (n ∷_) (fst (apart m ns)) , cong (n +_) (snd (apart m ns))

Fits : (longest : Nat) → List Nat → Set
Fits L []       = ⊤
Fits L (n ∷ ns) = (1 ≤ n) × ((n ≤ L) × Fits L ns)

record Schedule (D L : Nat) (ns : List Nat) : Set where
  constructor schedule
  field
    fits : Fits L ns
    sum  : total ns ≡ D

last-some : {L : Nat} (n : Nat) (ns : List Nat) → Fits L (n ∷ ns) → 1 ≤ last (n ∷ ns)
last-some n []       (p , _)       = p
last-some n (m ∷ ns) (_ , (_ , f)) = last-some m ns f

private
  subst₂ : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → a ≤ b → a′ ≤ b′
  subst₂ refl refl p = p

  two-parts : (ns : List Nat) → before ns + last ns ≡ total ns
  two-parts []           = refl
  two-parts (n ∷ [])     = sym (+-zero n)
  two-parts (n ∷ m ∷ ns) = trans (assoc n (before (m ∷ ns)) (last (m ∷ ns))) (cong (n +_) (two-parts (m ∷ ns)))

  last-fits : (L : Nat) (ns : List Nat) → Fits L ns → last ns ≤ L
  last-fits L []           f             = tt
  last-fits L (n ∷ [])     (_ , (p , _)) = p
  last-fits L (n ∷ m ∷ ns) (_ , (_ , f)) = last-fits L (m ∷ ns) f

  least-credit : Nat → Nat → Nat → Nat
  least-credit T D L = Needs.credit (least T D L)

module _ {D L : Nat} {ns : List Nat} (s : Schedule D L ns) where
  open Schedule s

  parts : before ns + last ns ≡ D
  parts = trans (two-parts ns) sum

  last-within : last ns ≤ smaller D L
  last-within = smaller-most D L (last ns) (subst (last ns ≤_) parts (up-from (before ns) (last ns))) (last-fits L ns fits)

  private
    -- T + (T + before ns), written out for a schedule that isn't empty
    with-last : 1 ≤ D → (T : Nat) → replay T ns ≡ T + (T + before ns)
    with-last p T = by ns sum
      where
      by : (ns : List Nat) → total ns ≡ D → replay T ns ≡ T + (T + before ns)
      by []       e = ⊥-elim (subst (1 ≤_) (sym e) p)
      by (_ ∷ _) e = refl

    to-D : (T : Nat) → (T + before ns) + last ns ≡ T + D
    to-D T = trans (assoc T (before ns) (last ns)) (cong (T +_) parts)

  no-cheaper : 1 ≤ D → (T : Nat) → least-credit T D L ≤ replay T ns
  no-cheaper p T = subst (least-credit T D L ≤_) (sym (with-last p T)) (on-left T {larger T ((T + D) - L)} {T + before ns}
    (larger-least T ((T + D) - L) (T + before ns) (up-to T (before ns))
      (minus-least (T + D) L (T + before ns) (subst (_≤ (T + before ns) + L) (to-D T) (on-left (T + before ns) {last ns} {L} (last-fits L ns fits))))))

  cheapest : 1 ≤ D → last ns ≡ smaller D L → (T : Nat) → replay T ns ≡ least-credit T D L
  cheapest p e T = ≤-antisym (replay T ns) (least-credit T D L) (subst (_≤ least-credit T D L) (sym (with-last p T)) (on-left T {T + before ns} {larger T ((T + D) - L)} (by (L < D) refl))) (no-cheaper p T)
    where
    M = larger T ((T + D) - L)
    by : (b : Bool) → (L < D) ≡ b → T + before ns ≤ M
    -- The last page is a full one.
    by true  i = ≤-trans (T + before ns) ((T + D) - L) M (off-left L (subst₂ (trans (sym (to-D T)) (trans (cong ((T + before ns) +_) full) (comm (T + before ns) L))) (comm ((T + D) - L) L) (minus-covers (T + D) L))) (snd (larger-is T ((T + D) - L)))
      where
      L≤D : L ≤ D
      L≤D = ≤-trans L (suc L) D (up-from 1 L) (is-below L D i)
      full : last ns ≡ L
      full = trans e (≤-antisym (smaller D L) L (snd (smaller-of D L)) (smaller-most D L L L≤D (≤-refl L)))
    -- It is the only one.
    by false i = ≤-trans (T + before ns) (T + 0) M (on-left T {before ns} {0} none) (subst (_≤ M) (sym (+-zero T)) (fst (larger-is T ((T + D) - L))))
      where
      all : D ≤ last ns
      all = subst (D ≤_) (sym e) (smaller-most D L D (≤-refl D) (isn't-below L D i))
      none : before ns ≤ 0
      none = off-left (last ns) (subst₂ (trans (sym parts) (comm (before ns) (last ns))) (sym (+-zero (last ns))) all)

  only-these : 1 ≤ D → (T : Nat) → replay T ns ≤ least-credit T D L → last ns ≡ smaller D L
  only-these p T q = ≤-antisym (last ns) (smaller D L) last-within (by (T < ((T + D) - L)) refl)
    where
    M = larger T ((T + D) - L)
    small : T + before ns ≤ M
    small = off-left T (subst (_≤ T + M) (with-last p T) q)
    by : (b : Bool) → (T < ((T + D) - L)) ≡ b → smaller D L ≤ last ns
    by true i = ≤-trans (smaller D L) L (last ns) (snd (smaller-of D L)) (off-left (T + before ns)
        (subst ((T + before ns) + L ≤_) (trans (minus-is (T + D) L L≤) (sym (to-D T))) (on-right L {T + before ns} {(T + D) - L} (≤-trans (T + before ns) M ((T + D) - L) small (larger-least T ((T + D) - L) ((T + D) - L) T≤ (≤-refl ((T + D) - L)))))))
      where
      T≤ : T ≤ (T + D) - L
      T≤ = ≤-trans T (suc T) ((T + D) - L) (up-from 1 T) (is-below T ((T + D) - L) i)
      -- Something is left of T + D.
      left-of : (a b : Nat) → 1 ≤ a - b → b ≤ a
      left-of a       zero    p = tt
      left-of zero    (suc b) ()
      left-of (suc a) (suc b) p = left-of a b p
      L≤ : L ≤ T + D
      L≤ = left-of (T + D) L (≤-trans 1 (suc T) ((T + D) - L) tt (is-below T ((T + D) - L) i))
    by false i = ≤-trans (smaller D L) D (last ns) (fst (smaller-of D L)) (subst (_≤ last ns) parts (on-right (last ns) {before ns} {0} none))
      where
      none : before ns ≤ 0
      none = off-left T (subst (T + before ns ≤_) (sym (+-zero T)) (≤-trans (T + before ns) M T small (larger-least T ((T + D) - L) T (≤-refl T) (isn't-below T ((T + D) - L) i))))

  -- Whatever the lengths are, they need so many pages.
  no-fewer : 1 ≤ L → length (lengths D L) ≤ length ns
  no-fewer q = fewest D L (length ns) q (subst (_≤ length ns * L) sum (by ns fits))
    where
    by : (ns : List Nat) → Fits L ns → total ns ≤ length ns * L
    by []       f             = tt
    by (n ∷ ns) (_ , (p , f)) = ≤-both n L (total ns) (length ns * L) p (by ns f)

  first-within : last ns ≡ smaller D L → first ns ≤ first-most D L
  first-within e with L < D in i
  ... | false = subst (first ns ≤_) sum (by ns)
    where
    by : (ns : List Nat) → first ns ≤ total ns
    by []       = tt
    by (n ∷ ns) = up-to n (total ns)
  ... | true = by ns fits parts full
    where
    L≤D : L ≤ D
    L≤D = ≤-trans L (suc L) D (up-from 1 L) (is-below L D i)
    full : last ns ≡ L
    full = trans e (≤-antisym (smaller D L) L (snd (smaller-of D L)) (smaller-most D L L L≤D (≤-refl L)))
    by : (ns : List Nat) → Fits L ns → before ns + last ns ≡ D → last ns ≡ L → first ns ≤ smaller (D - L) L
    by []           f             j l = tt
    by (n ∷ [])     f             j l = ⊥-elim (one-too-many L (subst (suc L ≤_) (trans (sym j) l) (is-below L D i)))
    by (n ∷ m ∷ ns) (_ , (p , _)) j l = smaller-most (D - L) L n (≤-trans n (n + before (m ∷ ns)) (D - L) (up-to n (before (m ∷ ns)))
      (off-left L (subst₂ (trans (sym j) (trans (cong ((n + before (m ∷ ns)) +_) l) (comm (n + before (m ∷ ns)) L))) (comm (D - L) L) (minus-covers D L)))) p

------------------------------------------------------------------------
-- The full page at the end, after any others

any-before : (D L : Nat) (ms : List Nat) → 1 ≤ L → L ≤ D → Schedule (D - L) L ms
           → Schedule D L (ms ++ (L ∷ [])) × (last (ms ++ (L ∷ [])) ≡ smaller D L)
any-before D L ms p q (schedule f s) = schedule (all ms f) (trans (sums ms) (trans (cong (_+ L) s) (minus-is D L q)))
  , trans (at-end ms) (≤-antisym L (smaller D L) (smaller-most D L L q (≤-refl L)) (snd (smaller-of D L)))
  where
  all : (ms : List Nat) → Fits L ms → Fits L (ms ++ (L ∷ []))
  all []       f             = p , (≤-refl L , tt)
  all (m ∷ ms) (a , (b , f)) = a , (b , all ms f)
  sums : (ms : List Nat) → total (ms ++ (L ∷ [])) ≡ total ms + L
  sums []       = +-zero L
  sums (m ∷ ms) = trans (cong (m +_) (sums ms)) (sym (assoc m (total ms) L))
  at-end : (ms : List Nat) → last (ms ++ (L ∷ [])) ≡ L
  at-end []            = refl
  at-end (m ∷ [])      = refl
  at-end (m ∷ m′ ∷ ms) = at-end (m′ ∷ ms)

------------------------------------------------------------------------
-- CA33M's lengths, and the ones with a long first page

private
  full-fits : (k L : Nat) → 1 ≤ L → Fits L (full-pages k L)
  full-fits zero    L p = tt
  full-fits (suc k) L p = p , (≤-refl L , full-fits k L p)

  full-total : (k L : Nat) → total (full-pages k L) ≡ k * L
  full-total zero    L = refl
  full-total (suc k) L = cong (L +_) (full-total k L)

  full-last : (n k L : Nat) → last (n ∷ full-pages (suc k) L) ≡ L
  full-last n zero    L = refl
  full-last n (suc k) L = full-last L k L

lengths-are : (D L : Nat) → 1 ≤ L → Schedule D L (lengths D L) × (last (lengths D L) ≡ smaller D L)
lengths-are zero      L p = schedule tt refl , ≤-antisym 0 (smaller 0 L) tt (fst (smaller-of 0 L))
lengths-are D@(suc _) L p = by (shape D L tt p)
  where
  by : Shape D L (lengths D L) → Schedule D L (lengths D L) × (last (lengths D L) ≡ smaller D L)
  by (shape-of r k i s a u) = is , subst (λ ns → last ns ≡ smaller D L) (sym i) (at-end k s)
    where
    is : Schedule D L (lengths D L)
    is = subst (Schedule D L) (sym i) (schedule (a , (u , full-fits k L p)) (trans (cong (r +_) (full-total k L)) s))
    at-end : (k : Nat) → r + k * L ≡ D → last (r ∷ full-pages k L) ≡ smaller D L
    at-end zero    s = ≤-antisym r (smaller D L) (smaller-most D L r (subst (r ≤_) s (up-to r 0)) u) (subst (smaller D L ≤_) (trans (sym s) (+-zero r)) (fst (smaller-of D L)))
    at-end (suc k) s = trans (full-last r k L) (≤-antisym L (smaller D L) (smaller-most D L L (subst (L ≤_) s (≤-trans L (L + k * L) (r + (L + k * L)) (up-to L (k * L)) (up-from r (L + k * L)))) (≤-refl L)) (snd (smaller-of D L)))

record Early (D L : Nat) (ns : List Nat) : Set where
  field
    is        : Schedule D L ns
    full-last-page : last ns ≡ smaller D L          -- so it needs the least credit
    as-few    : length ns ≡ length (lengths D L)
    long      : first ns ≡ first-most D L

early-is : (D L : Nat) → 1 ≤ L → Early D L (early D L)
early-is D L@(suc _) p with (L + L) < D in i
... | true = record
  { is = here ; full-last-page = trans at-end (≤-antisym L (smaller D L) (smaller-most D L L L≤D (≤-refl L)) (snd (smaller-of D L)))
  ; as-few = ≤-antisym (length (L ∷ rest)) (length (lengths D L)) few (no-fewer here p)
  ; long = long }
  where
  rest = lengths (D - L) L
  L≤2L : L ≤ L + L
  L≤2L = up-to L L
  2L<D : suc (L + L) ≤ D
  2L<D = is-below (L + L) D i
  L≤D : L ≤ D
  L≤D = ≤-trans L (L + L) D L≤2L (≤-trans (L + L) (suc (L + L)) D (up-from 1 (L + L)) 2L<D)
  D-is : L + (D - L) ≡ D
  D-is = trans (comm L (D - L)) (minus-is D L L≤D)
  L<rest : suc L ≤ D - L
  L<rest = off-left L (subst (L + suc L ≤_) (sym D-is) (subst (_≤ D) (sym (+-suc L L)) 2L<D))
  then-on = lengths-are (D - L) L p
  here : Schedule D L (L ∷ rest)
  here = schedule (p , (≤-refl L , Schedule.fits (fst then-on))) (trans (cong (L +_) (Schedule.sum (fst then-on))) D-is)
  L≤rest : L ≤ D - L
  L≤rest = ≤-trans L (suc L) (D - L) (up-from 1 L) L<rest
  at-end : last (L ∷ rest) ≡ L
  at-end = by rest (Schedule.sum (fst then-on)) (trans (snd then-on) (≤-antisym (smaller (D - L) L) L (snd (smaller-of (D - L) L)) (smaller-most (D - L) L L L≤rest (≤-refl L))))
    where
    by : (ns : List Nat) → total ns ≡ D - L → last ns ≡ L → last (L ∷ ns) ≡ L
    by []      e l = refl
    by (_ ∷ _) e l = l
  -- One page less than for D is enough for the rest.
  few : suc (length rest) ≤ length (lengths D L)
  few = by (length (lengths D L)) (covered (fst (lengths-are D L p)))
    where
    covered : Schedule D L (lengths D L) → D ≤ length (lengths D L) * L
    covered (schedule f s) = subst (_≤ length (lengths D L) * L) s (each (lengths D L) f)
      where
      each : (ns : List Nat) → Fits L ns → total ns ≤ length ns * L
      each []       f             = tt
      each (n ∷ ns) (_ , (p , f)) = ≤-both n L (total ns) (length ns * L) p (each ns f)
    by : (m : Nat) → D ≤ m * L → suc (length rest) ≤ m
    by zero    q = ⊥-elim (one-too-many 0 (≤-trans 1 D 0 (≤-trans 1 L D p L≤D) q))
    by (suc m) q = fewest (D - L) L m p (minus-least D L (m * L) (subst (D ≤_) (comm L (m * L)) q))
  long : L ≡ first-most D L
  long with L < D in j
  ... | true  = ≤-antisym L (smaller (D - L) L) (smaller-most (D - L) L L L≤rest (≤-refl L)) (snd (smaller-of (D - L) L))
  ... | false = ⊥-elim (one-too-many (L + L) (≤-trans (suc (L + L)) D (L + L) 2L<D (≤-trans D L (L + L) (isn't-below L D j) L≤2L)))
... | false = record { is = fst at ; full-last-page = snd at ; as-few = refl ; long = ≤-antisym (first (lengths D L)) (first-most D L) (first-within (fst at) (snd at)) (by (lengths D L) (fst at) (snd at) two) }
  where
  at = lengths-are D L p
  two : length (lengths D L) ≤ 2
  two = fewest D L 2 p (subst (D ≤_) (cong (L +_) (sym (+-zero L))) (isn't-below (L + L) D i))
  by : (ns : List Nat) → Schedule D L ns → last ns ≡ smaller D L → length ns ≤ 2 → first-most D L ≤ first ns
  by [] (schedule f refl) l q = tt
  by (n ∷ []) (schedule (a , (u , _)) refl) l q with L < (n + 0) in j
  ... | false = subst (_≤ n) (sym (+-zero n)) (≤-refl n)
  ... | true  = ⊥-elim (one-too-many L (≤-trans (suc L) (n + 0) L (is-below L (n + 0) j) (subst (_≤ L) (sym (+-zero n)) u)))
  by (n ∷ m ∷ []) (schedule (a , (u , (b , (v , _)))) s) l q with L < D in j
  ... | true  = ≤-trans (smaller (D - L) L) (D - L) n (fst (smaller-of (D - L) L)) (minus-least D L n (subst (_≤ n + L) (trans (cong (n +_) (sym (+-zero m))) s) (on-left n {m} {L} v)))
  ... | false = ⊥-elim (nothing-first (≤-trans (n + m) D m (subst (n + m ≤_) (trans (cong (n +_) (sym (+-zero m))) s) (≤-refl (n + m))) (subst (D ≤_) (sym l) (smaller-most D L D (≤-refl D) (isn't-below L D j)))))
    where
    nothing-first : n + m ≤ m → ⊥
    nothing-first q = one-too-many 0 (≤-trans 1 n 0 a (off-left m (subst₂ (comm n m) (sym (+-zero m)) q)))
  by (_ ∷ _ ∷ _ ∷ _) s l ()

------------------------------------------------------------------------
-- No work, and pages of no length

-- Without a transition to make there is one schedule. It needs T, and not 2 T as `least` would say.
no-work : (L : Nat) (ns : List Nat) → Schedule 0 L ns → ns ≡ []
no-work L []           s                         = refl
no-work L (zero ∷ ns)  (schedule (() , _) _)
no-work L (suc n ∷ ns) (schedule _ ())

nothing-fits : (D : Nat) (ns : List Nat) → Schedule D 0 ns → D ≡ 0
nothing-fits D []           (schedule _ s)             = sym s
nothing-fits D (zero ∷ ns)  (schedule (() , _) _)
nothing-fits D (suc n ∷ ns) (schedule (_ , (() , _)) _)
