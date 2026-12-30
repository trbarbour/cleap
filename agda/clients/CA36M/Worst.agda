{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36M, all traces with a known beginning, and perhaps a known end.
--
--   `is-filled`    the plan is that of one such trace, the one without a further answer;
--   `safe`         in none of them does the last page begin later;
--   `is-one`       and that one has this beginning and this end. So no smaller number is safe for all;
--   `least`        said once more, with the credit;
--   `with-more`    to know more entries, or the end, never raises the credit;
--   `no-entries`   without any entry it is CA35M's bound by the caps, and just so with entries that have no answer
--                  (`only-silence`);
--   `with-end`     with the end it is at most T and the end;
--   `all-known`    and if all is known, it is CA35M's exact credit.
module CA36M.Worst where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request ; _answers-within_)
open import CA19J.Runs using (≤-trans ; ≤-both ; quotas)
open import CA21D.Checking using (smaller)
open import CA25M.Updates using (skip)
open import CA33M.Lengths using (up-to ; on-left ; is-below ; isn't-below)
open import CA32M.Steps using (module Numbers)
open import CA34M.Schedules using (before ; replay ; total)
open import CA35M.Traces
open import CA35M.Last using (silent ; More ; earlier ; Asks-some ; if-silent ; in-trace)
open import CA36M.Partial

-- The trace that a plan is made for
filled : Trace → Nat → Trace
filled bs a = bs ++ silent a

private
  stop-silent : (k n a : Nat) → stop-at (suc k) n (silent a) ≡ smaller n a
  stop-silent k zero    zero    = refl
  stop-silent k zero    (suc a) = refl
  stop-silent k (suc n) zero    = refl
  stop-silent k (suc n) (suc a) = trans (cong suc (stop-silent k n a)) (one-more n a)
    where
    one-more : (n a : Nat) → suc (smaller n a) ≡ smaller (suc n) (suc a)
    one-more n a with n < a
    ... | true  = refl
    ... | false = refl

  skip-silent : (u a : Nat) → skip u (silent a) ≡ silent (a - u)
  skip-silent zero    a       = refl
  skip-silent (suc u) zero    = refl
  skip-silent (suc u) (suc a) = skip-silent u a

  stop-filled : (k n : Nat) (bs : Trace) (a : Nat) → stop-in-known k n bs (just a) ≡ stop-at k n (filled bs a)
  stop-filled zero    n       bs           a = refl
  stop-filled (suc k) zero    bs           a = refl
  stop-filled (suc k) (suc n) []           a = sym (stop-silent k (suc n) a)
  stop-filled (suc k) (suc n) (true ∷ bs)  a = cong suc (stop-filled k n bs a)
  stop-filled (suc k) (suc n) (false ∷ bs) a = cong suc (stop-filled (suc k) n bs a)

is-filled : (rs : List Request) (bs : Trace) (a : Nat) → planned (known bs (just a)) rs ≡ stops (filled bs a) rs
is-filled []                         bs a = refl
is-filled ((k answers-within n) ∷ rs) bs a = trans (cong (λ u → u ∷ planned (behind u bs (just a)) rs) (stop-filled k n bs a)) (cong (u ∷_) (go u bs a))
  where
  u = stop-at k n (filled bs a)
  go : (u : Nat) (bs : Trace) (a : Nat) → planned (behind u bs (just a)) rs ≡ stops (skip u (filled bs a)) rs
  go zero    bs       a = is-filled rs bs a
  go (suc u) []       a = trans (is-filled rs [] (a - suc u)) (cong (λ cs → stops cs rs) (sym (skip-silent (suc u) a)))
  go (suc u) (_ ∷ bs) a = go u bs a

-- If the end isn't known, an end that no page reaches does as well.
no-end : (rs : List Request) (bs : Trace) (a : Nat) → quotas rs ≤ a → planned (known bs nothing) rs ≡ planned (known bs (just a)) rs
no-end []                         bs a p = refl
no-end ((k answers-within n) ∷ rs) bs a p = trans (cong (u ∷_) (go u n bs a (low k n bs) p)) (cong (λ u → u ∷ planned (behind u bs (just a)) rs) (same k n bs (≤-trans n (n + quotas rs) a (up-to n (quotas rs)) p)))
  where
  u = stop-in-known k n bs nothing
  low : (k n : Nat) (bs : Trace) → stop-in-known k n bs nothing ≤ n
  low zero    n       bs           = tt
  low (suc k) zero    bs           = tt
  low (suc k) (suc n) []           = ≤-refl n
  low (suc k) (suc n) (true ∷ bs)  = low k n bs
  low (suc k) (suc n) (false ∷ bs) = low (suc k) n bs
  same : (k n : Nat) (bs : Trace) → n ≤ a → stop-in-known k n bs nothing ≡ stop-in-known k n bs (just a)
  same zero    n       bs           q = refl
  same (suc k) zero    bs           q = refl
  same (suc k) (suc n) []           q = sym (Numbers.smaller-is (suc n) a q)
  same (suc k) (suc n) (true ∷ bs)  q = cong suc (same k n bs (≤-trans n (suc n) a (Numbers.up-from 1 n) q))
  same (suc k) (suc n) (false ∷ bs) q = cong suc (same (suc k) n bs (≤-trans n (suc n) a (Numbers.up-from 1 n) q))
  go : (u n : Nat) (bs : Trace) (a : Nat) → u ≤ n → n + quotas rs ≤ a → planned (behind u bs nothing) rs ≡ planned (behind u bs (just a)) rs
  go zero    n       bs       a q p = no-end rs bs a (≤-trans (quotas rs) (n + quotas rs) a (Numbers.up-from n (quotas rs)) p)
  go (suc u) n       []       a q p = no-end rs [] (a - suc u) (Numbers.rest-covered (suc u) (quotas rs) a (≤-trans (suc u + quotas rs) (n + quotas rs) a (≤-both (suc u) n (quotas rs) (quotas rs) q (≤-refl (quotas rs))) p))
  go (suc u) zero    (_ ∷ bs) a () p
  go (suc u) (suc n) (_ ∷ bs) a q p = go u n bs a q (≤-trans (n + quotas rs) (suc n + quotas rs) a (Numbers.up-from 1 (n + quotas rs)) p)

------------------------------------------------------------------------
-- An end never makes a page begin later

private
  -- Nothing is left.
  all-none : (rs : List Request) (a : Nat) → a ≡ 0 → before (planned (known [] (just a)) rs) ≡ 0
  all-none []       .0 refl = refl
  all-none (r ∷ []) .0 refl = refl
  all-none ((zero answers-within n) ∷ r ∷ rs)      .0 refl = all-none (r ∷ rs) 0 refl
  all-none ((suc k answers-within zero) ∷ r ∷ rs)  .0 refl = all-none (r ∷ rs) 0 refl
  all-none ((suc k answers-within suc n) ∷ r ∷ rs) .0 refl = all-none (r ∷ rs) 0 refl

  minus-self : (a : Nat) → a - a ≡ 0
  minus-self zero    = refl
  minus-self (suc a) = minus-self a

  smaller-is-one : (x a : Nat) → (smaller x a ≡ x) ⊎ ((smaller x a ≡ a) × (a ≤ x))
  smaller-is-one x a with x < a in e
  ... | true  = inl refl
  ... | false = inr (refl , isn't-below x a e)

  -- Nothing is left, and what is known has no entries left.
  Used-up : Known → Set
  Used-up K = Σ Nat λ z → (z ≡ 0) × (K ≡ known [] (just z))

  -- A page stops where it would without an end, or it is the last one that makes anything.
  ends-or-not : (k n : Nat) (bs : Trace) (a : Nat) → let u = stop-in-known k n bs (just a) in
                (u ≡ stop-in-known k n bs nothing) ⊎ ((u ≤ stop-in-known k n bs nothing) × Used-up (behind u bs (just a)))
  ends-or-not zero    n       bs           a = inl refl
  ends-or-not (suc k) zero    bs           a = inl refl
  ends-or-not (suc k) (suc n) []           a = by (smaller-is-one (suc n) a)
    where
    at-end : (a : Nat) → Used-up (behind a [] (just a))
    at-end zero    = 0 , (refl , refl)
    at-end (suc a) = (a - a) , (minus-self a , refl)
    by : _ → _
    by (inl e)       = inl e
    by (inr (e , q)) = inr (subst (_≤ suc n) (sym e) q , subst (λ u → Used-up (behind u [] (just a))) (sym e) (at-end a))
  ends-or-not (suc k) (suc n) (true ∷ bs)  a = by (ends-or-not k n bs a)
    where
    by : _ → _
    by (inl e) = inl (cong suc e)
    by (inr x) = inr x
  ends-or-not (suc k) (suc n) (false ∷ bs) a = by (ends-or-not (suc k) n bs a)
    where
    by : _ → _
    by (inl e) = inl (cong suc e)
    by (inr x) = inr x

  -- What is behind a page has the same entries, with an end or without one.
  same-entries : (u : Nat) (bs : Trace) (a : Nat) → Σ Trace λ cs → Σ Nat λ d → (behind u bs (just a) ≡ known cs (just d)) × (behind u bs nothing ≡ known cs nothing)
  same-entries zero    bs       a = bs , (a , (refl , refl))
  same-entries (suc u) []       a = [] , ((a - suc u) , (refl , refl))
  same-entries (suc u) (_ ∷ bs) a = same-entries u bs a

  -- One page, if it is right for those behind it
  one-page : (r : Request) (rs : List Request) → ((bs : Trace) (a : Nat) → before (planned (known bs (just a)) rs) ≤ before (planned (known bs nothing) rs))
           → (bs : Trace) (a : Nat) → let u = stop-in-known (Request.wanted r) (Request.quota r) bs (just a) ; v = stop-in-known (Request.wanted r) (Request.quota r) bs nothing in
             u + before (planned (behind u bs (just a)) rs) ≤ v + before (planned (behind v bs nothing) rs)
  one-page (k answers-within n) rs others bs a = by (ends-or-not k n bs a)
    where
    u = stop-in-known k n bs (just a)
    v = stop-in-known k n bs nothing
    next : _ → before (planned (behind u bs (just a)) rs) ≤ before (planned (behind u bs nothing) rs)
    next (cs , (d , (p , q))) = subst (λ K → before (planned K rs) ≤ before (planned (behind u bs nothing) rs)) (sym p) (subst (λ K → before (planned (known cs (just d)) rs) ≤ before (planned K rs)) (sym q) (others cs d))
    by : _ → u + before (planned (behind u bs (just a)) rs) ≤ v + before (planned (behind v bs nothing) rs)
    by (inl e) = subst (λ v → u + before (planned (behind u bs (just a)) rs) ≤ v + before (planned (behind v bs nothing) rs)) e (on-left u (next (same-entries u bs a)))
    by (inr (q , (z , (e , i)))) = ≤-both u v (before (planned (behind u bs (just a)) rs)) (before (planned (behind v bs nothing) rs)) q
      (subst (_≤ before (planned (behind v bs nothing) rs)) (sym (trans (cong (λ K → before (planned K rs)) i) (all-none rs z e))) tt)

not-later : (rs : List Request) (bs : Trace) (a : Nat) → before (planned (known bs (just a)) rs) ≤ before (planned (known bs nothing) rs)
not-later []             bs a = tt
not-later (r ∷ [])       bs a = tt
not-later (r ∷ s ∷ rs)   bs a = one-page r (s ∷ rs) (not-later (s ∷ rs)) bs a

------------------------------------------------------------------------
-- All traces that go on from what is known

-- cs begins with bs, and ends where it is said to, if anything is said.
Goes-on : Trace → (end : Maybe Nat) → Trace → Set
Goes-on bs end cs = Σ Trace λ later → (cs ≡ bs ++ later) × Ends end cs
  where
  Ends : Maybe Nat → Trace → Set
  Ends nothing  cs = ⊤
  Ends (just e) cs = length cs ≡ e

minus-front : (a b : Nat) → (a + b) - a ≡ b
minus-front zero    b = refl
minus-front (suc a) b = minus-front a b

length-++ : (bs cs : Trace) → length (bs ++ cs) ≡ length bs + length cs
length-++ []       cs = refl
length-++ (_ ∷ bs) cs = cong suc (length-++ bs cs)

fits : (e : Nat) (bs : Trace) → length bs ≤ e → from-end bs (just e) ≡ just (known bs (just (e - length bs)))
fits e bs p with e < length bs in i
... | false = refl
... | true  = ⊥-elim (not-both (length bs) e p (is-below e (length bs) i))
  where
  not-both : (a b : Nat) → a ≤ b → suc b ≤ a → ⊥
  not-both zero    b       p ()
  not-both (suc a) zero    ()
  not-both (suc a) (suc b) p q = not-both a b p q

private
  length-silent : (a : Nat) → length (silent a) ≡ a
  length-silent zero    = refl
  length-silent (suc a) = cong suc (length-silent a)

  more-than-silent : (bs cs : Trace) → More (bs ++ cs) (filled bs (length cs))
  more-than-silent []           []           = tt
  more-than-silent []           (true ∷ cs)  = more-than-silent [] cs
  more-than-silent []           (false ∷ cs) = more-than-silent [] cs
  more-than-silent (true ∷ bs)  cs           = more-than-silent bs cs
  more-than-silent (false ∷ bs) cs           = more-than-silent bs cs

  back : (l e : Nat) → l ≤ e → l + (e - l) ≡ e
  back zero    e       p = refl
  back (suc l) (suc e) p = cong suc (back l e p)

  the-same : {A : Set} {a b : A} → just a ≡ just b → a ≡ b
  the-same {A} {a} e = cong or-else e
    where
    or-else : Maybe A → A
    or-else (just x) = x
    or-else nothing  = a

  late : (e : Nat) (bs : Trace) → (from-end bs (just e) ≡ nothing) ⊎ (length bs ≤ e)
  late e bs with e < length bs in j
  ... | true  = inl refl
  ... | false = inr (isn't-below e (length bs) j)

  before-known : Known → List Request → Nat
  before-known K rs = before (planned K rs)

-- In none of them does the last page begin later.
safe : (rs : List Request) (bs : Trace) (end : Maybe Nat) (cs : Trace) → Goes-on bs end cs
     → Σ Known λ K → (from-end bs end ≡ just K) × (before (stops cs rs) ≤ before (planned K rs))
safe rs bs nothing  .(bs ++ later) (later , (refl , _)) = known bs nothing , (refl , ≤-trans (before (stops (bs ++ later) rs)) (before-known (known bs (just (length later))) rs) (before-known (known bs nothing) rs) (as-silent rs bs later) (not-later rs bs (length later)))
  where
  as-silent : (rs : List Request) (bs later : Trace) → before (stops (bs ++ later) rs) ≤ before (planned (known bs (just (length later))) rs)
  as-silent rs bs later = subst (λ ns → before (stops (bs ++ later) rs) ≤ before ns) (sym (is-filled rs bs (length later))) (earlier rs (bs ++ later) (filled bs (length later)) (more-than-silent bs later))
safe rs bs (just e) .(bs ++ later) (later , (refl , l)) = known bs (just (e - length bs)) , (fits e bs (subst (length bs ≤_) sum (up-to (length bs) (length later))) ,
    subst (λ a → before (stops (bs ++ later) rs) ≤ before (planned (known bs (just a)) rs)) (sym (trans (cong (_- length bs) (sym sum)) (minus-front (length bs) (length later))))
      (subst (λ ns → before (stops (bs ++ later) rs) ≤ before ns) (sym (is-filled rs bs (length later))) (earlier rs (bs ++ later) (filled bs (length later)) (more-than-silent bs later))))
  where
  sum : length bs + length later ≡ e
  sum = trans (sym (length-++ bs later)) l

-- An end before the last entry: there is no such trace, and no plan.
no-such : (bs : Trace) (e : Nat) → from-end bs (just e) ≡ nothing → (cs : Trace) → Goes-on bs (just e) cs → ⊥
no-such bs e i cs g = by (safe [] bs (just e) cs g)
  where
  by : _ → ⊥
  by (K , (j , _)) = no (trans (sym i) j)
    where
    no : nothing ≡ just K → ⊥
    no ()

-- The one without a further answer
is-one : (rs : List Request) (bs : Trace) (end : Maybe Nat) (K : Known) → from-end bs end ≡ just K → Σ Trace λ cs → Goes-on bs end cs × (planned K rs ≡ stops cs rs)
is-one rs bs nothing  K i = subst (λ K → Σ Trace λ cs → Goes-on bs nothing cs × (planned K rs ≡ stops cs rs)) (the-same i)
  (filled bs (quotas rs) , ((silent (quotas rs) , (refl , tt)) , trans (no-end rs bs (quotas rs) (≤-refl (quotas rs))) (is-filled rs bs (quotas rs))))
is-one rs bs (just e) K i = by (late e bs)
  where
  a = e - length bs
  by : _ → _
  by (inl j) = ⊥-elim (no (trans (sym j) i))
    where
    no : nothing ≡ just K → ⊥
    no ()
  by (inr p) = subst (λ K → Σ Trace λ cs → Goes-on bs (just e) cs × (planned K rs ≡ stops cs rs)) (the-same (trans (sym (fits e bs p)) i))
    (filled bs a , ((silent a , (refl , trans (length-++ bs (silent a)) (trans (cong (length bs +_) (length-silent a)) (back (length bs) e p)))) , is-filled rs bs a))

------------------------------------------------------------------------
-- The same with the credit

-- More to go before the last page never needs less credit.
credits : (T : Nat) (ns ms : List Nat) → length ns ≡ length ms → before ns ≤ before ms → replay T ns ≤ replay T ms
credits T []      []      l p = ≤-refl T
credits T (_ ∷ _) (_ ∷ _) l p = on-left T (on-left T p)

private
  as-many : (bs : Trace) (rs : List Request) → length (stops bs rs) ≡ length rs
  as-many bs []                          = refl
  as-many bs ((k answers-within n) ∷ rs) = cong suc (as-many _ rs)

  as-many-planned : (K : Known) (rs : List Request) → length (planned K rs) ≡ length rs
  as-many-planned K            []                          = refl
  as-many-planned (known bs a) ((k answers-within n) ∷ rs) = cong suc (as-many-planned _ rs)

-- No trace needs more.
safe-credit : (T : Nat) (rs : List Request) (bs : Trace) (end : Maybe Nat) (cs : Trace) → Goes-on bs end cs
            → Σ Nat λ c → (reserve T bs end rs ≡ just c) × (replay-for T cs rs ≤ c)
safe-credit T rs bs end cs g = by (safe rs bs end cs g)
  where
  by : _ → _
  by (K , (i , p)) = replay-known T K rs , (is-that bs end K i , credits T (stops cs rs) (planned K rs) (trans (as-many cs rs) (sym (as-many-planned K rs))) p)
    where
    is-that : (bs : Trace) (end : Maybe Nat) (K : Known) → from-end bs end ≡ just K → reserve T bs end rs ≡ just (replay-known T K rs)
    is-that bs end K i = cong (λ m → planned-by T rs m) i

-- A number that is enough for all of them isn't smaller.
least : (T : Nat) (rs : List Request) (bs : Trace) (end : Maybe Nat) (c : Nat) → reserve T bs end rs ≡ just c
      → (d : Nat) → ((cs : Trace) → Goes-on bs end cs → replay-for T cs rs ≤ d) → c ≤ d
least T rs bs end c i d all = by (from-end bs end) refl i
  where
  by : (m : Maybe Known) → from-end bs end ≡ m → planned-by T rs m ≡ just c → c ≤ d
  by nothing  j ()
  by (just K) j i = subst (_≤ d) (the-same i) (go (is-one rs bs end K j))
    where
    go : _ → replay-known T K rs ≤ d
    go (cs , (g , e)) = subst (λ ns → replay T ns ≤ d) (sym e) (all cs g)

------------------------------------------------------------------------
-- To know more never raises the credit

private
  -- What is said about the end by the one is said by the other.
  Says : (end more : Maybe Nat) → Set
  Says nothing  more = ⊤
  Says (just e) more = more ≡ just e

  weaker : (bs more : Trace) (end end′ : Maybe Nat) (cs : Trace) → Says end end′ → Goes-on (bs ++ more) end′ cs → Goes-on bs end cs
  weaker bs more nothing  end′      cs s    (later , (e , l)) = more ++ later , (trans e (assoc-++ bs more later) , tt)
    where
    assoc-++ : (as bs cs : Trace) → (as ++ bs) ++ cs ≡ as ++ (bs ++ cs)
    assoc-++ []       bs cs = refl
    assoc-++ (a ∷ as) bs cs = cong (a ∷_) (assoc-++ as bs cs)
  weaker bs more (just e) .(just e) cs refl (later , (i , l)) = by (weaker bs more nothing (just e) cs tt (later , (i , l)))
    where
    by : _ → _
    by (all , (i , _)) = all , (i , l)

with-more : (T : Nat) (rs : List Request) (bs more : Trace) (end end′ : Maybe Nat) → Says end end′
          → (c d : Nat) → reserve T bs end rs ≡ just c → reserve T (bs ++ more) end′ rs ≡ just d → d ≤ c
with-more T rs bs more end end′ s c d i j = least T rs (bs ++ more) end′ d j c all
  where
  all : (cs : Trace) → Goes-on (bs ++ more) end′ cs → replay-for T cs rs ≤ c
  all cs g = by (safe-credit T rs bs end cs (weaker bs more end end′ cs s g))
    where
    by : _ → _
    by (b , (k , p)) = subst (replay-for T cs rs ≤_) (the-same (trans (sym k) i)) p

------------------------------------------------------------------------
-- The two ends of the scale

private
  caps-in : (rs : List Request) → total (caps rs) ≤ quotas rs
  caps-in []                          = tt
  caps-in ((k answers-within n) ∷ rs) = on-left n (caps-in rs)

-- Nothing is known: the caps, for pages that ask for some answers
no-entries : (T : Nat) (rs : List Request) → Asks-some rs → replay-known T (known [] nothing) rs ≡ replay T (caps rs)
no-entries T rs some = cong (replay T) (trans (no-end rs [] (quotas rs) (≤-refl (quotas rs))) (trans (is-filled rs [] (quotas rs)) (if-silent rs (quotas rs) some (caps-in rs))))


-- Without an answer among the known entries nothing is saved, unless the end is known.
only-silence : (T j : Nat) (rs : List Request) → Asks-some rs → replay-known T (known (silent j) nothing) rs ≡ replay T (caps rs)
only-silence T j rs some = cong (replay T) (trans (no-end rs (silent j) q (≤-refl q)) (trans (is-filled rs (silent j) q)
    (trans (cong (λ bs → stops bs rs) (longer j)) (if-silent rs (j + q) some (≤-trans (total (caps rs)) q (j + q) (caps-in rs) (Numbers.up-from j q))))))
  where
  q = quotas rs
  longer : (j : Nat) → filled (silent j) q ≡ silent (j + q)
  longer zero    = refl
  longer (suc j) = cong (false ∷_) (longer j)

-- The end is known as well: at most twice T and the transitions from there on
with-end : (T e : Nat) (r : Request) (rs : List Request) → replay-known T (known [] (just e)) (r ∷ rs) ≤ T + (T + e)
with-end T e r rs = on-left T (on-left T (subst (λ ns → before ns ≤ e) (sym (is-filled (r ∷ rs) [] e)) (subst (before (stops (silent e) (r ∷ rs)) ≤_) (length-silent e) (within (r ∷ rs) (silent e)))))
  where
  within : (rs : List Request) (bs : Trace) → before (stops bs rs) ≤ length bs
  within rs bs = ≤-trans (before (stops bs rs)) (total (stops bs rs)) (length bs) (before-all (stops bs rs)) (in-trace rs bs)
    where
    before-all : (ns : List Nat) → before ns ≤ total ns
    before-all []           = tt
    before-all (n ∷ [])     = tt
    before-all (n ∷ m ∷ ns) = on-left n (before-all (m ∷ ns))

-- Everything is known: the trace's own stops
all-known : (T : Nat) (bs : Trace) (rs : List Request) → replay-known T (known bs (just 0)) rs ≡ replay-for T bs rs
all-known T bs rs = cong (replay T) (trans (is-filled rs bs 0) (cong (λ cs → stops cs rs) (++-[] bs)))
  where
  ++-[] : (bs : Trace) → bs ++ [] ≡ bs
  ++-[] []       = refl
  ++-[] (b ∷ bs) = cong (b ∷_) (++-[] bs)
