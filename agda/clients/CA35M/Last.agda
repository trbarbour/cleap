{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35M, where the last page begins, for all traces and all lists of pages.
--
--   `no-later`    never later than by the transition caps alone;
--   `if-silent`   and just there, if no page finds an answer in time;
--   `earlier`     with more answers in the same places, and others besides, no page begins later. (With as
--                 many answers in earlier places one can: CA35M.Controls.not-by-number);
--   `in-trace`    all pages together stay in the trace;
--   `no-bound`    and if the number of pages has no limit, nothing bounds where they begin.
module CA35M.Last where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_; ≤-refl; ≤-suc)
open import Agda.Builtin.Nat using (_-_; _*_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request; _answers-within_)
open import CA19J.Runs using (≤-trans; ≤-both)
open import CA25M.Updates using (skip)
open import CA33M.Lengths using (assoc; comm; up-to; on-left)
open import CA34M.Schedules using (total; before)
open import CA35M.Exact using (stop-in)
open import CA35M.Traces

private
  stop-low : (r : Request) (bs : Trace) → stop r bs ≤ Request.quota r
  stop-low (k answers-within n) bs = snd (stop-in k n bs)

no-later : (rs : List Request) (bs : Trace) → before (stops bs rs) ≤ before (caps rs)
no-later []            bs = tt
no-later (r ∷ [])      bs = tt
no-later (r ∷ s ∷ rs) bs = ≤-both (stop r bs) (Request.quota r) (before (stops (skip (stop r bs) bs) (s ∷ rs))) (before (caps (s ∷ rs))) (stop-low r bs) (no-later (s ∷ rs) (skip (stop r bs) bs))

all-within : (rs : List Request) (bs : Trace) → total (stops bs rs) ≤ total (caps rs)
all-within []       bs = tt
all-within (r ∷ rs) bs = ≤-both (stop r bs) (Request.quota r) (total (stops (skip (stop r bs) bs) rs)) (total (caps rs)) (stop-low r bs) (all-within rs (skip (stop r bs) bs))

-- So the credit for the caps is enough for any trace.
any-is-enough : (T : Nat) (rs : List Request) (bs : Trace) → replay-for T bs rs ≤ replay-any T rs
any-is-enough T []       bs = ≤-refl T
any-is-enough T (r ∷ rs) bs = on-left T {T + before (stops bs (r ∷ rs))} {T + before (caps (r ∷ rs))} (on-left T {before (stops bs (r ∷ rs))} {before (caps (r ∷ rs))} (no-later (r ∷ rs) bs))

private
  skip-length : (u : Nat) (bs : Trace) → u ≤ length bs → u + length (skip u bs) ≡ length bs
  skip-length zero    bs       p = refl
  skip-length (suc u) []       ()
  skip-length (suc u) (b ∷ bs) p = cong suc (skip-length u bs p)

in-trace : (rs : List Request) (bs : Trace) → total (stops bs rs) ≤ length bs
in-trace []                             bs = tt
in-trace (r@(k answers-within n) ∷ rs) bs = subst (u + total (stops (skip u bs) rs) ≤_) (skip-length u bs (fst (stop-in k n bs)))
    (on-left u {total (stops (skip u bs) rs)} {length (skip u bs)} (in-trace rs (skip u bs)))
  where u = stop r bs

------------------------------------------------------------------------
-- Without answers

silent : Nat → Trace
silent zero    = []
silent (suc n) = false ∷ silent n

-- Each page asks for an answer.
Asks-some : List Request → Set
Asks-some []       = ⊤
Asks-some (r ∷ rs) = (1 ≤ Request.wanted r) × Asks-some rs

private
  silent-stop : (k n m : Nat) → 1 ≤ k → n ≤ m → (stop-at k n (silent m) ≡ n) × (skip n (silent m) ≡ silent (m - n))
  silent-stop zero    n       m       () p
  silent-stop (suc k) zero    m       q p = refl , refl
  silent-stop (suc k) (suc n) zero    q ()
  silent-stop (suc k) (suc n) (suc m) q p = cong suc (fst (silent-stop (suc k) n m tt p)) , snd (silent-stop (suc k) n m tt p)

  covered : (u m C : Nat) → u + m ≤ C → m ≤ C - u
  covered zero    m C       p = p
  covered (suc u) m (suc C) p = covered u m C p

if-silent : (rs : List Request) (m : Nat) → Asks-some rs → total (caps rs) ≤ m → stops (silent m) rs ≡ caps rs
if-silent []                             m a       p = refl
if-silent (r@(k answers-within n) ∷ rs) m (q , a) p = trans (cong (λ u → u ∷ stops (skip u (silent m)) rs) (fst one)) (cong (n ∷_) (trans (cong (λ bs → stops bs rs) (snd one)) (if-silent rs (m - n) a (covered n (total (caps rs)) m p))))
  where one = silent-stop k n m q (≤-trans n (n + total (caps rs)) m (up-to n (total (caps rs))) p)

------------------------------------------------------------------------
-- With more answers

-- cs has an answer wherever bs has one, and is as long.
More : Trace → Trace → Set
More []           []           = ⊤
More []           (_ ∷ _)     = ⊥
More (_ ∷ _)     []           = ⊥
More (true ∷ cs)  (_ ∷ bs)     = More cs bs
More (false ∷ cs) (false ∷ bs) = More cs bs
More (false ∷ cs) (true ∷ bs)  = ⊥

private
  -- The same, but cs begins e entries earlier.
  Ahead : Nat → Trace → Trace → Set
  Ahead zero    cs       bs = More cs bs
  Ahead (suc e) []       bs = ⊥
  Ahead (suc e) (_ ∷ cs) bs = Ahead e cs bs

  -- Then a page that wants no more is done e later at most.
  sooner : (e k k′ n n′ : Nat) (cs bs : Trace) → k ≤ k′ → n ≤ n′ → Ahead e cs bs → stop-at k n cs ≤ e + stop-at k′ n′ bs
  sooner e       zero    k′       n       n′       cs           bs           p q a = tt
  sooner e       (suc k) k′       zero    n′       cs           bs           p q a = tt
  sooner e       (suc k) zero     (suc n) n′       cs           bs           () q a
  sooner e       (suc k) (suc k′) (suc n) zero     cs           bs           p () a
  sooner zero    (suc k) (suc k′) (suc n) (suc n′) []           bs           p q a = tt
  sooner zero    (suc k) (suc k′) (suc n) (suc n′) (_ ∷ _)      []           p q ()
  sooner zero    (suc k) (suc k′) (suc n) (suc n′) (true ∷ cs)  (true ∷ bs)  p q a = sooner zero k k′ n n′ cs bs p q a
  sooner zero    (suc k) (suc k′) (suc n) (suc n′) (true ∷ cs)  (false ∷ bs) p q a = sooner zero k (suc k′) n n′ cs bs (≤-suc k k′ p) q a
  sooner zero    (suc k) (suc k′) (suc n) (suc n′) (false ∷ cs) (false ∷ bs) p q a = sooner zero (suc k) (suc k′) n n′ cs bs p q a
  sooner zero    (suc k) (suc k′) (suc n) (suc n′) (false ∷ cs) (true ∷ bs)  p q ()
  sooner (suc e) (suc k) (suc k′) (suc n) (suc n′) []           bs           p q ()
  sooner (suc e) (suc k) (suc k′) (suc n) (suc n′) (true ∷ cs)  bs           p q a = sooner e k (suc k′) n (suc n′) cs bs (≤-suc k k′ p) (≤-suc n n′ q) a
  sooner (suc e) (suc k) (suc k′) (suc n) (suc n′) (false ∷ cs) bs           p q a = sooner e (suc k) (suc k′) n (suc n′) cs bs p (≤-suc n n′ q) a

  further-right : (e u : Nat) (cs bs : Trace) → u ≤ length bs → Ahead e cs bs → Ahead (e + u) cs (skip u bs)
  further-right zero    zero    cs           bs           p a = a
  further-right zero    (suc u) cs           []           () a
  further-right zero    (suc u) []           (_ ∷ _)     p ()
  further-right zero    (suc u) (true ∷ cs)  (_ ∷ bs)     p a = further-right zero u cs bs p a
  further-right zero    (suc u) (false ∷ cs) (false ∷ bs) p a = further-right zero u cs bs p a
  further-right zero    (suc u) (false ∷ cs) (true ∷ bs)  p ()
  further-right (suc e) u       []           bs           p ()
  further-right (suc e) u       (_ ∷ cs)     bs           p a = further-right e u cs bs p a

  further-left : (e u : Nat) (cs bs : Trace) → u ≤ e → Ahead e cs bs → Ahead (e - u) (skip u cs) bs
  further-left e       zero    cs       bs p a = a
  further-left zero    (suc u) cs       bs () a
  further-left (suc e) (suc u) []       bs p ()
  further-left (suc e) (suc u) (_ ∷ cs) bs p a = further-left e u cs bs p a

  minus : (e u : Nat) → u ≤ e → u + (e - u) ≡ e
  minus e       zero    p = refl
  minus zero    (suc u) ()
  minus (suc e) (suc u) p = cong suc (minus e u p)

  begins-sooner : (e : Nat) (rs : List Request) (cs bs : Trace) → Ahead e cs bs → before (stops cs rs) ≤ e + before (stops bs rs)
  begins-sooner e []       cs bs a = tt
  begins-sooner e (r ∷ []) cs bs a = tt
  begins-sooner e (r@(k answers-within n) ∷ rs@(_ ∷ _)) cs bs a = subst (v + rest-c ≤_) (trans (sym (assoc v (e + u - v) rest-b)) (trans (cong (_+ rest-b) (minus (e + u) v v≤)) (assoc e u rest-b)))
      (on-left v {rest-c} {(e + u - v) + rest-b} (begins-sooner (e + u - v) rs (skip v cs) (skip u bs) (further-left (e + u) v cs (skip u bs) v≤ (further-right e u cs bs (fst (stop-in k n bs)) a))))
    where
    u = stop r bs
    v = stop r cs
    rest-c = before (stops (skip v cs) rs)
    rest-b = before (stops (skip u bs) rs)
    v≤ : v ≤ e + u
    v≤ = sooner e k k n n cs bs (≤-refl k) (≤-refl n) a

earlier : (rs : List Request) (cs bs : Trace) → More cs bs → before (stops cs rs) ≤ before (stops bs rs)
earlier rs cs bs a = begins-sooner zero rs cs bs a

less-credit : (T : Nat) (rs : List Request) (cs bs : Trace) → More cs bs → replay-for T cs rs ≤ replay-for T bs rs
less-credit T []           cs bs a = ≤-refl T
less-credit T rs@(r ∷ rs′) cs bs a = on-left T {T + before (stops cs rs)} {T + before (stops bs rs)} (on-left T {before (stops cs rs)} {before (stops bs rs)} (earlier rs cs bs a))

------------------------------------------------------------------------
-- The number of pages

pages : Nat → Request → List Request
pages zero    r = []
pages (suc m) r = r ∷ pages m r

private
  before-pages : (m : Nat) (r : Request) → before (caps (pages (suc m) r)) ≡ m * Request.quota r
  before-pages zero    r = refl
  before-pages (suc m) r = cong (Request.quota r +_) (before-pages m r)

  asks : (m k n : Nat) → Asks-some (pages m (suc k answers-within n))
  asks zero    k n = tt
  asks (suc m) k n = tt , asks m k n

-- One page more than m: whatever the trace is, the last one begins within m times the cap,
by-commands : (m : Nat) (r : Request) (bs : Trace) → before (stops bs (pages (suc m) r)) ≤ m * Request.quota r
by-commands m r bs = subst (before (stops bs (pages (suc m) r)) ≤_) (before-pages m r) (no-later (pages (suc m) r) bs)

-- and there is a trace where it begins just there. So no credit is enough for any number of pages.
no-bound : (C k n : Nat) → Σ Nat λ m → Σ Trace λ bs → suc C ≤ before (stops bs (pages m (suc k answers-within suc n)))
no-bound C k n = suc (suc C) , (silent far , subst (suc C ≤_) (sym (trans (cong before (if-silent (pages (suc (suc C)) r) far (asks (suc (suc C)) k (suc n)) (≤-refl far))) (before-pages (suc C) r))) (many (suc C)))
  where
  r   = suc k answers-within suc n
  far = total (caps (pages (suc (suc C)) r))
  many : (c : Nat) → c ≤ c * suc n
  many zero    = tt
  many (suc c) = ≤-trans c (c * suc n) (n + c * suc n) (many c) (subst (c * suc n ≤_) (comm (c * suc n) n) (up-to (c * suc n) n))
