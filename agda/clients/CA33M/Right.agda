{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33M, what holds of the plan, for every client of Saved.Opening, every store, every way of writing,
-- and pages of at most L transitions. The text is at T, D transitions are wanted, and N is the end of the
-- search. The desk is CA32M's second one.
--
-- With a known end or target:
--   `comes`       with the credit, commands and new transitions of `least`, and enough of the rest, the desk
--                 says just the pages of the plan. T are replayed, once, and D are made, or all to N;
--   `needed`      a desk that declines pages can't make D with less of any of the three, whatever pages of
--                 that length it is asked for, whatever else it has, and however the attempt ends;
--   `these-come`, `short-never`   so `planned` is right in both cases.
-- Without one:
--   `goes-as-far` the pages of `as-far` lead to T + most, or to the end, whichever comes first;
--   `no-further`  no pages lead further with that budget, also for a caller who knows the end;
--   `last-word`   the status at the end says which it was.
module CA33M.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_; exhausted; cut)
open import Agda.Builtin.Nat using (_-_; _<_; _*_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request; Session; more; state-of)
open import CA11J.RoundsStores using (SessionIn; list) renaming (Keeping to Store)
open import CA11J.RoundsStoresCertified using (state-alike)
open import CA19J.Runs using (≤-trans; +-zero; one-too-many; used-by; spent)
open import CA20J.Checkpoint using (all-of-it; probe; real)
open import CA21D.Checking using (smaller)
open import CA22B.Text using (Symbol)
open import CA23D.Within as W using (At; after-requests)
open import CA24A.Declining as G using ()
open import CA25I.Desk using (count)
import CA26Q.Desk as D
open import CA27Q.Shared as S using ()
import CA29K.Right as KR
open import CA29K.Room as Room using (passed; Line; larger)
open import CA30M.Returning using (When-short; keep-it; refuse-it)
import CA31M.Right as AR
open import Saved.Opening using (Queries)
open import CA32M.Moving
open import CA32M.Steps
open Numbers using (not-below)
open import CA32M.Right as M using (Arrives; suffix; room-for; opened-as; there-at; Covers)
open import CA33M.Planning
open import CA33M.Lengths
open import CA33M.Reach

private
  not-one : {A : Set} {n : Nat} → 1 ≤ n → n ≡ 0 → A
  not-one {n = suc _} p ()

  is-both : {a b : Bool} → (a || b) ≡ false → (a ≡ false) × (b ≡ false)
  is-both {false} e = refl , e

  one-of : (a b : Bool) → (a || b) ≡ true → (a ≡ true) ⊎ (b ≡ true)
  one-of true  b e = inl refl
  one-of false b e = inr e

  no-less : (a b : Nat) → (a < b) ≡ true → b ≤ a → ⊥
  no-less a b e p = one-too-many a (≤-trans (suc a) b a (is-below a b e) p)

module _ (Q : Queries) (σ : When-short) (wire : S.Seen Q → List Symbol) (notice full : List Symbol) where
  open Queries Q

  module _ (q : Query) (first : Nat) where
    private
      t = tree q
      N = all-of-it first t
      after : Nat → Session Answer
      after = after-it Q q first
      new-in again-in : List (Line Q) → Nat
      new-in   = KR.all-new Q wire notice full
      again-in = KR.all-again Q wire notice full

    -- All that the second desk says.
    said : Budget → (limit T : Nat) → Store → List Request → List (Line Q)
    said b limit T h rs = Desks.at-desk Q σ wire notice full b (going-on Q limit q h (text Q q first T) rs)

    -- The room for two replies, these pages, and the last frame at all times. It depends on the answers.
    Room-for : Budget → (T : Nat) → List Request → Set
    Room-for b T rs = length (wire (opened-as Q σ wire notice full q first T)) + (length (wire (there-at Q σ wire notice full q first T)) + room-for Q σ wire notice full q first rs T (after T)) ≤ Budget.room b

    -- The desk says that the text is opened and replayed, and then these pages. It has replayed T, and
    -- come from T as far as D more, or to the end of the search.
    record Comes (b : Budget) (limit T D : Nat) (h : Store) (rs : List Request) : Set where
      field
        says : said b limit T h rs ≡ (passed (opened-as Q σ wire notice full q first T) , (0 , (0 , count Q (text Q q first T))))
                                     ∷ (passed (there-at Q σ wire notice full q first T) , (T , (0 , 0))) ∷ suffix Q σ wire notice full q first rs T (after T)
        replayed : again-in (said b limit T h rs) ≡ T
        makes    : T + new-in (said b limit T h rs) ≡ smaller (T + D) N

    private
      new-suffix : (rs : List Request) (T : Nat) (y : Session Answer) → new-in (suffix Q σ wire notice full q first rs T y) ≡ spent rs y
      new-suffix []       T y = refl
      new-suffix (r ∷ rs) T y = cong (used-by r y +_) (new-suffix rs (T + used-by r y) (snd (more r y)))

      again-suffix : (rs : List Request) (T : Nat) (y : Session Answer) → again-in (suffix Q σ wire notice full q first rs T y) ≡ 0
      again-suffix []       T y = refl
      again-suffix (r ∷ rs) T y = again-suffix rs (T + used-by r y) (snd (more r y))

    comes : (b : Budget) (limit T D L : Nat) (h : Store) → T ≤ N → 1 ≤ L → Arrives Q σ wire notice full q first b limit T
          → Covers-all (least T D L) b → Room-for b T (pages-for (lengths D L)) → Comes b limit T D h (pages-for (lengths D L))
    comes b limit T D L h v p a (covers c m n) r = record
      { says     = e
      ; replayed = trans (cong again-in e) (trans (cong (T +_) (again-suffix rs T (after T))) (+-zero T))
      ; makes    = trans (cong (λ ls → T + new-in ls) e) (trans (cong (T +_) (new-suffix rs T (after T)))
                     (trans (reached-is Q σ wire notice full q first (made Q σ wire notice full q first (lengths D L) T v)) (cong (λ n → smaller (T + n) N) all-of-D))) }
      where
      rs = pages-for (lengths D L)
      all-of-D : _ ≡ D
      all-of-D = total-is Q σ wire notice full q first D L p
      free : larger T ((T + D) - L) ≤ Budget.credit b - T
      free = subst (_≤ Budget.credit b - T) (beyond T _) (less-both T _ (Budget.credit b) c)
        where
        beyond : (a n : Nat) → (a + n) - a ≡ n
        beyond zero    n = refl
        beyond (suc a) n = beyond a n
        less-both : (T a C : Nat) → T + a ≤ C → (T + a) - T ≤ C - T
        less-both zero    a C       p = p
        less-both (suc T) a (suc C) p = less-both T a C p
      covered : (σ′ : When-short) → σ ≡ σ′ → Covers Q σ wire notice full q first σ′ (Budget.credit b - T) (M.reserve Q σ wire notice full q first rs T (after T))
      covered keep-it   j = tt
      covered refuse-it j = ≤-trans (M.reserve Q σ wire notice full q first rs T (after T)) (larger T ((T + D) - L)) (Budget.credit b - T) (reserved Q σ wire notice full q first T D L p) free
      e = M.goes-on Q σ wire notice full q first b limit rs T h v record
        { arrives       = a
        ; some-commands = subst (λ n → suc (suc n) ≤ Budget.commands b) (sym (as-many-pages Q σ wire notice full q first (lengths D L))) m
        ; for-pages     = covered σ refl
        ; new-work      = subst (_≤ Budget.allowance b) (sym (trans (quotas-are Q σ wire notice full q first (lengths D L)) all-of-D)) n
        ; to-begin      = r }

    private
      within-allowance : (b : Budget) (limit T : Nat) (h : Store) (rs : List Request) → new-in (said b limit T h rs) ≤ Budget.allowance b
      within-allowance (budget C P R I S m) limit T h rs = KR.Limits.news (AR.limits Q σ wire notice full m C P R I S (going-on Q limit q h (text Q q first T) rs))

      -- What was made was made from T, which had to be free.
      credit-is : (C T n L : Nat) → 1 ≤ n → (n ≡ 0) ⊎ ((T ≤ C - T) × (T + n ≤ (C - T) + L)) → (T ≤ C - T) × ((T + n ≤ (C - T) + L) × (T + (C - T) ≡ C))
      credit-is C T n L s (inl e)       = not-one s e
      credit-is C T n L s (inr (p , r)) = p , (r , rest C T p)
        where
        rest : (C T : Nat) → T ≤ C - T → T + (C - T) ≡ C
        rest C T p = trans (comm T (C - T)) (minus-is C T (≤-trans T (C - T) C p (minus-least C T C (up-to C T))))

    needed : σ ≡ refuse-it → (b : Budget) (limit T D L : Nat) (h : Store) (rs : List Request) → T ≤ N → 1 ≤ D → None-above L rs
           → D ≤ new-in (said b limit T h rs) → Covers-all (least T D L) b
    needed j b limit T D L h rs v s ls p = by (credit-is (Budget.credit b) T n L (≤-trans 1 D n s p) (Bounded.by-credit g j))
      where
      n = new-in (said b limit T h rs)
      g = from-text Q σ wire notice full q first L rs ls b limit T h v
      F = Budget.credit b - T
      m = Budget.commands b
      D≤ : D ≤ (m - 2) * L
      D≤ = ≤-trans D n ((m - 2) * L) p (Bounded.by-pages g)
      -- With no command left for pages, or none of any length, nothing is made.
      long : (m : Nat) → 1 ≤ m * L → 1 ≤ L
      long m p = by L refl
        where
        nought : (m : Nat) → m * 0 ≡ 0
        nought zero    = refl
        nought (suc m) = nought m
        by : (L′ : Nat) → L ≡ L′ → 1 ≤ L
        by zero    e = not-one p (trans (cong (m *_) e) (nought m))
        by (suc l) e = subst (1 ≤_) (sym e) tt
      some : 1 ≤ (m - 2) * L
      some = ≤-trans 1 D ((m - 2) * L) s D≤
      by : (T ≤ F) × ((T + n ≤ F + L) × (T + F ≡ Budget.credit b)) → Covers-all (least T D L) b
      by (a , (r , e)) = covers
        (subst (T + larger T ((T + D) - L) ≤_) e (on-left T {larger T ((T + D) - L)} {F} (larger-least T ((T + D) - L) F a (minus-least (T + D) L F (≤-trans (T + D) (T + n) (F + L) (on-left T {D} {n} p) r)))))
        (and-two L m some (length (lengths D L)) (fewest D L (m - 2) (long (m - 2) some) D≤))
        (≤-trans D n (Budget.allowance b) p (within-allowance b limit T h rs))

    ----------------------------------------------------------------------
    -- So the plan is right

    private
      isn't : {A : Set} {rs : List Request} {n : Needs} → short-of n ≡ these rs → A
      isn't {A} e = ⊥-elim (subst Short e tt)
        where
        Short : Planned → Set
        Short (short-of _) = ⊤
        Short _            = ⊥

      in-these : {rs rs′ : List Request} → these rs ≡ these rs′ → rs ≡ rs′
      in-these {rs} = cong of
        where
        of : Planned → List Request
        of (these rs) = rs
        of _          = rs

      in-short : {n n′ : Needs} → short-of n ≡ short-of n′ → n ≡ n′
      in-short {n} = cong of
        where
        of : Planned → Needs
        of (short-of n) = n
        of _            = n

    record Plan (T D L : Nat) (b : Budget) (rs : List Request) : Set where
      field
        pages    : rs ≡ pages-for (lengths D L)
        long     : 1 ≤ L
        is-there : Covers-all (least T D L) b

    these-are : (T D L : Nat) (b : Budget) {rs : List Request} → planned T D L b ≡ these rs → Plan T D L b rs
    these-are T zero      L       b ()
    these-are T (suc d)   zero    b ()
    these-are T D@(suc _) (suc l) b@(budget C P _ _ _ m) e with (C < Needs.credit (least T D (suc l))) || ((m < Needs.commands (least T D (suc l))) || (P < D)) in f
    ... | true  = isn't e
    ... | false = record { pages = sym (in-these e) ; long = tt ; is-there = by (is-both f) }
      where
      n = least T D (suc l)
      by : _ → Covers-all n b
      by (f₁ , f₂) = covers (isn't-below C (Needs.credit n) f₁) (isn't-below m (Needs.commands n) (fst (is-both f₂))) (isn't-below P D (snd (is-both {m < Needs.commands n} f₂)))

    these-come : (b : Budget) (limit T D L : Nat) (h : Store) {rs : List Request} → planned T D L b ≡ these rs → T ≤ N → Arrives Q σ wire notice full q first b limit T → Room-for b T rs
               → Comes b limit T D h rs
    these-come b limit T D L h e v a r = by (these-are T D L b e) r
      where
      by : {rs : List Request} → Plan T D L b rs → Room-for b T rs → Comes b limit T D h rs
      by record { pages = refl ; long = p ; is-there = c } r = comes b limit T D L h v p a c r

    -- What is said to be missing is `least`, and without it no pages do.
    short-never : σ ≡ refuse-it → (b : Budget) (limit T D L : Nat) (h : Store) {n : Needs} → planned T D L b ≡ short-of n → T ≤ N
                → (n ≡ least T D L) × ((rs : List Request) → None-above L rs → D ≤ new-in (said b limit T h rs) → ⊥)
    short-never j b limit T zero      L       h () v
    short-never j b limit T (suc _)   zero    h () v
    short-never j b@(budget C P _ _ _ m) limit T D@(suc _) (suc l) h e v with (C < Needs.credit (least T D (suc l))) || ((m < Needs.commands (least T D (suc l))) || (P < D)) in f
    ... | false = isn't (sym e)
    ... | true  = sym (in-short e) , λ rs ls p → by (needed j b limit T D (suc l) h rs v tt ls p) (one-of _ _ f)
      where
      n = least T D (suc l)
      by : Covers-all n b → ((C < Needs.credit n) ≡ true) ⊎ (((m < Needs.commands n) || (P < D)) ≡ true) → ⊥
      by (covers c _ _) (inl e) = no-less C (Needs.credit n) e c
      by (covers _ k a) (inr e) = or (one-of _ _ e)
        where
        or : ((m < Needs.commands n) ≡ true) ⊎ ((P < D) ≡ true) → ⊥
        or (inl e) = no-less m (Needs.commands n) e k
        or (inr e) = no-less P D e a

    ----------------------------------------------------------------------
    -- Without a known end

    goes-as-far : (b : Budget) (limit T L : Nat) (h : Store) → T ≤ N → 1 ≤ L → Arrives Q σ wire notice full q first b limit T → Room-for b T (as-far T L b)
                → Comes b limit T (most T L b) h (as-far T L b)
    goes-as-far b limit T L h v p a r = by (most T L b) refl
      where
      by : (D : Nat) → most T L b ≡ D → Comes b limit T (most T L b) h (as-far T L b)
      by (suc _) e = comes b limit T (most T L b) L h v p a (most-covers T L b p (subst (1 ≤_) (sym e) tt)) r
      by zero    e = subst (λ D → Room-for b T (pages-for (lengths D L)) → Comes b limit T D h (pages-for (lengths D L))) (sym e) nothing-asked r
        where
        none : (σ′ : When-short) → Covers Q σ wire notice full q first σ′ (Budget.credit b - T) 0
        none keep-it   = tt
        none refuse-it = tt
        nothing-asked : Room-for b T [] → Comes b limit T 0 h []
        nothing-asked r = record { says = i ; replayed = trans (cong again-in i) (+-zero T) ; makes = trans (cong (λ ls → T + new-in ls) i) (reached-is Q σ wire notice full q first (made Q σ wire notice full q first [] T v)) }
          where
          i = M.goes-on Q σ wire notice full q first b limit [] T h v record { arrives = a ; some-commands = Arrives.two-commands a ; for-pages = none σ ; new-work = tt ; to-begin = r }

    no-further : σ ≡ refuse-it → (b : Budget) (limit T L : Nat) (h : Store) (rs : List Request) → T ≤ N → None-above L rs
               → T + new-in (said b limit T h rs) ≤ smaller (T + most T L b) N
    no-further j b@(budget C P R I S m) limit T L h rs v ls = smaller-most (T + most T L b) N (T + n) (on-left T {n} {most T L b} (made-most n refl)) (Bounded.by-search g)
      where
      n = new-in (said b limit T h rs)
      g = from-text Q σ wire notice full q first L rs ls b limit T h v
      made-most : (k : Nat) → n ≡ k → n ≤ most T L b
      made-most zero    e = subst (_≤ most T L b) (sym e) tt
      made-most (suc _) e = by (credit-is C T n L (subst (1 ≤_) (sym e) tt) (Bounded.by-credit g j))
        where
        by : (T ≤ C - T) × ((T + n ≤ (C - T) + L) × (T + (C - T) ≡ C)) → n ≤ most T L b
        by (a , (r , i)) rewrite not-below C (T + T) (subst (T + T ≤_) i (on-left T {T} {C - T} a)) =
          smaller-most (((C - T) + L) - T) (smaller ((m - 2) * L) P) n
            (off-left T (subst (T + n ≤_) (sym (trans (comm T (((C - T) + L) - T)) (minus-is ((C - T) + L) T (≤-trans T (C - T) ((C - T) + L) a (up-to (C - T) L))))) r))
            (smaller-most ((m - 2) * L) P n (Bounded.by-pages g) (within-allowance b limit T h rs))

    -- What the last status says to a caller who came as far as x = T + D or to the end: it was over, or
    -- all D were made and there is more.
    last-word : (T D : Nat) → T ≤ N → let x = smaller (T + D) N in
                (state-of (after x) ≡ exhausted → x ≡ N) × (state-of (after x) ≡ cut → (x ≡ T + D) × (suc x ≤ N))
    last-word T D v = by (after-requests (probe x) (real first t x (snd (smaller-of (T + D) N))))
      where
      x = smaller (T + D) N
      by : {y : SessionIn list Answer} → At first t list x y → (state-of (after x) ≡ exhausted → x ≡ N) × (state-of (after x) ≡ cut → (x ≡ T + D) × (suc x ≤ N))
      by {y} a = (λ e → W.over-at first t a (trans same e)) , λ e → let p = W.not-over-at first t a (trans same e) in which p , p
        where
        same : _ ≡ state-of (after x)
        same = state-alike list y (after x) (W.alike-at first t a)
        which : suc x ≤ N → x ≡ T + D
        which p with (T + D) < N
        ... | true  = refl
        ... | false = ⊥-elim (one-too-many N p)
