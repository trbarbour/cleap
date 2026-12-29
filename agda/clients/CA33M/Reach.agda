{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33M, how far the second desk of CA32M gets, for every client of Saved.Opening, every store and
-- every way of writing, if no page may make more than L transitions.
--
--   `made`        so many pages of whole transitions make all of them, or all that the search has left;
--   `reserved`    none of the pages of `lengths` begins after T, or L before their end;
--   `from-ready`  whatever pages are asked for: each command makes at most L transitions, the search ends
--                 where it ends, and a desk that declines pages doesn't get further than L beyond what is
--                 free;
--   `from-text`   so also from the text, whatever the budget is, and at whatever word the caller stops.
module CA33M.Reach where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_; ≤-refl)
open import Agda.Builtin.Nat using (_-_; _<_; _*_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request; _answers-within_; Session; more)
open import CA11J.RoundsStores using (SessionIn; list) renaming (Keeping to Store)
open import CA19J.Runs using (≤-trans; ≤-both; ≤-antisym; +-zero; used-by; spent; spent-within; quotas)
open import CA20J.Checkpoint using (all-of-it; probe; real)
open import CA21A.Counting using (more-counted-in; transitions-in)
open import CA21D.Checking using (smaller)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (whole; client; ready; work; page; move-to; answered; there; suspended; out-of-credit; no-such-number)
open import CA23D.Within as W using (At; after-requests)
open import CA24A.Declining as G using ()
open import CA25I.Desk using (held; open-text; tell)
import CA26Q.Desk as D
open D using (reserving)
open import CA27Q.Shared as S using (seen_replaying_adding_reading_leaving_; _with-pages_; cut-to)
import CA29K.Right as KR
open import CA29K.Room as Room using (Shows; passed; withheld; Line; Caller; done; ask; table-of; _with-room_; larger)
open import CA30M.Returning as M using (When-short; keep-it; refuse-it; module Returning)
open import CA31M.Adding using (module Adding)
open import Saved.Header using (as-stored; within)
open import Saved.Opening using (Queries)
open import CA32M.Moving
open import CA32M.Steps
open Numbers using (smaller-is; not-below; below)
open import CA32M.Right using (as-scanned; reserve)
open import CA33M.Planning
open import CA33M.Lengths

-- No page of these is longer.
None-above : Nat → List Request → Set
None-above L []       = ⊤
None-above L (r ∷ rs) = (Request.quota r ≤ L) × None-above L rs

module _ (Q : Queries) (σ : When-short) (wire : S.Seen Q → List Symbol) (notice full : List Symbol) where
  open Queries Q
  open Returning Q σ wire notice full
  open Room.Sending Q wire notice full using (as-lines; settle)
  private module Inner = S.Serving Q reserving

  all-new : List (Line Q) → Nat
  all-new = KR.all-new Q wire notice full

  module _ (q : Query) (first : Nat) where
    private
      t = tree q
      N = all-of-it first t
      after : Nat → Session Answer
      after = after-it Q q first

    --------------------------------------------------------------------
    -- What pages make in the search

    -- a is where these pages would lead, and x where they do.
    record Reached (a x : Nat) : Set where
      constructor reached
      field
        no-more : x ≤ a
        in-it   : x ≤ N
        exact   : (x ≡ a) ⊎ (x ≡ N)

    reached-is : {a x : Nat} → Reached a x → x ≡ smaller a N
    reached-is {a} {x} (reached p q (inl refl)) = ≤-antisym x (smaller x N) (smaller-most x N x (≤-refl x) q) (fst (smaller-of x N))
    reached-is {a} {x} (reached p q (inr refl)) = ≤-antisym x (smaller a x) (smaller-most a x x p (≤-refl x)) (snd (smaller-of a x))

    used-most : (r : Request) (y : Session Answer) → used-by r y ≤ Request.quota r
    used-most r@(_ answers-within n) y = subst (used-by r y ≤_) (+-zero n) (subst (_≤ n + 0) (+-zero (used-by r y)) (spent-within (r ∷ []) y))

    one-page : (T n : Nat) → T ≤ N → Reached (T + n) (T + used-by (whole n) (after T))
    one-page T n v = from-there (after-requests (probe T) (real first t T v))
      where
      u′ = used-by (whole n) (after T)
      from-there : {x : SessionIn list Answer} → At first t list T x → Reached (T + n) (T + u′)
      from-there {x} a = reached (on-left T {u′} {n} (used-most (whole n) (after T))) (subst (λ u → T + u ≤ N) is (W.within-all first t (snd (W.request-at first t (whole n) a)))) (by (snd (W.call-at first t n a)))
        where
        u = transitions-in (more-counted-in list (whole n) x)
        is : u ≡ u′
        is = fst (W.request-at first t (whole n) a)
        by : (u ≡ n) ⊎ (T + u ≡ N) → (T + u′ ≡ T + n) ⊎ (T + u′ ≡ N)
        by (inl e) = inl (cong (T +_) (trans (sym is) e))
        by (inr e) = inr (trans (cong (T +_) (sym is)) e)

    total : List Nat → Nat
    total []       = 0
    total (n ∷ ns) = n + total ns

    made : (ns : List Nat) (T : Nat) → T ≤ N → Reached (T + total ns) (T + spent (pages-for ns) (after T))
    made []       T v = reached (≤-refl (T + 0)) (subst (_≤ N) (sym (+-zero T)) v) (inl refl)
    made (n ∷ ns) T v = by (one-page T n v)
      where
      u  = used-by (whole n) (after T)
      s  = spent (pages-for ns) (snd (more (whole n) (after T)))
      by : Reached (T + n) (T + u) → Reached (T + (n + total ns)) (T + (u + s))
      by (reached p l e) = subst (Reached (T + (n + total ns))) (assoc T u s) (then-on e (subst (λ y → Reached ((T + u) + total ns) ((T + u) + spent (pages-for ns) y)) (left-later Q q first T (whole n)) (made ns (T + u) l)))
        where
        then-on : (T + u ≡ T + n) ⊎ (T + u ≡ N) → Reached ((T + u) + total ns) ((T + u) + s) → Reached (T + (n + total ns)) ((T + u) + s)
        then-on (inl e) = subst (λ a → Reached a ((T + u) + s)) (trans (cong (_+ total ns) e) (assoc T n (total ns)))
        then-on (inr e) (reached p′ l′ e′) = reached (≤-trans ((T + u) + s) ((T + u) + total ns) (T + (n + total ns)) p′ (subst ((T + u) + total ns ≤_) (assoc T n (total ns)) (on-right (total ns) {T + u} {T + n} p))) l′
          (inr (≤-antisym ((T + u) + s) N l′ (subst (_≤ (T + u) + s) e (up-to (T + u) s))))

    all-of-full : (k L : Nat) → total (full-pages k L) ≡ k * L
    all-of-full zero    L = refl
    all-of-full (suc k) L = cong (L +_) (all-of-full k L)

    total-is : (D L : Nat) → 1 ≤ L → total (lengths D L) ≡ D
    total-is zero      L p = refl
    total-is D@(suc _) L p = by (shape D L tt p)
      where
      by : Shape D L (lengths D L) → total (lengths D L) ≡ D
      by (shape-of r k i s _ _) = trans (cong total i) (trans (cong (r +_) (all-of-full k L)) s)

    quotas-are : (ns : List Nat) → quotas (pages-for ns) ≡ total ns
    quotas-are []       = refl
    quotas-are (n ∷ ns) = cong (n +_) (quotas-are ns)

    as-many-pages : (ns : List Nat) → length (pages-for ns) ≡ length ns
    as-many-pages []       = refl
    as-many-pages (n ∷ ns) = cong suc (as-many-pages ns)

    none-above : (D L : Nat) → 1 ≤ L → None-above L (pages-for (lengths D L))
    none-above zero      L p = tt
    none-above D@(suc _) L p = by (shape D L tt p)
      where
      fulls : (k : Nat) → None-above L (pages-for (full-pages k L))
      fulls zero    = tt
      fulls (suc k) = ≤-refl L , fulls k
      by : Shape D L (lengths D L) → None-above L (pages-for (lengths D L))
      by (shape-of r k i _ _ u) = subst (λ ns → None-above L (pages-for ns)) (sym i) (u , fulls k)

    private
      Reserve : List Request → Nat → Session Answer → Nat
      Reserve = reserve Q σ wire notice full q first

    -- What has to be free for them. In a search that is over before, pages begin earlier.
    reserved : (T D L : Nat) → 1 ≤ L → Reserve (pages-for (lengths D L)) T (after T) ≤ larger T ((T + D) - L)
    reserved T zero      L p = tt
    reserved T D@(suc _) L p = by (shape D L tt p)
      where
      M = larger T ((T + D) - L)
      fulls : (k T′ : Nat) (y : Session Answer) → T′ + k * L ≤ M + L → Reserve (pages-for (full-pages k L)) T′ y ≤ M
      fulls zero    T′ y l = tt
      fulls (suc k) T′ y l = larger-least T′ (Reserve (pages-for (full-pages k L)) (T′ + u) (snd (more (whole L) y))) M
          (off-left L (subst (L + T′ ≤_) (comm M L) (subst (_≤ M + L) (comm T′ L) (≤-trans (T′ + L) (T′ + (L + k * L)) (M + L) (on-left T′ {L} {L + k * L} (up-to L (k * L))) l))))
          (fulls k (T′ + u) (snd (more (whole L) y)) (≤-trans ((T′ + u) + k * L) ((T′ + L) + k * L) (M + L) (on-right (k * L) {T′ + u} {T′ + L} (on-left T′ {u} {L} (used-most (whole L) y))) (subst (_≤ M + L) (sym (assoc T′ L (k * L))) l)))
        where u = used-by (whole L) y
      by : Shape D L (lengths D L) → Reserve (pages-for (lengths D L)) T (after T) ≤ M
      by (shape-of r k i s _ _) = subst (λ ns → Reserve (pages-for ns) T (after T) ≤ M) (sym i)
        (larger-least T (Reserve (pages-for (full-pages k L)) (T + u) (snd (more (whole r) (after T)))) M (fst (larger-is T ((T + D) - L)))
          (fulls k (T + u) (snd (more (whole r) (after T))) (≤-trans ((T + u) + k * L) ((T + r) + k * L) (M + L) (on-right (k * L) {T + u} {T + r} (on-left T {u} {r} (used-most (whole r) (after T)))) all)))
        where
        u = used-by (whole r) (after T)
        all : (T + r) + k * L ≤ M + L
        all = subst (_≤ M + L) (sym (trans (assoc T r (k * L)) (cong (T +_) s)))
          (≤-trans (T + D) (((T + D) - L) + L) (M + L) (minus-covers (T + D) L) (on-right L {(T + D) - L} {M} (snd (larger-is T ((T + D) - L)))))

    --------------------------------------------------------------------
    -- One page, whatever it is asked for and whatever the desk has

    private
      -- What is said, replayed and read is left open here.
      data Makes (u : Nat) (d : S.Desk Q) : S.Served Q → Set where
        makes : {o : S.Seen Q} {n i : Nat} → Makes u d (seen o replaying n adding u reading i leaving d)

      new-in : S.Served Q → Nat
      new-in (seen _ replaying _ adding a reading _ leaving _) = a
      desk-in : S.Served Q → S.Desk Q
      desk-in (seen _ replaying _ adding _ reading _ leaving d) = d

      makes-is : {u : Nat} {d : S.Desk Q} (s : S.Served Q) → new-in s ≡ u → desk-in s ≡ d → Makes u d s
      makes-is (seen _ replaying _ adding _ reading _ leaving _) refl refl = makes

    record Paged (L C P I S T : Nat) (h : Store) (s : S.Served Q) : Set where
      field
        {new}     : Nat
        {session} : SessionIn h Answer
        short     : new ≤ L
        further   : At first t h (T + new) session
        said      : Makes new (alone Q q first C (P - new) I S (T + new) h session) s

    paged : (L : Nat) (r : Request) (C P I S T : Nat) (h : Store) (x : SessionIn h Answer) → At first t h T x → Request.quota r ≤ L
          → Paged L C P I S T h (Inner.serve-one (tell 0 (page r)) (alone Q q first C P I S T h x))
    paged L r@(k answers-within n) C P I S T h x a l = record
      { short   = ≤-trans u (smaller n P) L (used-most r′ (after T)) (≤-trans (smaller n P) n L (fst (smaller-of n P)) l)
      ; further = fst (snd g)
      ; said    = makes-is served (trans (cong fst parts) (cong new-in (snd (snd g)))) (trans (cong snd parts) (cong desk-in (snd (snd g)))) }
      where
      r′ = cut-to P r
      u  = used-by r′ (after T)
      g  = page-is Q q first r′ C P I S T h x a (snd (smaller-of n P))
      hs = (0 , held q first T (ready h x)) ∷ []
      served = Inner.serve-one (tell 0 (page r)) (alone Q q first C P I S T h x)
      both : (T′ : Nat) (s : D.Served Q) → (new-in (S.settle Q P T′ r s) , desk-in (S.settle Q P T′ r s)) ≡ (new-in (S.settle Q P T′ r′ s) , desk-in (S.settle Q P T′ r′ s))
      both T′ (D.seen _ replaying _ reading _ leaving _) = refl
      once : smaller (smaller n P) P ≡ smaller n P
      once = smaller-is (smaller n P) P (snd (smaller-of n P))
      asked : (T′ : Nat) → (new-in (Inner.page-for 0 r P T′ (D.desk C I S 1 hs)) , desk-in (Inner.page-for 0 r P T′ (D.desk C I S 1 hs)))
                         ≡ (new-in (Inner.page-for 0 r′ P T′ (D.desk C I S 1 hs)) , desk-in (Inner.page-for 0 r′ P T′ (D.desk C I S 1 hs)))
      asked zero    rewrite once = both zero (D.Serving.serve-one Q reserving (tell 0 (page r′)) (D.desk C I S 1 hs))
      asked (suc _) rewrite once = both (suc _) (D.Serving.serve-one Q reserving (tell 0 (page r′)) (D.desk C I S 1 hs))
      parts : (new-in served , desk-in served) ≡ (new-in (Inner.serve-one (tell 0 (page r′)) (alone Q q first C P I S T h x)) , desk-in (Inner.serve-one (tell 0 (page r′)) (alone Q q first C P I S T h x)))
      parts = asked T

    --------------------------------------------------------------------
    -- All pages, from a search that is ready

    private
      Declines : Set
      Declines = σ ≡ refuse-it

    -- n new transitions from T on, by at most m pages, with C free.
    record Bounded (L m C T n : Nat) : Set where
      constructor bounded
      field
        by-pages  : n ≤ m * L
        by-search : T + n ≤ N
        by-credit : Declines → (n ≡ 0) ⊎ ((T ≤ C) × (T + n ≤ C + L))

    private
      nothing-new : (L m C T : Nat) → T ≤ N → Bounded L m C T 0
      nothing-new L m C T v = bounded tt (subst (_≤ N) (sym (+-zero T)) v) λ _ → inl refl

      one-then : {L m C T u n : Nat} → u ≤ L → (Declines → T ≤ C) → Bounded L m C (T + u) n → Bounded L (suc m) C T (u + n)
      one-then {L} {m} {C} {T} {u} {n} l c (bounded p s e) = bounded (≤-both u L n (m * L) l p) (subst (_≤ N) (assoc T u n) s) λ j → inr (c j , subst (_≤ C + L) (assoc T u n) (by j (e j)))
        where
        by : Declines → (n ≡ 0) ⊎ ((T + u ≤ C) × ((T + u) + n ≤ C + L)) → (T + u) + n ≤ C + L
        by j (inl refl)    = subst (_≤ C + L) (sym (+-zero (T + u))) (≤-both T C u L (c j) l)
        by j (inr (_ , q)) = q

      none-later : (C : Nat) (hs : D.Table Q) → all-new (as-lines (S.Serving.at-the-cap Q reserving C hs)) ≡ 0
      none-later C []                            = refl
      none-later C ((n , held q first T z) ∷ hs) = by (S.Serving.settled Q reserving q first T C z)
        where
        by : (g : G.Guarded _) → all-new (as-lines (S.Serving.then-on Q reserving n q first hs g)) ≡ 0
        by (_ G.charging _ leaving client _ C _) = none-later C hs

      at-the-end : (why : Shows Q) (d : S.Desk Q) → all-new (closing why d) ≡ 0
      at-the-end why (D.desk C _ _ _ hs with-pages _) = none-later C hs

    private
      stops-or-goes-on : (rs : List Request) (o : Shows Q) → (if-paged Q 0 rs o ≡ done) ⊎ (if-paged Q 0 rs o ≡ pages-of Q 0 rs)
      stops-or-goes-on rs (passed (S.passed (D.told (G.passed (answered _ _ _)))))   = inr refl
      stops-or-goes-on rs (passed (S.passed (D.told (G.passed there))))              = inl refl
      stops-or-goes-on rs (passed (S.passed (D.told (G.passed (suspended _)))))      = inl refl
      stops-or-goes-on rs (passed (S.passed (D.told (G.passed (out-of-credit _)))))  = inl refl
      stops-or-goes-on rs (passed (S.passed (D.told (G.passed no-such-number))))     = inl refl
      stops-or-goes-on rs (passed (S.passed (D.told (G.declined _ _))))              = inl refl
      stops-or-goes-on rs (passed (S.passed (D.refused _)))                          = inl refl
      stops-or-goes-on rs (passed (S.passed D.out-of-input))                         = inl refl
      stops-or-goes-on rs (passed (S.passed D.no-slot))                              = inl refl
      stops-or-goes-on rs (passed (S.passed (D.unfunded _ _)))                       = inl refl
      stops-or-goes-on rs (passed (S.passed (D.opened _ _)))                         = inl refl
      stops-or-goes-on rs (passed (S.passed (D.its-text _)))                         = inl refl
      stops-or-goes-on rs (passed (S.passed D.no-text))                              = inl refl
      stops-or-goes-on rs (passed (S.passed D.closed))                               = inl refl
      stops-or-goes-on rs (passed (S.passed D.nobody))                               = inl refl
      stops-or-goes-on rs (passed (S.passed D.out-of-commands))                      = inl refl
      stops-or-goes-on rs (passed (S.out-of-pages _ _))                              = inl refl
      stops-or-goes-on rs (passed (S.at-the-end _ _))                                = inl refl
      stops-or-goes-on rs withheld                                                   = inl refl
      stops-or-goes-on rs Room.out-of-room                                           = inl refl

    from-ready : (L : Nat) (rs : List Request) → None-above L rs → (m C P I S R T : Nat) (h : Store) (x : SessionIn h Answer) → At first t h T x
               → Bounded L m C T (all-new (serve m (pages-of Q 0 rs) (alone Q q first C P I S T h x with-room R)))
    from-ready L []       l       zero    C P I S R T h x a = nothing-new L zero C T (W.within-all first t a)
    from-ready L []       l       (suc m) C P I S R T h x a = nothing-new L (suc m) C T (W.within-all first t a)
    from-ready L (r ∷ rs) l       zero    C P I S R T h x a = nothing-new L zero C T (W.within-all first t a)
    from-ready L (r ∷ rs) (l , ls) (suc m) C P I S R T h x a = by (R < length notice + owed (table-of Q d))
      where
      d = alone Q q first C P I S T h x
      v = W.within-all first t a
      k = if-paged Q 0 rs
      s = Inner.serve-one (tell 0 (page r)) d
      Fine : Served → Set
      Fine z = Bounded L (suc m) C T (all-new (serve-then m k z))

      -- The page is made, and its reply is sent or not.
      goes : (old : S.Desk Q) → (Declines → T ≤ C) → Fine (taken (just old) R s)
      goes old c = to-it g said
        where
        g = paged L r C P I S T h x a l
        open Paged g
        to-it : Paged L C P I S T h s → {s′ : S.Served Q} → Makes new (alone Q q first C (P - new) I S (T + new) h session) s′ → Fine (taken (just old) R s′)
        to-it _ (makes {o} {n} {i}) = if-short (R < length (wire o) + owed (table-of Q (alone Q q first C (P - new) I S (T + new) h session)))
          where
          on : {rest : Caller Q} → (rest ≡ done) ⊎ (rest ≡ pages-of Q 0 rs) → (R′ : Nat) → Bounded L m C (T + new) (all-new (serve m rest (alone Q q first C (P - new) I S (T + new) h session with-room R′)))
          on (inl refl) R′ = nothing-new L m C (T + new) (W.within-all first t further)
          on (inr refl) R′ = from-ready L rs ls m C (P - new) I S R′ (T + new) h session further
          if-short : (b : Bool) → Fine (settle b (just old) R (seen o replaying n adding new reading i leaving alone Q q first C (P - new) I S (T + new) h session))
          if-short true  = one-then short c (nothing-new L m C (T + new) (W.within-all first t further))
          if-short false = one-then short c (on (stops-or-goes-on rs (passed o)) (R - length (wire o)))

      -- With less free than T.
      declines : (σ′ : When-short) → σ ≡ σ′ → suc C ≤ T → Fine (M.Returning.page-with Q σ wire notice full (M.not-paid T C) σ′ 0 r d R)
      declines keep-it   j p = goes d λ i → ⊥-elim (not-both (trans (sym i) j))
        where
        not-both : refuse-it ≡ keep-it → ⊥
        not-both ()
      declines refuse-it j p = if-short (R < length (wire (S.passed (D.told (G.declined T C)))) + owed (table-of Q d))
        where
        if-short : (b : Bool) → Fine (settle b (just d) R (declined T C d))
        if-short true  = nothing-new L (suc m) C T v
        if-short false = nothing-new L (suc m) C T v

      served : (b : Bool) → (C < T) ≡ b → Fine (page-with (way-back 0 d) σ 0 r d R)
      served true  e rewrite e = declines σ refl (is-below C T e)
      served false e rewrite e = with-way (Inner.serve-one (tell 0 (move-to h)) d)
        where
        with-way : (z : S.Served Q) → Fine (page-with (set-aside z) σ 0 r d R)
        with-way (seen _ replaying _ adding _ reading _ leaving (D.desk C′ I′ S′ N′ hs with-pages P′)) = goes (D.desk C′ I′ S′ N′ hs with-pages P′) λ _ → isn't-below C T e

      by : (closed : Bool) → Fine (unless′ closed (tell 0 (page r)) d R)
      by true  = subst (Bounded L (suc m) C T) (sym (at-the-end Room.out-of-room d)) (nothing-new L (suc m) C T v)
      by false = served (C < T) refl

    --------------------------------------------------------------------
    -- From the text

    from-text : (L : Nat) (rs : List Request) → None-above L rs → (b : Budget) (limit T : Nat) (h : Store) → T ≤ N
              → Bounded L (Budget.commands b - 2) (Budget.credit b - T) T (all-new (Desks.at-desk Q σ wire notice full b (going-on Q limit q h (text Q q first T) rs)))
    from-text L rs ls (budget C P R I S m) limit T h v = subst (λ l → Goal (all-new l)) (sym (as-scanned Q σ wire notice full m C P R I S k)) (starts (R < for-end))
      where
      k = going-on Q limit q h (text Q q first T) rs
      Goal : Nat → Set
      Goal = Bounded L (m - 2) (C - T) T
      none : Goal 0
      none = nothing-new L (m - 2) (C - T) T v
      none-if : {n : Nat} → n ≡ 0 → Goal n
      none-if e = subst Goal (sym e) none

      -- The second command.
      replays : (m′ I′ S′ R′ : Nat) → m ≡ suc m′ → T ≤ C → Goal (all-new (serve m′ (ask (tell 0 (work T)) (if-there Q 0 rs)) (fresh Q q first C P I′ S′ T h with-room R′)))
      replays zero     I′ S′ R′ j c = none-if (at-the-end (passed (S.passed D.out-of-commands)) (fresh Q q first C P I′ S′ T h))
      replays (suc m″) I′ S′ R′ j c = by (R′ < length notice + owed (table-of Q d))
        where
        d = fresh Q q first C P I′ S′ T h
        g = replay-is Q q first C P I′ S′ T h v c
        Fine : Served → Set
        Fine z = Goal (all-new (serve-then m″ (if-there Q 0 rs) z))
        d′ = alone Q q first (C - T) P I′ S′ T h (fst g)
        if-short : (b : Bool) → Fine (settle b nothing R′ (seen S.passed (D.told (G.passed there)) replaying T adding 0 reading 0 leaving d′))
        if-short true  = none
        if-short false = subst (λ m → Bounded L (m - 2) (C - T) T (all-new (serve m″ (pages-of Q 0 rs) (d′ with-room _)))) (sym j) (from-ready L rs ls m″ (C - T) P I′ S′ _ T h (fst g) (fst (snd g)))
        by : (closed : Bool) → Fine (unless′ closed (tell 0 (work T)) d R′)
        by true  = none-if (at-the-end Room.out-of-room d)
        by false = subst (λ s → Fine (taken nothing R′ s)) (sym (snd (snd g))) (if-short (R′ < length (wire (S.passed (D.told (G.passed there)))) + owed (table-of Q d′)))

      -- The first one. Whatever is wrong with the text or the budget, the caller stops.
      module _ (m′ : Nat) (j : m ≡ suc m′) (d₀ : S.Desk Q) where
        Fine : Served → Set
        Fine z = Goal (all-new (serve-then m′ (if-opened Q rs) z))

        said-no : (o : S.Seen Q) (i : Nat) (d : S.Desk Q) → if-opened Q rs (passed o) ≡ done → Fine (taken (just d₀) R (seen o replaying 0 adding 0 reading i leaving d))
        said-no o i d e = if-short (R < length (wire o) + owed (table-of Q d))
          where
          if-short : (b : Bool) → Fine (settle b (just d₀) R (seen o replaying 0 adding 0 reading i leaving d))
          if-short true  = none
          if-short false = subst (λ c → Goal (all-new (serve m′ c (d with-room (R - length (wire o)))))) (sym e) none

        said-yes : (S′ i : Nat) → T ≤ C → Fine (taken (just d₀) R (seen S.passed (D.opened 0 T) replaying 0 adding 0 reading i leaving fresh Q q first C P (I - i) S′ T h))
        said-yes S′ i c = if-short (R < length (wire (S.passed (D.opened 0 T))) + owed (table-of Q (fresh Q q first C P (I - i) S′ T h)))
          where
          if-short : (b : Bool) → Fine (settle b (just d₀) R (seen S.passed (D.opened 0 T) replaying 0 adding 0 reading i leaving fresh Q q first C P (I - i) S′ T h))
          if-short true  = none
          if-short false = replays m′ (I - i) S′ (R - length (wire (S.passed (D.opened 0 T)))) j c

        opens : (S : Nat) → Fine (taken (just d₀) R (Inner.serve-one (open-text limit as-stored q h (text Q q first T)) (S.opening-desk Q C P I S)))
        opens zero    = said-no (S.passed D.no-slot) _ _ refl
        opens (suc S) = readable (within (smaller limit I) (text Q q first T)) refl
          where
          readable : (b : Bool) → within (smaller limit I) (text Q q first T) ≡ b → Fine (taken (just d₀) R (Inner.serve-one (open-text limit as-stored q h (text Q q first T)) (S.opening-desk Q C P I (suc S))))
          readable true  w = funded (C < T) refl
            where
            funded : (b : Bool) → (C < T) ≡ b → Fine (taken (just d₀) R (Inner.serve-one (open-text limit as-stored q h (text Q q first T)) (S.opening-desk Q C P I (suc S))))
            funded true  e = subst (λ s → Fine (taken (just d₀) R s)) (sym (unpaid-is Q q first limit C P I S T h w (is-below C T e))) (said-no (S.passed (D.unfunded T C)) _ _ refl)
            funded false e = subst (λ s → Fine (taken (just d₀) R s)) (sym (opening-is Q q first limit C P I S T h w (isn't-below C T e))) (said-yes S _ (isn't-below C T e))
          readable false w rewrite w with I < limit
          ... | true  = said-no (S.passed D.out-of-input) _ _ refl
          ... | false = said-no (S.passed (D.refused _)) _ _ refl

      commands : (m′ : Nat) → m ≡ m′ → Goal (all-new (serve m′ k (S.opening-desk Q C P I S with-room R)))
      commands zero     j = none
      commands (suc m′) j = by (R < length notice + for-end)
        where
        by : (closed : Bool) → Goal (all-new (serve-then m′ (if-opened Q rs) (unless′ closed (open-text limit as-stored q h (text Q q first T)) (S.opening-desk Q C P I S) R)))
        by true  = none
        by false = opens m′ j (S.opening-desk Q C P I S) S

      starts : Bool → Goal (all-new (all-lines m k (start C P R I S)))
      starts _ with R < for-end
      ... | false = commands m refl
      ... | true with R < length notice
      ...   | true  = none
      ...   | false = none
