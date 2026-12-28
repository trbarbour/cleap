{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31M, what holds of the desk that adds the number, for every client of Saved.Opening, every
-- caller, all limits, both ways without credit, and every way of writing.
--
--   `moving-adds`     why it can: after a move of a ready search that is paid, a scan gives the sums from
--                     before with its number added to the replays. Nothing is assumed of the desk;
--   `as-joined`       each command is served as at CA30S's desk, with the same desk and sums afterwards;
--   `same-lines`, `same-books`   so all lines, all charges and all sums are CA30S's, up to the last frames;
--   `limits`          and CA30M's theorem holds of these lines;
--   `set-aside-once`  after a page that isn't sent the number is set aside once, taken from what is free,
--   `not-again`       and another page of that search sets nothing aside before it is replayed;
--   `short-at`, `paid-at`   with less than T free nothing is set aside, and with T it is;
--   `for-good`        when a number is larger than all credit that is left, set aside or not, no page of
--                     a search at that number, or further on, is ever paid for again.
module CA31M.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_; ≤-refl)
open import Agda.Builtin.Nat using (_<_; _==_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request)
open import CA11J.RoundsStores using (SessionIn) renaming (Keeping to Store)
open import CA19J.Runs using (≤-trans)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (client; Standing; replaying; ready; work; page; move-to; begun) renaming (refused to is-refused)
open import CA24A.Declining as G using ()
open import CA25I.Desk using (Held; held; Command; open-text; tell; text-of; close)
open import CA25J.Frugal using (safely; frugal)
import CA26Q.Desk as D
import CA26Q.Right as R
open D using (reserving; aside-for)
open import CA27Q.Shared as S using (seen_replaying_adding_reading_leaving_; _with-pages_)
import CA27Q.Right as SR
open import Saved.Opening using (Queries)
import CA29K.Right as KR
open import CA29K.Room as Room using (Shows; withheld; Line; Caller; done; ask; table-of; _with-room_)
open import CA30L.Kept using (Sums; owing; at-once; Desk; _with-room_owing_and_)
import CA30L.Right as LR
open import CA30M.Returning as M using (When-short; keep-it; refuse-it)
import CA30M.Right as MR
import CA30S.Joined as J
import CA30S.Right as JR
open import CA31M.Adding

private
  at-once-is : (w : Sums) → at-once w ≡ w
  at-once-is (owing zero    zero)    = refl
  at-once-is (owing zero    (suc _)) = refl
  at-once-is (owing (suc _) zero)    = refl
  at-once-is (owing (suc _) (suc _)) = refl

  swap : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
  swap zero    b c = refl
  swap (suc a) b c = trans (cong suc (swap a b c)) (up b (a + c))
    where
    up : (b n : Nat) → suc (b + n) ≡ b + suc n
    up zero    n = refl
    up (suc b) n = cong suc (up b n)

  both : {a b c d : Nat} → a ≡ b → c ≡ d → owing a c ≡ owing b d
  both refl refl = refl

  found-one : {A : Set} {x y : A} → just x ≡ just y → x ≡ y
  found-one {A} {x} = cong by
    where
    by : Maybe A → A
    by (just y) = y
    by nothing  = x

  is-less : (a b : Nat) → suc a ≤ b → (a < b) ≡ true
  is-less zero    (suc b) p = refl
  is-less (suc a) (suc b) p = is-less a b p

  up-to : (a n : Nat) → a ≤ a + n
  up-to zero    n = tt
  up-to (suc a) n = up-to a n

  up-from : (n a : Nat) → a ≤ n + a
  up-from zero    a = ≤-refl a
  up-from (suc n) a = one-more a (n + a) (up-from n a)
    where
    one-more : (a b : Nat) → a ≤ b → a ≤ suc b
    one-more zero    b       p = tt
    one-more (suc a) (suc b) p = one-more a b p

module _ (Q : Queries) (σ : When-short) (wire : S.Seen Q → List Symbol) (notice full : List Symbol) where
  open Queries Q
  open Adding Q σ wire notice full
  private
    module Shared = S.Serving Q reserving
    module Inner  = D.Serving Q reserving
    module Before = J.Joined Q σ wire notice full

  scan   = LR.scan Q wire notice full
  Agrees = LR.Agrees Q wire notice full

  --------------------------------------------------------------------
  -- A move of a ready search

  private
    raised : (T : Nat) (before : D.Table Q) (hs hs′ : D.Table Q) → R.aside Q hs′ ≡ T + R.aside Q hs → R.aside Q (D.back-to Q before hs′) ≡ T + R.aside Q (D.back-to Q before hs)
    raised T []                               hs hs′ e = e
    raised T (x@(_ , held _ _ _ z) ∷ before) hs hs′ e = raised T before (x ∷ hs) (x ∷ hs′) (trans (cong (aside-for reserving z +_) e) (swap (aside-for reserving z) T (R.aside Q hs)))

    -- The replays, whatever else is open.
    asides : (n : Nat) (h : Store) (d : D.Desk Q) {q : Query} {first T : Nat} {x : SessionIn h Answer} → D.at Q n (R.open-in Q d) ≡ just (held q first T (ready h x)) → (R.free-in Q d < T) ≡ false
           → R.aside Q (R.open-in Q (R.next Q (Inner.serve-one (tell n (move-to h)) d))) ≡ T + R.aside Q (R.open-in Q d)
    asides n h (D.desk C I S N hs) i p with D.look-up Q [] n hs | R.finds Q [] n hs
    ... | D.nowhere | j = ⊥-elim (absurd (trans (sym j) i))
      where
      absurd : {x : Held Q} → nothing ≡ just x → ⊥
      absurd ()
    ... | D.found before y behind | j , k = by y (found-one (trans (sym j) i)) p k
      where
      begins : (q : Query) (first T : Nat) (x : SessionIn h Answer) → (C < T) ≡ false
             → R.aside Q (R.open-in Q (R.next Q (Inner.answered-by before q first I S N n behind (safely tree first q (move-to h) (client T C (ready h x)))))) ≡ T + R.aside Q (D.back-to Q before ((n , held q first T (ready h x)) ∷ behind))
      begins q first T x p rewrite p = at T
        where
        at : (T : Nat) → R.aside Q (R.open-in Q (R.next Q (Inner.answered-by before q first I S N n behind (G.let-through (frugal tree first q (move-to h) (client T C (ready h x))))))) ≡ T + R.aside Q (D.back-to Q before ((n , held q first T (ready h x)) ∷ behind))
        at zero    = raised 0 before ((n , held q first 0 (ready h x)) ∷ behind) ((n , held q first 0 (ready h _)) ∷ behind) refl
        at (suc r) = raised (suc r) before ((n , held q first (suc r) (ready h x)) ∷ behind) ((n , held q first (suc r) (replaying h r _)) ∷ behind) refl
      by : (y : Held Q) {q : Query} {first T : Nat} {x : SessionIn h Answer} → y ≡ held q first T (ready h x) → (C < T) ≡ false → hs ≡ D.back-to Q before ((n , y) ∷ behind)
         → R.aside Q (R.open-in Q (R.next Q (Inner.told-at (move-to h) C I S N n hs (D.found before y behind)))) ≡ T + R.aside Q hs
      by _ {q} {first} {T} {x} refl p refl = begins q first T x p

  moving-adds : (n : Nat) (h : Store) (d : S.Desk Q) {q : Query} {first T : Nat} {x : SessionIn h Answer} → D.at Q n (table-of Q d) ≡ just (held q first T (ready h x)) → (MR.free-of Q d < T) ≡ false
              → scan (table-of Q (SR.next Q (Shared.serve-one (tell n (move-to h)) d))) ≡ set-aside-too T (scan (table-of Q d))
  moving-adds n h d@(d₀@(D.desk _ _ _ _ _) with-pages P) {T = T} i p = both
    (MR.same-owed Q σ wire notice full d (SR.next Q s) (MR.told-stays Q n (move-to h) d tt))
    (trans (cong (R.aside Q) (trans (table-is (SR.next Q s)) (cong (R.open-in Q) (SR.Same-inside.same-desk (SR.one-inside Q (tell n (move-to h)) d₀ P))))) (asides n h d₀ i p))
    where
    s = Shared.serve-one (tell n (move-to h)) d
    table-is : (d : S.Desk Q) → table-of Q d ≡ SR.open-now Q d
    table-is (D.desk _ _ _ _ _ with-pages _) = refl

  --------------------------------------------------------------------
  -- One command

  private
    -- What there is to come back to, here and at CA30M's desk, with the sums that a scan gives there.
    data Same (n : Nat) (d : S.Desk Q) : Way-back → M.Way-back Q → Set where
      comes  : {T : Nat} (h : Store) → let d′ = SR.next Q (Shared.serve-one (tell n (move-to h)) d) in scan (table-of Q d′) ≡ set-aside-too T (scan (table-of Q d))
             → Same n d (setting-aside T comes-to d′) (M.comes-to d′)
      short  : {T C : Nat} → Same n d (not-paid T C) (M.not-paid T C)
      neither : Same n d no-page M.no-page

    set-aside-is : (s : S.Served Q) → Pages.set-aside s ≡ M.comes-to (SR.next Q s)
    set-aside-is (seen _ replaying _ adding _ reading _ leaving (D.desk _ _ _ _ _ with-pages _)) = refl

    ways : (n : Nat) (d : S.Desk Q) → Same n d (way-back n d) (Pages.way-back n d)
    ways n d@(D.desk C _ _ _ hs with-pages _) with D.at Q n hs in i
    ... | nothing                             = neither
    ... | just (held _ _ _ (replaying _ _ _)) = neither
    ... | just (held _ _ _ is-refused)        = neither
    ... | just (held q first T (ready h x)) with C < T in p
    ...   | true  = short
    ...   | false = subst (λ b → Same n d (from-there T b) b) (sym (set-aside-is (Shared.serve-one (tell n (move-to h)) d))) (comes h (moving-adds n h d i p))

    page-same : (n : Nat) (r : Request) (d : S.Desk Q) (R : Nat) {b : Way-back} {b′ : M.Way-back Q} → Same n d b b′ → (σ : When-short)
              → let w = scan (table-of Q d) ; rest = at-once (before-it (tell n (page r)) (table-of Q d) w) in page-with b σ n r d R w rest ≡ Before.page-with b′ σ n r d R w rest
    page-same n r d R (comes {T} h e) σ = cong (λ back → returning n r d R rest back d′) (cong at-once (trans (sym e) (trans (sym (moved m (LR.step-right Q wire notice full (tell n (move-to h)) d))) (cong (Before.more n (D.at Q n (table-of Q d′))) (sym (at-once-is _))))))
      where
      m    = Shared.serve-one (tell n (move-to h)) d
      d′   = SR.next Q m
      w′   = before-it (tell n (page r)) (table-of Q d) (scan (table-of Q d))
      rest = at-once w′
      moved : (s : S.Served Q) → LR.Kept-right Q wire notice full (tell n (move-to h)) d s → Before.more n (D.at Q n (table-of Q (SR.next Q s))) w′ ≡ scan (table-of Q (SR.next Q s))
      moved (seen _ replaying _ adding _ reading _ leaving _) e = e
    page-same n r d R neither _         = refl
    page-same n r d R short   keep-it   = refl
    page-same n r d R short   refuse-it = refl

  as-joined : (c : Command Q) (d : Desk Q) → Agrees d → serve-one c d ≡ Before.serve-one c d
  as-joined c (d with-room R owing f and a) e = subst (λ w → at-sums w) (sym e) (by (R < length notice + Scan.owed (table-of Q d)) c)
    where
    at-sums : Sums → Set
    at-sums (owing f a) = serve-one c (d with-room R owing f and a) ≡ Before.serve-one c (d with-room R owing f and a)
    by : (short : Bool) (c : Command Q) → unless short c d R (scan (table-of Q d)) ≡ Before.unless short c d R (scan (table-of Q d))
    by true  c                       = refl
    by false (tell n (page r))       = page-same n r d R (ways n d) σ
    by false (tell _ (work _))       = refl
    by false (tell _ (move-to _))    = refl
    by false (open-text _ _ _ _ _)   = refl
    by false (text-of _)             = refl
    by false (close _)               = refl

  --------------------------------------------------------------------
  -- All commands

  same-serve : (m : Nat) (k : Caller Q) (d : Desk Q) → Agrees d → serve m k d ≡ Before.serve m k d
  same-serve m       done      d e = by m
    where
    by : (m : Nat) → serve m done d ≡ Before.serve m done d
    by zero    = refl
    by (suc m) = refl
  same-serve zero    (ask _ _) (d with-room _ owing _ and _) e = refl
  same-serve (suc m) (ask c k) d e = trans (cong (serve-then m k) (as-joined c d e)) (on (Before.serve-one c d) (snd (JR.as-scanned Q σ wire notice full c d e)))
    where
    on : (t : Served) → LR.All-agree Q wire notice full t → serve-then m k t ≡ Before.serve-then m k t
    on (shut _)                           _ = refl
    on (o again _ new _ reading _ then d) e = cong (_ ∷_) (same-serve m (k o) d e)

  same-lines : (m C P R I S : Nat) (k : Caller Q) → all-lines m k (start C P R I S) ≡ Before.all-lines m k (start C P R I S)
  same-lines m C P R I S k with R < Scan.for-end
  ... | true  = refl
  ... | false = same-serve m k _ refl

  same-books : (m : Nat) (k : Caller Q) (d : Desk Q) → Agrees d → books m k d ≡ Before.books m k d
  same-books m       done      d e = by m
    where
    by : (m : Nat) → books m done d ≡ Before.books m done d
    by zero    = refl
    by (suc m) = refl
  same-books zero    (ask _ _) d e = refl
  same-books (suc m) (ask c k) d e = trans (cong (books-then m k d) (as-joined c d e)) (on (Before.serve-one c d) (snd (JR.as-scanned Q σ wire notice full c d e)))
    where
    on : (t : Served) → LR.All-agree Q wire notice full t → books-then m k d t ≡ Before.books-then m k d t
    on (shut _)                            _ = refl
    on (o again _ new _ reading _ then d′) e = cong (_ ∷_) (same-books m (k o) d′ e)

  limits : (m C P R I S : Nat) (k : Caller Q) → KR.Limits Q wire notice full m C P R I S (all-lines m k (start C P R I S))
  limits m C P R I S k = subst (KR.Limits Q wire notice full m C P R I S) (sym (same-lines m C P R I S k)) (JR.limits Q σ wire notice full m C P R I S k)

  --------------------------------------------------------------------
  -- What is set aside, and when it can't be

  private
    not-short : (a b : Nat) → b ≤ a → (a < b) ≡ false
    not-short a       zero    p = refl
    not-short (suc a) (suc b) p = not-short a b p

    way-there : (n : Nat) (d : S.Desk Q) {x : Maybe (Held Q)} → D.at Q n (table-of Q d) ≡ x → way-back n d ≡ way-at n d (MR.free-of Q d) x
    way-there n d@(D.desk C _ _ _ _ with-pages _) e = cong (way-at n d C) e

    table-is : (d : S.Desk Q) → SR.open-now Q d ≡ table-of Q d
    table-is (D.desk _ _ _ _ _ with-pages _) = refl

  -- With less than T free there is no desk to come back to.
  short-at : (n : Nat) (d : S.Desk Q) {q : Query} {first T : Nat} {h : Store} {x : SessionIn h Answer} → D.at Q n (table-of Q d) ≡ just (held q first T (ready h x)) → suc (MR.free-of Q d) ≤ T
           → way-back n d ≡ not-paid T (MR.free-of Q d)
  short-at n d {q} {first} {T} {h} {x} i p = trans (way-there n d i) there
    where
    there : way-at n d (MR.free-of Q d) (just (held q first T (ready h x))) ≡ not-paid T (MR.free-of Q d)
    there rewrite is-less (MR.free-of Q d) T p = refl

  private
    way-paid : (n : Nat) (d : S.Desk Q) {q : Query} {first T : Nat} {h : Store} {x : SessionIn h Answer} → D.at Q n (table-of Q d) ≡ just (held q first T (ready h x)) → T ≤ MR.free-of Q d
             → way-back n d ≡ setting-aside T comes-to (SR.next Q (Shared.serve-one (tell n (move-to h)) d))
    way-paid n d {q} {first} {T} {h} {x} i p = trans (way-there n d i) there
      where
      there : way-at n d (MR.free-of Q d) (just (held q first T (ready h x))) ≡ setting-aside T comes-to (SR.next Q (Shared.serve-one (tell n (move-to h)) d))
      there rewrite not-short (MR.free-of Q d) T p = cong (from-there T) (set-aside-is (Shared.serve-one (tell n (move-to h)) d))

    move-pays : (n : Nat) (d : S.Desk Q) → SR.AllRight Q d → {q : Query} {first T : Nat} {h : Store} {x : SessionIn h Answer} → D.at Q n (table-of Q d) ≡ just (held q first T (ready h x)) → T ≤ MR.free-of Q d
              → MR.Paid-first Q T d (SR.next Q (Shared.serve-one (tell n (move-to h)) d))
    move-pays n d f {T = T} {h} i p = MR.move-pays Q n h d f (trans (cong (D.at Q n) (table-is d)) i) (not-short _ T p)

  -- With T free there is. T are taken from what is free, and that is all that is set aside.
  paid-at : (n : Nat) (d : S.Desk Q) → SR.AllRight Q d → {q : Query} {first T : Nat} {h : Store} {x : SessionIn h Answer} → D.at Q n (table-of Q d) ≡ just (held q first T (ready h x)) → T ≤ MR.free-of Q d
          → Σ (S.Desk Q) λ d′ → (way-back n d ≡ setting-aside T comes-to d′) × MR.Paid-first Q T d d′
  paid-at n d f i p = _ , (way-paid n d i p , move-pays n d f i p)

  private
    in-desk : Desk Q → S.Desk Q
    in-desk (d with-room _ owing _ and _) = d

    after : Served → S.Desk Q
    after (shut d)                            = d
    after (_ again _ new _ reading _ then d) = in-desk d

    not-sent : Served → Set
    not-sent (shut _)                            = ⊥
    not-sent (o again _ new _ reading _ then _) = o ≡ withheld

    -- Whatever is set aside, a page that isn't sent leads to that desk.
    goes-back : (n : Nat) (r : Request) (d d′ : S.Desk Q) (R : Nat) (rest back : Sums) → let s = Shared.serve-one (tell n (page r)) d in
                not-sent (returning n r d R rest back d′) → after (returning n r d R rest back d′) ≡ Room.charged Q d′ (SR.new Q s) (SR.read Q s)
    goes-back n r d d′ R rest@(owing _ _) back@(owing _ _) = by (Shared.serve-one (tell n (page r)) d)
      where
      c = tell n (page r)
      by : (s : S.Served Q) → let t = Before.taken c (as-before d′ back) R rest s in not-sent t → after t ≡ Room.charged Q d′ (SR.new Q s) (SR.read Q s)
      by s@(seen o replaying _ adding _ reading _ leaving e) = on (at-once (Before.after-it c o (table-of Q e) rest))
        where
        on : (w : Sums) → let t = judged (as-before d′ back) R s w in not-sent t → after t ≡ Room.charged Q d′ (SR.new Q s) (SR.read Q s)
        on (owing f a) = which (R < length (wire o) + f)
          where
          which : (b : Bool) → let t = Before.settle b (as-before d′ back) R s (owing f a) in not-sent t → after t ≡ Room.charged Q d′ (SR.new Q s) (SR.read Q s)
          which true  _  = refl
          which false ()

    -- Where a name was found, another search can stand under it.
    Look : Nat → D.Found Q → Set
    Look n D.nowhere         = ⊤
    Look n (D.found b _ bh) = (y : Held Q) → D.at Q n (D.back-to Q b ((n , y) ∷ bh)) ≡ just y

    looks : (b : D.Table Q) (n : Nat) (hs : D.Table Q) → ((ys : D.Table Q) → D.at Q n (D.back-to Q b ys) ≡ D.at Q n ys) → Look n (D.look-up Q b n hs)
    looks b n []             free = tt
    looks b n ((m , x) ∷ hs) free with m == n in e
    ... | true  = λ y → trans (free ((n , y) ∷ hs)) (here y)
      where
      itself : (n : Nat) → (n == n) ≡ true
      itself zero    = refl
      itself (suc n) = itself n
      here : (y : Held Q) → D.at Q n ((n , y) ∷ hs) ≡ just y
      here y rewrite itself n = refl
    ... | false = looks ((m , x) ∷ b) n hs λ ys → trans (free ((m , x) ∷ ys)) (past ys)
      where
      past : (ys : D.Table Q) → D.at Q n ((m , x) ∷ ys) ≡ D.at Q n ys
      past ys rewrite e = refl

    To-replay : Maybe (Held Q) → Set
    To-replay (just (held _ _ _ (replaying _ _ _))) = ⊤
    To-replay (just (held _ _ _ (ready _ _)))       = ⊥
    To-replay (just (held _ _ _ is-refused))        = ⊥
    To-replay nothing                               = ⊥

    moved-back : (n : Nat) (h : Store) (d : D.Desk Q) {q : Query} {first r : Nat} {x : SessionIn h Answer} → D.at Q n (R.open-in Q d) ≡ just (held q first (suc r) (ready h x)) → (R.free-in Q d < suc r) ≡ false
               → To-replay (D.at Q n (R.open-in Q (R.next Q (Inner.serve-one (tell n (move-to h)) d))))
    moved-back n h (D.desk C I S N hs) i p with D.look-up Q [] n hs | R.finds Q [] n hs | looks [] n hs (λ _ → refl)
    ... | D.nowhere | j | _ = absurd (trans (sym j) i)
      where
      absurd : {A : Set} {x : Held Q} → nothing ≡ just x → A
      absurd ()
    ... | D.found before y behind | j , _ | at = by y (found-one (trans (sym j) i)) p
      where
      begins : (q : Query) (first r : Nat) (x : SessionIn h Answer) → (C < suc r) ≡ false
             → To-replay (D.at Q n (R.open-in Q (R.next Q (Inner.answered-by before q first I S N n behind (safely tree first q (move-to h) (client (suc r) C (ready h x)))))))
      begins q first r x p rewrite p = subst To-replay (sym (at _)) tt
      by : (y : Held Q) {q : Query} {first r : Nat} {x : SessionIn h Answer} → y ≡ held q first (suc r) (ready h x) → (C < suc r) ≡ false
         → To-replay (D.at Q n (R.open-in Q (R.next Q (Inner.told-at (move-to h) C I S N n hs (D.found before y behind)))))
      by _ {q} {first} {r} {x} refl p = begins q first r x p

    charged-is : (d : S.Desk Q) (a i : Nat) → (MR.free-of Q (Room.charged Q d a i) ≡ MR.free-of Q d) × (table-of Q (Room.charged Q d a i) ≡ table-of Q d)
    charged-is (D.desk _ _ _ _ _ with-pages _) a i = refl , refl

    -- What a page that isn't sent leads to, for a search that is ready at T, with T free.
    led-to : (n : Nat) (r : Request) (d : Desk Q) {q : Query} {first T : Nat} {h : Store} {x : SessionIn h Answer} → let d₀ = in-desk d ; s = Shared.serve-one (tell n (page r)) d₀ in
             D.at Q n (table-of Q d₀) ≡ just (held q first T (ready h x)) → T ≤ MR.free-of Q d₀ → not-sent (serve-one (tell n (page r)) d)
           → after (serve-one (tell n (page r)) d) ≡ Room.charged Q (SR.next Q (Shared.serve-one (tell n (move-to h)) d₀)) (SR.new Q s) (SR.read Q s)
    led-to n r (d with-room R owing f and a) {T = T} {h} i p = by (R < length notice + f)
      where
      s = Shared.serve-one (tell n (page r)) d
      m = Shared.serve-one (tell n (move-to h)) d
      by : (b : Bool) → let t = unless b (tell n (page r)) d R (owing f a) in not-sent t → after t ≡ Room.charged Q (SR.next Q m) (SR.new Q s) (SR.read Q s)
      by true  ()
      by false rewrite way-paid n d i p = goes-back n r d (SR.next Q m) R (at-once (before-it (tell n (page r)) (table-of Q d) (owing f a))) (at-once (set-aside-too T (owing f a)))

  -- One replay is set aside, and not two: T are taken from what is free, and all that is set aside is
  -- T more. The new work is charged beside it.
  set-aside-once : (n : Nat) (r : Request) (d : Desk Q) → SR.AllRight Q (in-desk d) → {q : Query} {first T : Nat} {h : Store} {x : SessionIn h Answer} → D.at Q n (table-of Q (in-desk d)) ≡ just (held q first T (ready h x))
                 → T ≤ MR.free-of Q (in-desk d) → let t = serve-one (tell n (page r)) d in not-sent t
                 → (T + MR.free-of Q (after t) ≡ MR.free-of Q (in-desk d)) × (R.aside Q (table-of Q (after t)) ≡ T + R.aside Q (table-of Q (in-desk d)))
  set-aside-once n r d f {T = T} {h} i p u = trans (cong (T +_) (trans (cong (MR.free-of Q) e) (fst c))) (MR.Paid-first.from-free g)
    , trans (cong (R.aside Q) (trans (trans (cong (table-of Q) e) (snd c)) (sym (table-is d′)))) (trans (MR.Paid-first.beside-others g) (cong (λ hs → T + R.aside Q hs) (table-is (in-desk d))))
    where
    s  = Shared.serve-one (tell n (page r)) (in-desk d)
    d′ = SR.next Q (Shared.serve-one (tell n (move-to h)) (in-desk d))
    e  = led-to n r d i p u
    c  = charged-is d′ (SR.new Q s) (SR.read Q s)
    g  = move-pays n (in-desk d) f i p

  -- The search has to be replayed then, so another page of it has nothing to come back to, and sets
  -- nothing aside.
  not-again : (n : Nat) (r : Request) (d : Desk Q) {q : Query} {first T : Nat} {h : Store} {x : SessionIn h Answer} → D.at Q n (table-of Q (in-desk d)) ≡ just (held q first (suc T) (ready h x))
            → suc T ≤ MR.free-of Q (in-desk d) → let t = serve-one (tell n (page r)) d in not-sent t → way-back n (after t) ≡ no-page
  not-again n r d@(d₀@(D.desk _ _ _ _ _ with-pages P) with-room _ owing _ and _) {T = T} {h} i p u = none (after t) (subst (λ hs → To-replay (D.at Q n hs)) (sym same-table) (moved-back n h (SR.desk-in Q d₀) i (not-short (MR.free-of Q d₀) (suc T) p)))
    where
    t = serve-one (tell n (page r)) d
    s = Shared.serve-one (tell n (page r)) d₀
    m = Shared.serve-one (tell n (move-to h)) d₀
    same-table : table-of Q (after t) ≡ R.open-in Q (R.next Q (Inner.serve-one (tell n (move-to h)) (SR.desk-in Q d₀)))
    same-table = trans (cong (table-of Q) (led-to n r d i p u)) (trans (snd (charged-is (SR.next Q m) (SR.new Q s) (SR.read Q s))) (trans (sym (table-is (SR.next Q m))) (cong (R.open-in Q) (SR.Same-inside.same-desk (SR.one-inside Q (tell n (move-to h)) (SR.desk-in Q d₀) P)))))
    none : (d : S.Desk Q) → To-replay (D.at Q n (table-of Q d)) → way-back n d ≡ no-page
    none d@(D.desk C _ _ _ hs with-pages _) = at-it (D.at Q n hs)
      where
      at-it : (x : Maybe (Held Q)) → To-replay x → way-at n d C x ≡ no-page
      at-it (just (held _ _ _ (replaying _ _ _))) _ = refl

  -- Credit is spent and never comes back: what is free and what is set aside only get less, whatever the
  -- caller asks. So once a number is larger than both together, no page from it, or from further on, is
  -- paid for. The desk after m commands is CA30M's, and so is this one's.
  for-good : (m : Nat) (k : Caller Q) (d : S.Desk Q) (room : Nat) → SR.AllRight Q d → {T : Nat} → suc (SR.credit-in Q d) ≤ T
           → let d₂ = MR.after-all Q σ wire notice full m k d room in
             (n : Nat) {q : Query} {first T₂ : Nat} {h : Store} {x : SessionIn h Answer} → D.at Q n (table-of Q d₂) ≡ just (held q first T₂ (ready h x)) → T ≤ T₂ → way-back n d₂ ≡ not-paid T₂ (MR.free-of Q d₂)
  for-good m k d room f {T} p n {T₂ = T₂} i q = short-at n d₂ i (≤-trans (suc (MR.free-of Q d₂)) (suc (SR.credit-in Q d)) T₂ less (≤-trans (suc (SR.credit-in Q d)) T T₂ p q))
    where
    d₂ = MR.after-all Q σ wire notice full m k d room
    less : MR.free-of Q d₂ ≤ SR.credit-in Q d
    less = ≤-trans (MR.free-of Q d₂) (SR.credit-in Q d₂) (SR.credit-in Q d) (up-to (MR.free-of Q d₂) _)
      (subst (SR.credit-in Q d₂ ≤_) (KR.Balances.credit (MR.balances Q σ wire notice full m k d room f)) (up-from (KR.all-again Q wire notice full (MR.before Q σ wire notice full m k d room)) (SR.credit-in Q d₂)))
