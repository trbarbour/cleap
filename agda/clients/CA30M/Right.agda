{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30M, what holds of the desk whose pages don't keep the old search, for every client of
-- Saved.Opening, every caller, all limits, both ways without credit, and every way of writing.
--
--   `followed`      each command is served as at CA29K's desk, but for two cases: a page that is
--                   withheld after its replay was set aside, and a page that is declined;
--   `same-reply`    with `keep-it` the reply to a command and its charges are always CA29K's;
--   `paid-first`    the desk to come back to has the same searches at the same numbers. The replay is
--                   taken from what is free, and what is set aside for the others is as it was;
--   `stays-put`     after a page that is withheld every search is where it was;
--   `balances`, `within-room`, `limits`, `recovered`   as at CA29K's desk: all numbers add up, what is
--                   sent fits, and every open search has its last frame;
--   `pages-right`   the answers that are sent are those of the search that never stopped, also
--                   after a replay.
module CA30M.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_; ≤-refl)
open import Agda.Builtin.Nat using (_-_; _<_; _==_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request; more)
open import CA11J.RoundsStores using (Keeping; SessionIn)
open import CA19J.Runs using (≤-trans; ≤-both; +-zero; +-suc)
open import CA20J.Checkpoint using (all-of-it)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (client; Standing; replaying; ready; Event; work; page; move-to; granted) renaming (refused to is-refused)
open import CA23D.Within using (left-after)
open import CA24A.Declining as G using (Guarded; _charging_leaving_)
open import CA25I.Desk using (Held; held; Command; open-text; tell; text-of; close)
open import CA25J.Frugal using (safely; frugal; walk; came; ran-out)
import CA26Q.Desk as D
import CA26Q.Right as R
open D using (reserving; aside-for; funded)
open import CA27Q.Shared as S using (seen_replaying_adding_reading_leaving_; _with-pages_; cut-to)
import CA27Q.Right as SR
open import Saved.Opening using (Queries)
open import CA29K.Room
import CA29K.Right as KR
open KR using (was-done; no-commands; no-room; balanced; by-commands; by-room)
open import CA30M.Returning

private
  variable
    A : Set

  not-less : (a b : Nat) → (a < b) ≡ false → b ≤ a
  not-less a       zero    e = tt
  not-less (suc a) (suc b) e = not-less a b e

  assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  assoc zero    b c = refl
  assoc (suc a) b c = cong suc (assoc a b c)

  and-rest : (n C : Nat) → n ≤ C → n + (C - n) ≡ C
  and-rest zero    C       p = refl
  and-rest (suc n) (suc C) p = cong suc (and-rest n C p)

  rest-covered : (u m C : Nat) → u + m ≤ C → m ≤ C - u
  rest-covered zero    m C       p = p
  rest-covered (suc u) m (suc C) p = rest-covered u m C p

  up-to : (a n : Nat) → a ≤ a + n
  up-to zero    n = tt
  up-to (suc a) n = up-to a n

  cancel : (a : Nat) {b c : Nat} → a + b ≡ a + c → b ≡ c
  cancel zero    e = e
  cancel (suc a) e = cancel a (cong pred e)
    where
    pred : Nat → Nat
    pred zero    = zero
    pred (suc n) = n

  length-++ : (xs ys : List A) → length (xs ++ ys) ≡ length xs + length ys
  length-++ []       ys = refl
  length-++ (x ∷ xs) ys = cong suc (length-++ xs ys)

  joined : (n : Nat) {a b c e : Nat} → a + b ≡ c → n + c ≡ e → (n + a) + b ≡ e
  joined n {a} {b} i j = trans (assoc n a b) (trans (cong (n +_) i) j)

module _ (Q : Queries) where
  open Queries Q
  open S.Serving Q reserving using () renaming (serve-one to serve-inner)

  private
    inner = D.Serving.serve-one Q reserving

  ----------------------------------------------------------------------
  -- Where the searches are

  -- Each open search by its name, with its query, first limit and number, and without its session.
  Places : Set
  Places = List (Nat × KR.Position Q)

  place-of : Held Q → KR.Position Q
  place-of (held q first T _) = q , (first , T)

  places : D.Table Q → Places
  places []             = []
  places ((n , x) ∷ hs) = (n , place-of x) ∷ places hs

  places-now : S.Desk Q → Places
  places-now d = places (table-of Q d)

  find : Nat → Places → Maybe (KR.Position Q)
  find n []             = nothing
  find n ((m , x) ∷ ps) = by (m == n)
    where
    by : Bool → Maybe (KR.Position Q)
    by true  = just x
    by false = find n ps

  private
    table-is : (d : S.Desk Q) → table-of Q d ≡ SR.open-now Q d
    table-is (D.desk _ _ _ _ _ with-pages _) = refl

    found-at : (n : Nat) (hs : D.Table Q) → KR.whose Q (D.at Q n hs) ≡ find n (places hs)
    found-at n []             = refl
    found-at n ((m , held _ _ _ _) ∷ hs) with m == n
    ... | true  = refl
    ... | false = found-at n hs

    places-back : (before : D.Table Q) {hs hs′ : D.Table Q} → places hs ≡ places hs′ → places (D.back-to Q before hs) ≡ places (D.back-to Q before hs′)
    places-back []             e = e
    places-back (x ∷ before) e = places-back before (cong (_ ∷_) e)

    left : (x : Held Q) (C I S N n : Nat) (before behind : D.Table Q) → R.open-in Q (D.Serving.leaving-with Q reserving x C I S N n before behind) ≡ D.back-to Q before ((n , x) ∷ behind)
    left (held _ _ _ (replaying _ _ _)) C I S N n before behind = refl
    left (held _ _ _ (ready _ _))       C I S N n before behind = refl
    left (held _ _ _ is-refused)        C I S N n before behind = refl

    number-after : Guarded Answer → Nat
    number-after (_ charging _ leaving client T _ _) = T

    Replays : Event → Set
    Replays (work _)    = ⊤
    Replays (move-to _) = ⊤
    Replays (page _)    = ⊥

    stays : (q : Query) (first : Nat) (e : Event) (T C : Nat) (z : Standing Answer) → Replays e → number-after (safely tree first q e (client T C z)) ≡ T
    stays q first (work w) T C (replaying h r x) u with walk h (granted w C (suc r)) x
    ... | came _    = refl
    ... | ran-out _ = refl
    stays q first (work w) T C (ready _ _)       u = refl
    stays q first (work w) T C is-refused        u = refl
    stays q first (move-to h) T C z u with G.declines G.while-able (move-to h) (client T C z)
    ... | true  = refl
    stays q first (move-to h) T C (replaying _ _ _) u | false = refl
    stays q first (move-to h) T C (ready _ _)       u | false = refl
    stays q first (move-to h) T C is-refused        u | false = refl

    replay-stays : (n : Nat) (e : Event) (d : D.Desk Q) → Replays e → places (R.open-in Q (R.next Q (inner (tell n e) d))) ≡ places (R.open-in Q d)
    replay-stays n e (D.desk C I S N hs) u with D.look-up Q [] n hs | R.finds Q [] n hs
    ... | D.nowhere                              | _        = refl
    ... | D.found before (held q first T z) behind | _ , refl = by (safely tree first q e (funded reserving T C z)) (trans (cong (λ c → number-after (safely tree first q e c)) (R.funded-is T C z)) (stays q first e T (C + aside-for reserving z) z u))
      where
      by : (m : Guarded Answer) → number-after m ≡ T → places (R.open-in Q (R.next Q (D.Serving.answered-by Q reserving before q first I S N n behind m))) ≡ places (D.back-to Q before ((n , held q first T z) ∷ behind))
      by (_ charging _ leaving client T′ C′ z′) refl = trans (cong places (left (held q first T′ z′) C′ I S N n before behind)) (places-back before refl)

  -- A replay and a move leave every search at its number.
  told-stays : (n : Nat) (e : Event) (d : S.Desk Q) → Replays e → places-now (SR.next Q (serve-inner (tell n e) d)) ≡ places-now d
  told-stays n e (d with-pages P) u = trans (cong places (trans (table-is (SR.next Q (serve-inner (tell n e) (d with-pages P)))) (cong (R.open-in Q) (SR.Same-inside.same-desk (SR.one-inside Q (tell n e) d P)))))
    (trans (by e u) (sym (cong places (table-is (d with-pages P)))))
    where
    by : (e : Event) → Replays e → places (R.open-in Q (R.next Q (inner (SR.inside Q P (tell n e)) d))) ≡ places (R.open-in Q d)
    by (work w)    u = replay-stays n (work w) d tt
    by (move-to h) u = replay-stays n (move-to h) d tt

  ----------------------------------------------------------------------
  -- The desk to come back to

  free-of : S.Desk Q → Nat
  free-of d = R.free-in Q (SR.desk-in Q d)

  -- What is set aside for the replays of all open searches.
  aside-of : S.Desk Q → Nat
  aside-of d = R.aside Q (SR.open-now Q d)

  -- The replay of T transitions is taken from what is free. Nothing else changes: not what was set
  -- aside for the others, nor where any search is.
  record Paid-first (T : Nat) (d d′ : S.Desk Q) : Set where
    field
      from-free     : T + free-of d′ ≡ free-of d
      beside-others : aside-of d′ ≡ T + aside-of d
      same-places   : places-now d′ ≡ places-now d
      same-new      : SR.allowance-in Q d′ ≡ SR.allowance-in Q d
      same-input    : SR.input-in Q d′ ≡ SR.input-in Q d
      same-slots    : SR.slots-in Q d′ ≡ SR.slots-in Q d
      still-right   : SR.AllRight Q d′

  private
    -- What a move does that is covered: it costs nothing now, and T aren't free any more.
    record Moved (T : Nat) (d : D.Desk Q) (s : D.Served Q) : Set where
      constructor moved
      field
        no-replay : R.replayed Q s ≡ 0
        no-read   : R.read Q s ≡ 0
        less-free : R.free-in Q (R.next Q s) ≡ R.free-in Q d - T

    move-is : (n : Nat) (h : Keeping) (d : D.Desk Q) {q : Query} {first T : Nat} {x : SessionIn h Answer} → D.at Q n (R.open-in Q d) ≡ just (held q first T (ready h x)) → (R.free-in Q d < T) ≡ false → Moved T d (inner (tell n (move-to h)) d)
    move-is n h (D.desk C I S N hs) i p with D.look-up Q [] n hs | R.finds Q [] n hs
    ... | D.nowhere                | j     = ⊥-elim (absurd (trans (sym j) i))
      where
      absurd : {x : Held Q} → nothing ≡ just x → ⊥
      absurd ()
    ... | D.found before y behind | j , _ = by y (cong (R.one-in Q y) (trans (sym j) i)) p
      where
      begins : (q : Query) (first T : Nat) (x : SessionIn h Answer) → (C < T) ≡ false → Moved T (D.desk C I S N hs) (D.Serving.answered-by Q reserving before q first I S N n behind (safely tree first q (move-to h) (client T C (ready h x))))
      begins q first T x p rewrite p = at T
        where
        at : (T : Nat) → Moved T (D.desk C I S N hs) (D.Serving.answered-by Q reserving before q first I S N n behind (G.let-through (frugal tree first q (move-to h) (client T C (ready h x)))))
        at zero    = moved refl refl refl
        at (suc r) = moved refl refl refl
      by : (y : Held Q) {q : Query} {first T : Nat} {x : SessionIn h Answer} → y ≡ held q first T (ready h x) → (C < T) ≡ false → Moved T (D.desk C I S N hs) (D.Serving.told-at Q reserving (move-to h) C I S N n hs (D.found before y behind))
      by _ {q} {first} {T} {x} refl p = begins q first T x p

  move-pays : (n : Nat) (h : Keeping) (d : S.Desk Q) {q : Query} {first T : Nat} {x : SessionIn h Answer} → SR.AllRight Q d → D.at Q n (SR.open-now Q d) ≡ just (held q first T (ready h x)) → (free-of d < T) ≡ false
            → Paid-first T d (SR.next Q (serve-inner (tell n (move-to h)) d))
  move-pays n h (d with-pages P) {T = T} f i p = record
    { from-free = from-free ; beside-others = aside-now ; same-places = told-stays n (move-to h) (d with-pages P) tt
    ; same-new = trans (cong (_+ SR.allowance-in Q (SR.next Q s)) (sym none-new)) (SR.Kept.allowance-kept k)
    ; same-input = trans (cong (_+ SR.input-in Q (SR.next Q s)) (sym (trans (SR.Same-inside.same-read o) (Moved.no-read m)))) (SR.Kept.input-kept k)
    ; same-slots = SR.Kept.slots-kept k ; still-right = SR.Kept.still-right k }
    where
    c = tell n (move-to h)
    s = serve-inner c (d with-pages P)
    o = SR.one-inside Q c d P
    k = SR.step-kept Q c (d with-pages P) f
    m = move-is n h d i p
    free₀ = R.free-in Q d
    none-new : SR.new Q s ≡ 0
    none-new = by (SR.new-within Q c d 0)
      where
      by : SR.new Q (serve-inner c (d with-pages 0)) ≤ 0 → SR.new Q s ≡ 0
      by _ with inner c d
      ... | D.seen _ replaying _ reading _ leaving _ = refl
    free-now : free-of (SR.next Q s) ≡ free₀ - T
    free-now = trans (cong (R.free-in Q) (SR.Same-inside.same-desk o)) (Moved.less-free m)
    from-free : T + free-of (SR.next Q s) ≡ free₀
    from-free = trans (cong (T +_) free-now) (and-rest T free₀ (not-less free₀ T p))
    -- What is free and what is set aside are together as before.
    aside-now : aside-of (SR.next Q s) ≡ T + R.aside Q (R.open-in Q d)
    aside-now = cancel (free-of (SR.next Q s)) (trans (trans (cong (_+ SR.credit-in Q (SR.next Q s)) (sym (trans (SR.Same-inside.same-again o) (Moved.no-replay m)))) (SR.Kept.credit-kept k))
      (trans (cong (_+ R.aside Q (R.open-in Q d)) (trans (sym from-free) (comm T (free-of (SR.next Q s))))) (assoc (free-of (SR.next Q s)) T _)))
      where
      comm : (a b : Nat) → a + b ≡ b + a
      comm zero    b = sym (+-zero b)
      comm (suc a) b = trans (cong suc (comm a b)) (sym (+-suc b a))

  ----------------------------------------------------------------------
  -- With a way of writing

  module _ (σ : When-short) (wire : S.Seen Q → List Symbol) (notice full : List Symbol) where
    open Returning Q σ wire notice full
    module Before = Sending Q wire notice full
    private
      Ending   = KR.Ending Q wire notice full
      at-last  = KR.at-last Q wire notice full
      Balances = KR.Balances Q wire notice full
      Limits   = KR.Limits Q wire notice full
      Last-frames = KR.Last-frames Q wire notice full
      Cap-bounded = KR.Cap-bounded Q wire notice full
      last-frames = KR.last-frames Q wire notice full
      cap-bounded = λ {why} → KR.cap-bounded Q wire notice full {why}
      size      = KR.size Q wire notice full
      all-again = KR.all-again Q wire notice full
      all-new   = KR.all-new Q wire notice full
      all-read  = KR.all-read Q wire notice full

    owed-in : S.Desk Q → Nat
    owed-in d = owed (table-of Q d)

    private
      owed-by : Places → Nat
      owed-by []                             = for-end
      owed-by ((n , (q , (first , T))) ∷ ps) = Before.for-one n (held q first T is-refused) + owed-by ps

      by-places : (hs : D.Table Q) → owed hs ≡ owed-by (places hs)
      by-places []                         = refl
      by-places ((n , held q first T _) ∷ hs) = cong (Before.for-one n (held q first T is-refused) +_) (by-places hs)

    -- What is owed depends on where the searches are, and not on what they hold.
    same-owed : (d d′ : S.Desk Q) → places-now d′ ≡ places-now d → owed-in d′ ≡ owed-in d
    same-owed d d′ e = trans (by-places (table-of Q d′)) (trans (cong owed-by e) (sym (by-places (table-of Q d))))

    private
      charged-owes : (d : S.Desk Q) (a i : Nat) → owed-in (charged Q d a i) ≡ owed-in d
      charged-owes (D.desk _ _ _ _ _ with-pages _) a i = refl

      charged-places : (d : S.Desk Q) (a i : Nat) → places-now (charged Q d a i) ≡ places-now d
      charged-places (D.desk _ _ _ _ _ with-pages _) a i = refl

      up-from : (n a : Nat) → a ≤ n + a
      up-from zero    a = ≤-refl a
      up-from (suc n) a = CA11F-suc a (n + a) (up-from n a)
        where
        CA11F-suc : (a b : Nat) → a ≤ b → a ≤ suc b
        CA11F-suc zero    b       p = tt
        CA11F-suc (suc a) (suc b) p = CA11F-suc a b p

      closed-owes : (before hs hs′ : D.Table Q) → owed hs ≤ owed hs′ → owed (D.back-to Q before hs) ≤ owed (D.back-to Q before hs′)
      closed-owes []                 hs hs′ p = p
      closed-owes ((n , x) ∷ before) hs hs′ p = closed-owes before ((n , x) ∷ hs) ((n , x) ∷ hs′) (≤-both (Before.for-one n x) (Before.for-one n x) (owed hs) (owed hs′) (≤-refl (Before.for-one n x)) p)

      rest-owes : (c : Command Q) (d : D.Desk Q) → owed (R.open-in Q (R.next Q (inner c d))) ≤ owed (R.open-in Q d) → (P : Nat) → SR.inside Q P c ≡ c → owed-in (SR.next Q (serve-inner c (d with-pages P))) ≤ owed-in (d with-pages P)
      rest-owes c d p P e = subst (_≤ owed-in (d with-pages P)) (sym (cong owed (trans (table-is (SR.next Q (serve-inner c (d with-pages P)))) (cong (R.open-in Q) (trans (SR.Same-inside.same-desk (SR.one-inside Q c d P)) (cong (λ c → R.next Q (inner c d)) e))))))
        (subst (λ hs → owed (R.open-in Q (R.next Q (inner c d))) ≤ owed hs) (sym (table-is (d with-pages P))) p)

      -- Only pages and openings can raise what is owed.
      owes : (c : Command Q) (d : S.Desk Q) → (KR.Undone Q c → ⊥) → owed-in (SR.next Q (serve-inner c d)) ≤ owed-in d
      owes (tell n (page r))       d u = ⊥-elim (u tt)
      owes (open-text _ _ _ _ _)   d u = ⊥-elim (u tt)
      owes (tell n e@(work _))     d u = subst (owed-in (SR.next Q (serve-inner (tell n e) d)) ≤_) (same-owed d (SR.next Q (serve-inner (tell n e) d)) (told-stays n e d tt)) (≤-refl (owed-in (SR.next Q (serve-inner (tell n e) d))))
      owes (tell n e@(move-to _))  d u = subst (owed-in (SR.next Q (serve-inner (tell n e) d)) ≤_) (same-owed d (SR.next Q (serve-inner (tell n e) d)) (told-stays n e d tt)) (≤-refl (owed-in (SR.next Q (serve-inner (tell n e) d))))
      owes c@(text-of n) (d@(D.desk C I S N hs) with-pages P) u = rest-owes c d by P refl
        where
        by : owed (R.open-in Q (R.next Q (inner c d))) ≤ owed hs
        by with D.at Q n hs
        ... | just (held _ _ _ (replaying _ _ _)) = ≤-refl (owed hs)
        ... | just (held _ _ _ (ready _ _))       = ≤-refl (owed hs)
        ... | just (held _ _ _ is-refused)        = ≤-refl (owed hs)
        ... | nothing                             = ≤-refl (owed hs)
      owes c@(close n) (d@(D.desk C I S N hs) with-pages P) u = rest-owes c d by P refl
        where
        by : owed (R.open-in Q (R.next Q (inner c d))) ≤ owed hs
        by with D.look-up Q [] n hs | R.finds Q [] n hs
        ... | D.nowhere                                | _        = ≤-refl (owed hs)
        ... | D.found before x@(held q first T z) behind | _ , refl = closed-owes before behind ((n , x) ∷ behind) (up-from (Before.for-one n x) (owed behind))

    --------------------------------------------------------------------
    -- One command

    -- With the command c at the desk d and the room R.
    data Followed (c : Command Q) (d : S.Desk Q) (R : Nat) : Served → Set where
      -- as at CA29K's desk, with the same desk afterwards;
      as-there  : Followed c d R (Before.serve-one c (d with-room R))
      -- the page didn't fit. CA29K's desk says and charges the same, and holds the old search;
      came-back : {n : Nat} {r : Request} {T : Nat} {d′ : S.Desk Q} → c ≡ tell n (page r) → Paid-first T d d′ → length notice + owed-in d ≤ R
                → let s = serve-inner c d ; o = withheld again SR.again Q s new SR.new Q s reading SR.read Q s then_ in
                  Before.serve-one c (d with-room R) ≡ o (charged Q d (SR.new Q s) (SR.read Q s) with-room (R - length notice))
                → Followed c d R (o (charged Q d′ (SR.new Q s) (SR.read Q s) with-room (R - length notice)))
      -- nothing was made of the page, and it says so if that fits.
      refused   : {n : Nat} {r : Request} {T : Nat} {o : Shows Q} {d′ : S.Desk Q} → σ ≡ refuse-it → c ≡ tell n (page r) → (free-of d < T) ≡ true → length notice + owed-in d ≤ R
                → (o ≡ passed (S.passed (D.told (G.declined T (free-of d))))) ⊎ (o ≡ withheld) → (d′ ≡ d) ⊎ (d′ ≡ charged Q d 0 0) → length (written o) + owed-in d ≤ R
                → Followed c d R (o again 0 new 0 reading 0 then (d′ with-room (R - length (written o))))

    private
      kept-is : (R : Nat) (old : Maybe (S.Desk Q)) (s : S.Served Q) → (R < length (wire (SR.sight Q s)) + owed-in (SR.next Q s)) ≡ false
              → taken old R s ≡ (passed (SR.sight Q s) again SR.again Q s new SR.new Q s reading SR.read Q s then (SR.next Q s with-room (R - length (wire (SR.sight Q s)))))
      kept-is R old (seen o replaying n adding a reading i leaving d) e rewrite e = refl

      not-sent : (R : Nat) (d : S.Desk Q) (s : S.Served Q) → (R < length (wire (SR.sight Q s)) + owed-in (SR.next Q s)) ≡ true
               → taken (just d) R s ≡ (withheld again SR.again Q s new SR.new Q s reading SR.read Q s then (charged Q d (SR.new Q s) (SR.read Q s) with-room (R - length notice)))
      not-sent R d (seen o replaying n adding a reading i leaving _) e rewrite e = refl

      set-aside-is : (s : S.Served Q) → set-aside s ≡ comes-to (SR.next Q s)
      set-aside-is (seen _ replaying _ adding _ reading _ leaving (D.desk _ _ _ _ _ with-pages _)) = refl

      -- What there is to come back to.
      data Way (n : Nat) (d : S.Desk Q) : Way-back Q → Set where
        paid   : {T : Nat} {d′ : S.Desk Q} → Paid-first T d d′ → Way n d (comes-to d′)
        unpaid : {T : Nat} → (free-of d < T) ≡ true → Way n d (not-paid T (free-of d))
        none   : Way n d no-page

      way : (n : Nat) (d : S.Desk Q) → SR.AllRight Q d → Way n d (way-back n d)
      way n d@(d₀@(D.desk C I S N hs) with-pages P) f with D.at Q n hs in i
      ... | nothing                             = none
      ... | just (held _ _ _ (replaying _ _ _)) = none
      ... | just (held _ _ _ is-refused)        = none
      ... | just (held q first T (ready h x)) with C < T in p
      ...   | true  = unpaid p
      ...   | false = subst (Way n d) (sym (set-aside-is (serve-inner (tell n (move-to h)) d))) (paid (move-pays n h d f i p))

    -- All but pages.
    Other : Command Q → Set
    Other (tell _ (page _))     = ⊥
    Other (tell _ (work _))     = ⊤
    Other (tell _ (move-to _))  = ⊤
    Other (open-text _ _ _ _ _) = ⊤
    Other (text-of _)           = ⊤
    Other (close _)             = ⊤

    private
      others : (b : Bool) (c : Command Q) (d : S.Desk Q) (R : Nat) → Other c → Before.unless b c d R ≡ unless′ b c d R
      others true  c                       d R u = refl
      others false (tell _ (work _))       d R u = refl
      others false (tell _ (move-to _))    d R u = refl
      others false (open-text _ _ _ _ _)   d R u = refl
      others false (text-of _)             d R u = refl
      others false (close _)               d R u = refl

    followed : (c : Command Q) (d : S.Desk Q) (R : Nat) → SR.AllRight Q d → Followed c d R (serve-one c (d with-room R))
    followed c@(tell n (page r)) d R f with R < length notice + owed-in d in e
    ... | true  = subst (Followed c d R) (cong (λ b → Before.unless b c d R) e) as-there
    ... | false = by (way-back n d) (way n d f) σ refl
      where
      s = serve-inner c d
      open′ : Before.serve-one c (d with-room R) ≡ taken (just d) R s
      open′ = cong (λ b → Before.unless b c d R) e
      there : Followed c d R (taken (just d) R s)
      there = subst (Followed c d R) open′ as-there
      p : length notice + owed-in d ≤ R
      p = not-less R (length notice + owed-in d) e
      by : (b : Way-back Q) → Way n d b → (σ′ : When-short) → σ ≡ σ′ → Followed c d R (page-with b σ′ n r d R)
      by _ none       _         j = there
      by _ (unpaid _) keep-it   j = there
      by _ (unpaid {T} q) refuse-it j = said (R < length (wire word) + owed-in d) refl
        where
        word = S.passed (D.told (G.declined T (free-of d)))
        said : (b : Bool) → (R < length (wire word) + owed-in d) ≡ b → Followed c d R (taken (just d) R (declined T (free-of d) d))
        said false k = subst (Followed c d R) (sym (kept-is R (just d) (declined T (free-of d) d) k)) (refused {n = n} {r = r} {T = T} {o = passed word} j refl q p (inl refl) (inl refl) (not-less R (length (wire word) + owed-in d) k))
        said true  k = subst (Followed c d R) (sym (not-sent R d (declined T (free-of d) d) k)) (refused {n = n} {r = r} {T = T} {o = withheld} j refl q p (inr refl) (inr refl) p)
      by _ (paid {T} {d′} g) _ j = said (R < length (wire (SR.sight Q s)) + owed-in (SR.next Q s)) refl
        where
        said : (b : Bool) → (R < length (wire (SR.sight Q s)) + owed-in (SR.next Q s)) ≡ b → Followed c d R (taken (just d′) R s)
        said false k = subst (Followed c d R) (trans (kept-is R (just d) s k) (sym (kept-is R (just d′) s k))) there
        said true  k = subst (Followed c d R) (sym (not-sent R d′ s k)) (came-back refl g p (trans open′ (not-sent R d s k)))
    followed c@(tell _ (work _))     d R f = subst (Followed c d R) (others (R < length notice + owed-in d) c d R tt) as-there
    followed c@(tell _ (move-to _))  d R f = subst (Followed c d R) (others (R < length notice + owed-in d) c d R tt) as-there
    followed c@(open-text _ _ _ _ _) d R f = subst (Followed c d R) (others (R < length notice + owed-in d) c d R tt) as-there
    followed c@(text-of _)           d R f = subst (Followed c d R) (others (R < length notice + owed-in d) c d R tt) as-there
    followed c@(close _)             d R f = subst (Followed c d R) (others (R < length notice + owed-in d) c d R tt) as-there

    -- What each command keeps, whatever is said.
    record Goes (d : S.Desk Q) (R : Nat) (w : List Symbol) (n a i : Nat) (d₁ : S.Desk Q) (R₁ : Nat) : Set where
      constructor goes
      field
        credit    : n + SR.credit-in Q d₁ ≡ SR.credit-in Q d
        allowance : a + SR.allowance-in Q d₁ ≡ SR.allowance-in Q d
        input     : i + SR.input-in Q d₁ ≡ SR.input-in Q d
        slots     : SR.slots-in Q d₁ ≡ SR.slots-in Q d
        right     : SR.AllRight Q d₁
        room      : R₁ ≡ R - length w
        fits      : length w + owed-in d₁ ≤ R

    Going : (d : S.Desk Q) (R : Nat) → Served → Set
    Going d R (shut d₁)                                           = (d₁ ≡ d) × ((R < length notice + owed-in d) ≡ true)
    Going d R (o again n new a reading i then (d₁ with-room R₁)) = Goes d R (written o) n a i d₁ R₁

    private
      pays : (d : S.Desk Q) (a i : Nat) → a ≤ SR.allowance-in Q d → i ≤ SR.input-in Q d
           → (a + SR.allowance-in Q (charged Q d a i) ≡ SR.allowance-in Q d) × ((i + SR.input-in Q (charged Q d a i) ≡ SR.input-in Q d) × ((SR.credit-in Q (charged Q d a i) ≡ SR.credit-in Q d) × (SR.slots-in Q (charged Q d a i) ≡ SR.slots-in Q d)))
      pays (D.desk C I S N hs with-pages P) a i p q = and-rest a P p , (and-rest i I q , (refl , refl))

      charged-right : (d : S.Desk Q) (a i : Nat) → SR.AllRight Q d → SR.AllRight Q (charged Q d a i)
      charged-right (D.desk _ _ _ _ _ with-pages _) a i f = f

      -- A command that is withheld and undone, at the desk d₂ that it comes back to.
      goes-back : (c : Command Q) (d d₂ : S.Desk Q) (R : Nat) → KR.Undone Q c → SR.AllRight Q d → SR.AllRight Q d₂ → SR.credit-in Q d₂ ≡ SR.credit-in Q d → SR.allowance-in Q d₂ ≡ SR.allowance-in Q d
                → SR.input-in Q d₂ ≡ SR.input-in Q d → SR.slots-in Q d₂ ≡ SR.slots-in Q d → owed-in d₂ ≡ owed-in d → length notice + owed-in d ≤ R
                → let s = serve-inner c d in Goes d R notice (SR.again Q s) (SR.new Q s) (SR.read Q s) (charged Q d₂ (SR.new Q s) (SR.read Q s)) (R - length notice)
      goes-back c d d₂ R u f g C P I S o p =
        let k = SR.step-kept Q c d f ; s = serve-inner c d
            P′ , (I′ , (C′ , S′)) = pays d₂ (SR.new Q s) (SR.read Q s) (subst (SR.new Q s ≤_) (trans (SR.Kept.allowance-kept k) (sym P)) (up-to (SR.new Q s) (SR.allowance-in Q (SR.next Q s))))
                                         (subst (SR.read Q s ≤_) (trans (SR.Kept.input-kept k) (sym I)) (up-to (SR.read Q s) (SR.input-in Q (SR.next Q s))))
        in goes (trans (cong (_+ SR.credit-in Q (charged Q d₂ (SR.new Q s) (SR.read Q s))) (KR.free-if-undone Q c d u)) (trans C′ C)) (trans P′ P) (trans I′ I) (trans S′ S) (charged-right d₂ (SR.new Q s) (SR.read Q s) g) refl
             (subst (λ n → length notice + n ≤ R) (sym (trans (charged-owes d₂ (SR.new Q s) (SR.read Q s)) o)) p)

      before-goes : (c : Command Q) (d : S.Desk Q) (R : Nat) → SR.AllRight Q d → Going d R (Before.serve-one c (d with-room R))
      before-goes c d R f = by _ (KR.took Q wire notice full c d R)
        where
        k = SR.step-kept Q c d f
        by : (t : Served) → KR.Took Q wire notice full c d R t → Going d R t
        by _ (KR.not-taken e)    = refl , e
        by _ (KR.was-sent p q)   = goes (SR.Kept.credit-kept k) (SR.Kept.allowance-kept k) (SR.Kept.input-kept k) (SR.Kept.slots-kept k) (SR.Kept.still-right k) refl q
        by _ (KR.was-undone p u) = goes-back c d d R u f f refl refl refl refl refl p
        by _ (KR.went-on p v)    = goes (SR.Kept.credit-kept k) (SR.Kept.allowance-kept k) (SR.Kept.input-kept k) (SR.Kept.slots-kept k) (SR.Kept.still-right k) refl
          (≤-trans (length notice + owed-in (SR.next Q (serve-inner c d))) (length notice + owed-in d) R (≤-both (length notice) (length notice) (owed-in (SR.next Q (serve-inner c d))) (owed-in d) (≤-refl (length notice)) (owes c d v)) p)

    going : (c : Command Q) (d : S.Desk Q) (R : Nat) → SR.AllRight Q d → Going d R (serve-one c (d with-room R))
    going c d R f = by _ (followed c d R f)
      where
      by : (t : Served) → Followed c d R t → Going d R t
      by _ as-there = before-goes c d R f
      by _ (came-back {T = T} {d′} refl g p _) = goes-back c d d′ R tt f (Paid-first.still-right g) same-credit (Paid-first.same-new g) (Paid-first.same-input g) (Paid-first.same-slots g) (same-owed d d′ (Paid-first.same-places g)) p
        where
        same-credit : SR.credit-in Q d′ ≡ SR.credit-in Q d
        same-credit = trans (cong (free-of d′ +_) (Paid-first.beside-others g)) (trans (sym (assoc (free-of d′) T (aside-of d))) (cong (_+ aside-of d) (trans (comm (free-of d′) T) (Paid-first.from-free g))))
          where
          comm : (a b : Nat) → a + b ≡ b + a
          comm zero    b = sym (+-zero b)
          comm (suc a) b = trans (cong suc (comm a b)) (sym (+-suc b a))
      by _ (refused _ _ _ _ _ (inl refl) q) = goes refl refl refl refl f refl q
      by _ (refused {o = o} _ _ _ _ _ (inr refl) q) = let P , (I , (C , S)) = pays d 0 0 tt tt in goes C P I S (charged-right d 0 0 f) refl (subst (λ n → length (written o) + n ≤ R) (sym (charged-owes d 0 0)) q)

    --------------------------------------------------------------------
    -- All that a caller does

    -- The desk when the last command has been served, the lines up to there, and those after.
    after-all : (m : Nat) → Caller Q → S.Desk Q → (room : Nat) → S.Desk Q
    after-one : (m : Nat) → (Shows Q → Caller Q) → Served → S.Desk Q
    after-all m       done      d R = d
    after-all zero    (ask _ _) d R = d
    after-all (suc m) (ask c k) d R = after-one m k (serve-one c (d with-room R))
    after-one m k (shut d)                                          = d
    after-one m k (o again _ new _ reading _ then (d with-room R)) = after-all m (k o) d R

    before : (m : Nat) → Caller Q → S.Desk Q → (room : Nat) → List (Line Q)
    from-one : (m : Nat) → (Shows Q → Caller Q) → Served → List (Line Q)
    before m       done      d R = []
    before zero    (ask _ _) d R = []
    before (suc m) (ask c k) d R = from-one m k (serve-one c (d with-room R))
    from-one m k (shut d)                                          = []
    from-one m k (o again n new a reading i then (d with-room R)) = (o , (n , (a , i))) ∷ before m (k o) d R

    ending : (m : Nat) → Caller Q → S.Desk Q → (room : Nat) → Ending
    end-one : (m : Nat) → (Shows Q → Caller Q) → Served → Ending
    ending m       done      d R = was-done
    ending zero    (ask _ _) d R = no-commands
    ending (suc m) (ask c k) d R = end-one m k (serve-one c (d with-room R))
    end-one m k (shut d)                                          = no-room
    end-one m k (o again _ new _ reading _ then (d with-room R)) = ending m (k o) d R

    in-two : (m : Nat) (k : Caller Q) (d : S.Desk Q) (R : Nat) → serve m k (d with-room R) ≡ before m k d R ++ at-last (ending m k d R) (after-all m k d R)
    in-two m       done      d R = refl
    in-two zero    (ask _ _) d R = refl
    in-two (suc m) (ask c k) d R = by (serve-one c (d with-room R))
      where
      by : (t : Served) → serve-then m k t ≡ from-one m k t ++ at-last (end-one m k t) (after-one m k t)
      by (shut d)                                          = refl
      by (o again n new a reading i then (d with-room R)) = cong (_ ∷_) (in-two m (k o) d R)

    balances : (m : Nat) (k : Caller Q) (d : S.Desk Q) (R : Nat) → SR.AllRight Q d → Balances d (before m k d R) (after-all m k d R)
    balances m       done      d R f = balanced refl refl refl refl f
    balances zero    (ask _ _) d R f = balanced refl refl refl refl f
    balances (suc m) (ask c k) d R f = by (serve-one c (d with-room R)) (going c d R f)
      where
      by : (t : Served) → Going d R t → Balances d (from-one m k t) (after-one m k t)
      by (shut _) (refl , _) = balanced refl refl refl refl f
      by (o again n new a reading i then (d₁ with-room R₁)) (goes C P I S g _ _) =
        let balanced C′ P′ I′ S′ g′ = balances m (k o) d₁ R₁ g in balanced (joined n C′ C) (joined a P′ P) (joined i I′ I) (trans S′ S) g′

    -- Every search that is open when the commands or the room run out has its frame.
    recovered : (m : Nat) (k : Caller Q) (d : S.Desk Q) (R : Nat) → SR.AllRight Q d → (ending m k d R ≡ was-done) ⊎ Last-frames (after-all m k d R) (at-last (ending m k d R) (after-all m k d R))
    recovered m k d R f with ending m k d R
    ... | was-done    = inl refl
    ... | no-commands = inr (last-frames _ (after-all m k d R) (KR.Balances.right (balances m k d R f)))
    ... | no-room     = inr (last-frames _ (after-all m k d R) (KR.Balances.right (balances m k d R f)))

    within-room : (m : Nat) (k : Caller Q) (d : S.Desk Q) (R : Nat) → SR.AllRight Q d → owed-in d ≤ R → size (serve m k (d with-room R)) ≤ R
    within-room m       done      d R f p = tt
    within-room zero    (ask _ _) d R f p = ≤-trans (size (closing (passed (S.passed D.out-of-commands)) d)) (owed-in d) R (KR.Cap-bounded.symbols (cap-bounded by-commands d f)) p
    within-room (suc m) (ask c k) d R f p = by (serve-one c (d with-room R)) (going c d R f)
      where
      by : (t : Served) → Going d R t → size (serve-then m k t) ≤ R
      by (shut _) (refl , _) = ≤-trans (size (closing out-of-room d)) (owed-in d) R (KR.Cap-bounded.symbols (cap-bounded by-room d f)) p
      by (o again n new a reading i then (d₁ with-room _)) (goes _ _ _ _ g refl q) =
        subst (_≤ R) (sym (length-++ (written o) _)) (subst (length (written o) + size (serve m (k o) (d₁ with-room (R - length (written o)))) ≤_) (and-rest (length (written o)) R (≤-trans (length (written o)) (length (written o) + owed-in d₁) R (up-to (length (written o)) (owed-in d₁)) q))
          (≤-both (length (written o)) (length (written o)) _ (R - length (written o)) (≤-refl (length (written o))) (within-room m (k o) d₁ (R - length (written o)) g (rest-covered (length (written o)) (owed-in d₁) R q))))

    private
      sum-both : (f : Line Q → Nat) (g : List (Line Q) → Nat) → g [] ≡ 0 → ((l : Line Q) (ls : List (Line Q)) → g (l ∷ ls) ≡ f l + g ls) → (xs ys : List (Line Q)) → g (xs ++ ys) ≡ g xs + g ys
      sum-both f g z s []       ys = cong (_+ g ys) (sym z)
      sum-both f g z s (x ∷ xs) ys = trans (s x (xs ++ ys)) (trans (cong (f x +_) (sum-both f g z s xs ys)) (trans (sym (assoc (f x) (g xs) (g ys))) (cong (_+ g ys) (sym (s x xs)))))

      few-before : (m : Nat) (k : Caller Q) (d : S.Desk Q) (R : Nat) → length (before m k d R) ≤ m
      few-one : (m : Nat) (k : Shows Q → Caller Q) (t : Served) → length (from-one m k t) ≤ suc m
      few-before m       done      d R = tt
      few-before zero    (ask _ _) d R = tt
      few-before (suc m) (ask c k) d R = few-one m k (serve-one c (d with-room R))
      few-one m k (shut _)                                          = tt
      few-one m k (o again _ new _ reading _ then (d with-room R)) = few-before m (k o) d R

      Costs-in : S.Desk Q → List (Line Q) → Set
      Costs-in d ls = (all-again ls ≤ SR.credit-in Q d) × ((all-new ls ≡ 0) × ((all-read ls ≡ 0) × (length ls ≤ suc (SR.slots-in Q d))))

      costs-in : (d : S.Desk Q) {ls : List (Line Q)} → Cap-bounded d ls → Costs-in d ls
      costs-in (D.desk C I S N hs with-pages P) {ls} b = ≤-trans (all-again ls) (R.aside Q hs) (C + R.aside Q hs) (KR.Cap-bounded.replays b) (up-from C (R.aside Q hs))
        , (KR.Cap-bounded.news b , (KR.Cap-bounded.reads b , subst (_≤ suc (S + length hs)) (sym (KR.Cap-bounded.lines b)) (up-from S (length hs))))

      -- The costs of the last lines, with a caller that is done too.
      last-costs : (e : Ending) (d : S.Desk Q) → SR.AllRight Q d → Costs-in d (at-last e d)
      last-costs was-done    d f = tt , (refl , (refl , tt))
      last-costs no-commands d f = costs-in d (cap-bounded by-commands d f)
      last-costs no-room     d f = costs-in d (cap-bounded by-room d f)

    -- Everything, with the opening of the desk. A room for which no desk is opened is a case like
    -- the others.
    limits : (m C P R I S : Nat) (k : Caller Q) → Limits m C P R I S (all-lines m k (start C P R I S))
    limits m C P R I S k with R < for-end in e
    ... | true with R < length notice in e′
    ...   | true  = record { replays = tt ; news = tt ; symbols = tt ; lines = tt ; room = tt }
    ...   | false = record { replays = tt ; news = tt ; symbols = tt ; lines = subst (1 ≤_) (sym (+-suc m S)) tt
                           ; room = subst (_≤ R) (sym (trans (length-++ notice []) (+-zero _))) (not-less R (length notice) e′) }
    limits m C P R I S k | false = record
      { replays = subst₂ (sym (trans (cong all-again two) (sum-both _ all-again refl (λ _ _ → refl) xs ys))) (trans (KR.Balances.credit b) (+-zero C)) (≤-both (all-again xs) (all-again xs) (all-again ys) (SR.credit-in Q d′) (≤-refl (all-again xs)) (fst c))
      ; news    = subst₂ (sym (trans (cong all-new two) (trans (sum-both _ all-new refl (λ _ _ → refl) xs ys) (trans (cong (all-new xs +_) (fst (snd c))) (+-zero _))))) (KR.Balances.allowance b) (up-to (all-new xs) (SR.allowance-in Q d′))
      ; symbols = subst₂ (sym (trans (cong all-read two) (trans (sum-both _ all-read refl (λ _ _ → refl) xs ys) (trans (cong (all-read xs +_) (fst (snd (snd c)))) (+-zero _))))) (KR.Balances.input b) (up-to (all-read xs) (SR.input-in Q d′))
      ; lines   = subst (_≤ m + suc S) (sym (trans (cong length two) (sum-both (λ _ → 1) length refl (λ _ _ → refl) xs ys))) (≤-both (length xs) m (length ys) (suc S) (few-before m k d R) (subst (λ n → length ys ≤ suc n) (trans (KR.Balances.slots b) (+-zero S)) (snd (snd (snd c)))))
      ; room    = within-room m k d R tt (not-less R for-end e)
      }
      where
      d   = S.opening-desk Q C P I S
      d′  = after-all m k d R
      xs  = before m k d R
      ys  = at-last (ending m k d R) d′
      two = in-two m k d R
      b   = balances m k d R tt
      c   = last-costs (ending m k d R) d′ (KR.Balances.right b)
      subst₂ : {a b c d : Nat} → a ≡ b → c ≡ d → a ≤ c → b ≤ d
      subst₂ refl refl x = x


    --------------------------------------------------------------------
    -- After a page that wasn't sent, and beside CA29K's desk

    private
      in-just : {A : Set} {x y : A} → just x ≡ just y → x ≡ y
      in-just {A} {x} = cong by
        where
        by : Maybe A → A
        by (just y) = y
        by nothing  = x

      desk-in  = KR.desk-after Q wire notice full
      shown-by = KR.shown-in Q wire notice full

      sent-isn't-withheld : {o : S.Seen Q} → passed o ≡ withheld → ⊥
      sent-isn't-withheld ()

    -- Every search is where it was, also if the old one was let go.
    stays-put : (n : Nat) (r : Request) (d : S.Desk Q) (R : Nat) → SR.AllRight Q d → shown-by (serve-one (tell n (page r)) (d with-room R)) ≡ just withheld
              → places-now (desk-in (serve-one (tell n (page r)) (d with-room R))) ≡ places-now d
    stays-put n r d R f = by _ (followed c d R f)
      where
      c = tell n (page r)
      by : (t : Served) → Followed c d R t → shown-by t ≡ just withheld → places-now (desk-in t) ≡ places-now d
      by _ as-there i = cong places (trans (table-is (desk-in (Before.serve-one c (d with-room R)))) (trans (KR.undone Q wire notice full c d R tt i) (sym (table-is d))))
      by _ (came-back {d′ = d′} _ g _ _) i = trans (charged-places d′ (SR.new Q (serve-inner c d)) (SR.read Q (serve-inner c d))) (Paid-first.same-places g)
      by _ (refused _ _ _ _ _ (inl refl) _) i = refl
      by _ (refused _ _ _ _ _ (inr refl) _) i = charged-places d 0 0

    -- What a caller gets for a command, and the room that is left.
    heard : Served → Maybe (Line Q × Nat)
    heard (shut _)                                          = nothing
    heard (o again n new a reading i then (_ with-room R)) = just ((o , (n , (a , i))) , R)

    -- If the old search is kept when there isn't enough credit, nothing is said in another way, and
    -- nothing charged. This is for one command. Later ones can differ, since a replay may be due.
    same-reply : σ ≡ keep-it → (c : Command Q) (d : S.Desk Q) (R : Nat) → SR.AllRight Q d → heard (serve-one c (d with-room R)) ≡ heard (Before.serve-one c (d with-room R))
    same-reply k c d R f = by _ (followed c d R f)
      where
      by : (t : Served) → Followed c d R t → heard t ≡ heard (Before.serve-one c (d with-room R))
      by _ as-there            = refl
      by _ (came-back _ _ _ i) = sym (cong heard i)
      by _ (refused j _ _ _ _ _ _) = ⊥-elim (not-both (trans (sym k) j))
        where
        not-both : keep-it ≡ refuse-it → ⊥
        not-both ()

    -- The answers of a page that is sent are those from its number on, of the search that never stopped.
    -- So it makes no difference whether the search was replayed since.
    pages-right : (n : Nat) (r : Request) (d : D.Desk Q) (P R : Nat) {q : Query} {first T : Nat} {z : Standing Answer} → R.AllRight Q (R.open-in Q d) → D.at Q n (R.open-in Q d) ≡ just (held q first T z)
                → {o : S.Seen Q} {vs : List Answer} {T₁ : Nat} → shown-by (serve-one (tell n (page r)) (d with-pages P with-room R)) ≡ just (passed o) → SR.answers-of Q o ≡ just (vs , T₁)
                → (vs ≡ fst (more (cut-to P r) (left-after first (tree q) T))) × (T ≤ all-of-it first (tree q))
    pages-right n r d P R {q} {first} {T} f i {o} {vs} {T₁} = by _ (followed c (d with-pages P) R f)
      where
      c = tell n (page r)
      by : (t : Served) → Followed c (d with-pages P) R t → shown-by t ≡ just (passed o) → SR.answers-of Q o ≡ just (vs , T₁) → (vs ≡ fst (more (cut-to P r) (left-after first (tree q) T))) × (T ≤ all-of-it first (tree q))
      by _ as-there e j = KR.pages-right Q wire notice full n r d P R f i e j
      by _ (came-back _ _ _ _) e j = ⊥-elim (sent-isn't-withheld (sym (in-just e)))
      by _ (refused _ _ _ _ (inl refl) _ _) e j = ⊥-elim (never (trans (cong (λ x → SR.answers-of Q (word x)) (in-just e)) j))
        where
        word : Shows Q → S.Seen Q
        word (passed o)  = o
        word withheld    = o
        word out-of-room = o
        never : nothing ≡ just (vs , T₁) → ⊥
        never ()
      by _ (refused _ _ _ _ (inr refl) _ _) e j = ⊥-elim (sent-isn't-withheld (sym (in-just e)))
