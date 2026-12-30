{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35M, what pages with an answer quota need, for every client of Saved.Opening, every store and every
-- way of writing. The text is at T, and the desk is CA32M's second one, which declines a page if the number at
-- which it begins isn't free. The trace is that of the search from T on, recorded for as many transitions
-- as the pages may make together.
--
--   `all-come`     with `replay-for T` of the trace as credit, and enough of the rest, all pages come;
--   `for-replies`  whoever is told all pages had that credit, whatever the room, the commands, the input and
--                  the places were, and however it ended;
--   `for-work`     and so had whoever made what the last page begins with;
--   `any-trace`    with `replay-any T` they come whatever the trace is;
--   `to-the-end`   with T + N, too, if N is the end of the search, however many pages they are.
module CA35M.Right where

open import Kics.Base
open import Kics.Bag using (sym; cong; subst)
open import Kics.Runtime using (_≤_; ≤-refl)
open import Agda.Builtin.Nat using (_-_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request; _answers-within_; Session; more)
open import CA11J.RoundsStores using () renaming (Keeping to Store)
open import CA19J.Runs using (≤-trans; ≤-both; +-zero; used-by; quotas)
open import CA20J.Checkpoint using (all-of-it)
open import CA21D.Checking using (smaller)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (whole)
open import CA25I.Desk using (count)
open import CA27Q.Shared as S using ()
open import CA29K.Room as Room using (passed; Line)
open import CA30M.Returning using (refuse-it)
open import Saved.Opening using (Queries)
open import CA32M.Moving
open import CA32M.Steps
open import CA32M.Right as M using (Arrives; suffix; reserve; room-for; opened-as; there-at)
open import CA33M.Planning using (pages-for)
open import CA33M.Lengths
import CA33M.Reach as Reach
open import CA34M.Schedules using (total; before; replay)
import CA34M.Desk as Whole
open Whole using (pages-told)
import CA34M.Right as Schedules
open import CA35M.Traces
open import CA35M.Exact
open import CA35M.Last
import CA35M.Desk as Desk

module _ (Q : Queries) (wire : S.Seen Q → List Symbol) (notice full : List Symbol) where
  open Queries Q

  module _ (q : Query) (start : Nat) where
    private
      t = tree q
      N = all-of-it start t
      new-in : List (Line Q) → Nat
      new-in = Whole.all-new Q wire notice full

    -- The search with the number T
    from : Nat → Session Answer
    from = after-it Q q start

    -- Its trace, for all that these pages may make
    trace : (T : Nat) → List Request → Trace
    trace T rs = recorded (quotas rs) (from T)

    -- All that the second desk says.
    said : Budget → (limit T : Nat) → Store → List Request → List (Line Q)
    said b limit T h rs = Desks.at-desk Q refuse-it wire notice full b (going-on Q limit q h (text Q q start T) rs)

    -- All that it says if all pages come: the text is opened, it is replayed, and then each page.
    in-full-from : (T : Nat) → List Request → List (Line Q)
    in-full-from T rs = (passed (opened-as Q refuse-it wire notice full q start T) , (0 , (0 , count Q (text Q q start T))))
                        ∷ (passed (there-at Q refuse-it wire notice full q start T) , (T , (0 , 0))) ∷ suffix Q refuse-it wire notice full q start rs T (from T)

    -- All that isn't credit for pages. The room depends on the answers, and so it is apart. The desk sets
    -- aside no less than a page's transition cap, also if it stops before.
    record Others (b : Budget) (limit T : Nat) (rs : List Request) : Set where
      field
        arrives  : Arrives Q refuse-it wire notice full q start b limit T
        commands : suc (suc (length rs)) ≤ Budget.commands b
        new-work : quotas rs ≤ Budget.allowance b
        room     : length (wire (opened-as Q refuse-it wire notice full q start T)) + (length (wire (there-at Q refuse-it wire notice full q start T))
                   + room-for Q refuse-it wire notice full q start rs T (from T)) ≤ Budget.room b

    private
      Reserve : List Request → Nat → Session Answer → Nat
      Reserve = reserve Q refuse-it wire notice full q start

      as-made : (T : Nat) (rs : List Request) → made rs (from T) ≡ stops (trace T rs) rs
      as-made T rs = stops-are rs (quotas rs) (from T) (≤-refl (quotas rs))

      -- The same pages as whole ones begin at the same numbers.
      same-reserve : (rs : List Request) (T : Nat) (y : Session Answer) → Reserve rs T y ≡ Reserve (pages-for (made rs y)) T y
      same-reserve []       T y = refl
      same-reserve (r ∷ rs) T y = by (used-by (whole u) y) (more (whole u) y) (fst (as-whole r y)) (snd (as-whole r y))
        where
        u = used-by r y
        by : (v : Nat) (a : List Answer × Session Answer) → v ≡ u → a ≡ more r y
           → Room.larger T (Reserve rs (T + u) (snd (more r y))) ≡ Room.larger T (Reserve (pages-for (made rs (snd (more r y)))) (T + v) (snd a))
        by .u .(more r y) refl refl = cong (Room.larger T) (same-reserve rs (T + u) (snd (more r y)))

      -- Pages stay in the search.
      in-search : (rs : List Request) (T : Nat) → T ≤ N → T + total (made rs (from T)) ≤ N
      in-search []       T v = subst (_≤ N) (sym (+-zero T)) v
      in-search (r ∷ rs) T v = subst (_≤ N) (assoc T u (total (made rs (snd (more r (from T))))))
          (subst (λ y → (T + u) + total (made rs y) ≤ N) (left-later Q q start T r) (in-search rs (T + u) one))
        where
        u = used-by r (from T)
        one : T + u ≤ N
        one = subst (λ v → T + v ≤ N) (fst (as-whole r (from T))) (Reach.Reached.in-it (Reach.one-page Q refuse-it wire notice full q start T u v))

      before-all : (ns : List Nat) → before ns ≤ total ns
      before-all []           = tt
      before-all (n ∷ [])     = tt
      before-all (n ∷ m ∷ ns) = on-left n {before (m ∷ ns)} {total (m ∷ ns)} (before-all (m ∷ ns))

      -- So the last one begins before the end, or at it.
      begins-in : (rs : List Request) (T : Nat) → T ≤ N → T + before (made rs (from T)) ≤ N
      begins-in rs T v = ≤-trans (T + before (made rs (from T))) (T + total (made rs (from T))) N (on-left T {before (made rs (from T))} {total (made rs (from T))} (before-all (made rs (from T)))) (in-search rs T v)

      made-least : (rs : List Request) (y : Session Answer) → total (made rs y) ≤ quotas rs
      made-least []                             y = tt
      made-least (r@(k answers-within n) ∷ rs) y = ≤-both (used-by r y) n (total (made rs (snd (more r y)))) (quotas rs) (most-made r y) (made-least rs (snd (more r y)))

      as-many : (rs : List Request) (y : Session Answer) → length (made rs y) ≡ length rs
      as-many []       y = refl
      as-many (r ∷ rs) y = cong suc (as-many rs (snd (more r y)))

      after-replay : (T a C : Nat) → T + a ≤ C → a ≤ C - T
      after-replay zero    a C       p = p
      after-replay (suc T) a (suc C) p = after-replay T a C p

      same-lines : (b : Budget) (limit T : Nat) (h : Store) (rs : List Request) → T ≤ N → quotas rs ≤ Budget.allowance b
                 → said b limit T h rs ≡ Schedules.said Q wire notice full q start b limit T h (made rs (from T))
      same-lines b limit T h rs v p = Desk.same-text Q wire notice full q start rs b limit T h v p

      allowed : (b : Budget) (T : Nat) (rs : List Request) → quotas rs ≤ Budget.allowance b → total (made rs (from T)) ≤ Budget.allowance b
      allowed b T rs p = ≤-trans (total (made rs (from T))) (quotas rs) (Budget.allowance b) (made-least rs (from T)) p

    --------------------------------------------------------------------
    -- A known trace

    private
      -- With the lengths at which the pages stop
      comes : (b : Budget) (limit T : Nat) (h : Store) (r : Request) (rs : List Request) → T ≤ N → Others b limit T (r ∷ rs)
            → T + smaller (T + before (made (r ∷ rs) (from T))) N ≤ Budget.credit b → said b limit T h (r ∷ rs) ≡ in-full-from T (r ∷ rs)
      comes b limit T h r rs v o c = M.goes-on Q refuse-it wire notice full q start b limit (r ∷ rs) T h v record
        { arrives       = arrives
        ; some-commands = commands
        ; for-pages     = ≤-trans (Reserve (r ∷ rs) T (from T)) (smaller (T + before ns) N) (Budget.credit b - T)
                            (subst (_≤ smaller (T + before ns) N) (sym (same-reserve (r ∷ rs) T (from T))) (Whole.is-reserved Q wire notice full q start (used-by r (from T)) (made rs (snd (more r (from T)))) T v))
                            (after-replay T _ (Budget.credit b) c)
        ; new-work      = new-work
        ; to-begin      = room }
        where
        open Others o
        ns = made (r ∷ rs) (from T)

    all-come : (b : Budget) (limit T : Nat) (h : Store) (rs : List Request) → T ≤ N → Others b limit T rs → replay-for T (trace T rs) rs ≤ Budget.credit b
             → said b limit T h rs ≡ in-full-from T rs
    all-come b limit T h []       v o c = M.goes-on Q refuse-it wire notice full q start b limit [] T h v record
      { arrives = Others.arrives o ; some-commands = Others.commands o ; for-pages = tt ; new-work = tt ; to-begin = Others.room o }
    all-come b limit T h (r ∷ rs) v o c = comes b limit T h r rs v o
      (≤-trans (T + smaller (T + before ns) N) (T + (T + before ns)) (Budget.credit b) (on-left T {smaller (T + before ns) N} {T + before ns} (fst (smaller-of (T + before ns) N)))
        (subst (λ ns → replay T ns ≤ Budget.credit b) (sym (as-made T (r ∷ rs))) c))
      where ns = made (r ∷ rs) (from T)

    for-replies : (b : Budget) (limit T : Nat) (h : Store) (r : Request) (rs : List Request) → T ≤ N → quotas (r ∷ rs) ≤ Budget.allowance b
                → length (r ∷ rs) ≤ pages-told (said b limit T h (r ∷ rs)) → replay-for T (trace T (r ∷ rs)) (r ∷ rs) ≤ Budget.credit b
    for-replies b limit T h r rs v p l = subst (λ ns → replay T ns ≤ Budget.credit b) (as-made T (r ∷ rs))
        (≤-trans (T + (T + before ns)) (T + smaller (T + before ns) N) (Budget.credit b)
          (on-left T {T + before ns} {smaller (T + before ns) N} (smaller-most (T + before ns) N (T + before ns) (≤-refl (T + before ns)) (begins-in (r ∷ rs) T v)))
          (Schedules.for-replies Q wire notice full q start b limit T h (used-by r (from T)) (made rs (snd (more r (from T)))) v (allowed b T (r ∷ rs) p)
            (subst (_≤ pages-told (Schedules.said Q wire notice full q start b limit T h ns)) (sym (as-many (r ∷ rs) (from T)))
              (subst (λ ls → length (r ∷ rs) ≤ pages-told ls) (same-lines b limit T h (r ∷ rs) v p) l))))
      where ns = made (r ∷ rs) (from T)

    -- More new transitions than those before the last page
    for-work : (b : Budget) (limit T : Nat) (h : Store) (r : Request) (rs : List Request) → T ≤ N → quotas (r ∷ rs) ≤ Budget.allowance b
             → suc (before (stops (trace T (r ∷ rs)) (r ∷ rs))) ≤ new-in (said b limit T h (r ∷ rs)) → replay-for T (trace T (r ∷ rs)) (r ∷ rs) ≤ Budget.credit b
    for-work b limit T h r rs v p l = subst (λ ns → replay T ns ≤ Budget.credit b) (as-made T (r ∷ rs))
      (Schedules.for-all-work Q wire notice full q start b limit T h (used-by r (from T)) (made rs (snd (more r (from T)))) v (allowed b T (r ∷ rs) p)
        (subst (λ ls → suc (before (made (r ∷ rs) (from T))) ≤ new-in ls) (same-lines b limit T h (r ∷ rs) v p)
          (subst (λ ns → suc (before ns) ≤ new-in (said b limit T h (r ∷ rs))) (sym (as-made T (r ∷ rs))) l)))

    --------------------------------------------------------------------
    -- An unknown one

    any-trace : (b : Budget) (limit T : Nat) (h : Store) (rs : List Request) → T ≤ N → Others b limit T rs → replay-any T rs ≤ Budget.credit b
              → said b limit T h rs ≡ in-full-from T rs
    any-trace b limit T h rs v o c = all-come b limit T h rs v o (≤-trans (replay-for T (trace T rs) rs) (replay-any T rs) (Budget.credit b) (any-is-enough T rs (trace T rs)) c)

    -- N alone is enough to know, whatever the pages are.
    to-the-end : (b : Budget) (limit T : Nat) (h : Store) (rs : List Request) → T ≤ N → Others b limit T rs → T + N ≤ Budget.credit b
               → said b limit T h rs ≡ in-full-from T rs
    to-the-end b limit T h []       v o c = all-come b limit T h [] v o (≤-trans T (T + N) (Budget.credit b) (up-to T N) c)
    to-the-end b limit T h (r ∷ rs) v o c = comes b limit T h r rs v o
      (≤-trans (T + smaller (T + before ns) N) (T + N) (Budget.credit b) (on-left T {smaller (T + before ns) N} {N} (snd (smaller-of (T + before ns) N))) c)
      where ns = made (r ∷ rs) (from T)
