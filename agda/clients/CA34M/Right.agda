{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34M, what a schedule needs, for every client of Saved.Opening, every store and every way of
-- writing. The text is at T, N is the end of the search, and the desk is CA32M's second one, which declines
-- pages. `Schedule D L ns` says that ns are pages of 1 to L transitions, D in all.
--
-- For any one schedule:
--   `all-come`      with `replay T ns` as credit, and enough of the rest, all pages come;
--   `at-the-end`    if the search ends before the last page begins, T + N is enough for that;
--   `for-replies`   whoever is told all pages had one of the two, whatever the room, the commands, the
--                   input and the places were, and however it ended;
--   `for-work`      whoever made more than some first pages make had T and the number after them. So the
--                   pages that begin before the end need their own `replay`, and those after it nothing;
--   `for-all-work`  if D is there to be made, `replay T ns` is just what making it needs.
-- For all schedules of D by pages of at most L:
--   `least-ones`    `replay` is CA33M's least credit just when the last page has min(D, L) transitions;
--   `early-comes`   `early` comes with CA33M's least credit, commands and transitions;
--   `best-first`    and no schedule that makes D with this credit has a longer first page.
module CA34M.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_; ≤-refl)
open import Agda.Builtin.Nat using (_-_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request; Session)
open import CA11J.RoundsStores using () renaming (Keeping to Store)
open import CA19J.Runs using (≤-trans; spent; quotas)
open import CA20J.Checkpoint using (all-of-it)
open import CA21D.Checking using (smaller)
open import CA22B.Text using (Symbol)
import CA26Q.Desk as D
open import CA27Q.Shared as S using ()
open import CA29K.Room as Room using (passed; Line)
open import CA25I.Desk using (count)
open import CA30M.Returning using (refuse-it)
open import Saved.Opening using (Queries)
open import CA32M.Moving
open import CA32M.Steps
open import CA32M.Right as M using (Arrives; suffix; room-for; opened-as; there-at)
open import CA33M.Planning using (Needs; least; pages-for)
open import CA33M.Lengths
import CA33M.Reach as Reach
import CA33M.Right as Given
open import CA34M.Schedules
open import CA34M.Cheapest
import CA34M.Desk as Desk
open Desk using (pages-told)

module _ (Q : Queries) (wire : S.Seen Q → List Symbol) (notice full : List Symbol) where
  open Queries Q

  module _ (q : Query) (start : Nat) where
    private
      t = tree q
      N = all-of-it start t
      after : Nat → Session Answer
      after = after-it Q q start
      new-in : List (Line Q) → Nat
      new-in = Desk.all-new Q wire notice full

    -- All that the second desk says.
    said : Budget → (limit T : Nat) → Store → List Nat → List (Line Q)
    said b limit T h ns = Desks.at-desk Q refuse-it wire notice full b (going-on Q limit q h (text Q q start T) (pages-for ns))

    -- All that it says if all pages come: the text is opened, it is replayed, and then each page.
    in-full : (T : Nat) → List Nat → List (Line Q)
    in-full T ns = (passed (opened-as Q refuse-it wire notice full q start T) , (0 , (0 , count Q (text Q q start T))))
                   ∷ (passed (there-at Q refuse-it wire notice full q start T) , (T , (0 , 0))) ∷ suffix Q refuse-it wire notice full q start (pages-for ns) T (after T)

    -- All that isn't credit for pages. The room depends on the answers, and so it is apart.
    record Others (b : Budget) (limit T : Nat) (ns : List Nat) : Set where
      field
        arrives  : Arrives Q refuse-it wire notice full q start b limit T
        commands : suc (suc (length ns)) ≤ Budget.commands b
        new-work : total ns ≤ Budget.allowance b
        room     : length (wire (opened-as Q refuse-it wire notice full q start T)) + (length (wire (there-at Q refuse-it wire notice full q start T))
                   + room-for Q refuse-it wire notice full q start (pages-for ns) T (after T)) ≤ Budget.room b

    private
      as-many : (ns : List Nat) → length (pages-for ns) ≡ length ns
      as-many []       = refl
      as-many (n ∷ ns) = cong suc (as-many ns)

      as-long : (ns : List Nat) → quotas (pages-for ns) ≡ total ns
      as-long []       = refl
      as-long (n ∷ ns) = cong (n +_) (as-long ns)

      same-total : (ns : List Nat) → Reach.total Q refuse-it wire notice full q start ns ≡ total ns
      same-total []       = refl
      same-total (n ∷ ns) = cong (n +_) (same-total ns)

      -- What is free after the replay
      after-replay : (T a C : Nat) → T + a ≤ C → a ≤ C - T
      after-replay zero    a C       p = p
      after-replay (suc T) a (suc C) p = after-replay T a C p

      -- If x is free after the replay, and is no less than T, then T was covered.
      with-replay : (C T x : Nat) → T ≤ x → x ≤ C - T → T + x ≤ C
      with-replay C T x q p = subst (T + x ≤_) (trans (comm T (C - T)) (minus-is C T (≤-trans T (C - T) C (≤-trans T x (C - T) q p) (minus-least C T C (up-to C T))))) (on-left T {x} {C - T} p)

    --------------------------------------------------------------------
    -- One schedule

    -- No page begins after T + before ns, and none after the end.
    at-the-end : (b : Budget) (limit T : Nat) (h : Store) (n : Nat) (ns : List Nat) → T ≤ N → Others b limit T (n ∷ ns)
               → T + smaller (T + before (n ∷ ns)) N ≤ Budget.credit b → said b limit T h (n ∷ ns) ≡ in-full T (n ∷ ns)
    at-the-end b limit T h n ns v o c = M.goes-on Q refuse-it wire notice full q start b limit (pages-for (n ∷ ns)) T h v record
      { arrives       = arrives
      ; some-commands = subst (λ k → suc (suc k) ≤ Budget.commands b) (sym (as-many (n ∷ ns))) commands
      ; for-pages     = ≤-trans (M.reserve Q refuse-it wire notice full q start (pages-for (n ∷ ns)) T (after T)) (smaller (T + before (n ∷ ns)) N) (Budget.credit b - T) (Desk.is-reserved Q wire notice full q start n ns T v) (after-replay T _ (Budget.credit b) c)
      ; new-work      = subst (_≤ Budget.allowance b) (sym (as-long (n ∷ ns))) new-work
      ; to-begin      = room }
      where open Others o

    all-come : (b : Budget) (limit T : Nat) (h : Store) (ns : List Nat) → T ≤ N → Others b limit T ns → replay T ns ≤ Budget.credit b
             → said b limit T h ns ≡ in-full T ns
    all-come b limit T h [] v o c = M.goes-on Q refuse-it wire notice full q start b limit [] T h v record
      { arrives = Others.arrives o ; some-commands = Others.commands o ; for-pages = tt ; new-work = tt ; to-begin = Others.room o }
    all-come b limit T h (n ∷ ns) v o c = at-the-end b limit T h n ns v o
      (≤-trans (T + smaller (T + before (n ∷ ns)) N) (T + (T + before (n ∷ ns))) (Budget.credit b) (on-left T {smaller (T + before (n ∷ ns)) N} {T + before (n ∷ ns)} (fst (smaller-of (T + before (n ∷ ns)) N))) c)

    -- Then T are replayed, and D are made, or all to the end.
    makes : (T : Nat) (ns : List Nat) → T ≤ N → T + new-in (in-full T ns) ≡ smaller (T + total ns) N
    makes T ns v = trans (cong (T +_) (new-suffix (pages-for ns) T (after T)))
      (trans (Reach.reached-is Q refuse-it wire notice full q start (Reach.made Q refuse-it wire notice full q start ns T v)) (cong (λ n → smaller (T + n) N) (same-total ns)))
      where
      new-suffix : (rs : List Request) (T : Nat) (y : Session Answer) → new-in (suffix Q refuse-it wire notice full q start rs T y) ≡ spent rs y
      new-suffix []       T y = refl
      new-suffix (r ∷ rs) T y = cong (_ +_) (new-suffix rs _ _)

    for-replies : (b : Budget) (limit T : Nat) (h : Store) (n : Nat) (ns : List Nat) → T ≤ N → total (n ∷ ns) ≤ Budget.allowance b
                → length (n ∷ ns) ≤ pages-told (said b limit T h (n ∷ ns)) → T + smaller (T + before (n ∷ ns)) N ≤ Budget.credit b
    for-replies b limit T h n ns v p l = with-replay (Budget.credit b) T (smaller (T + before (n ∷ ns)) N) (smaller-most (T + before (n ∷ ns)) N T (up-to T (before (n ∷ ns))) v) (Desk.all-told Q wire notice full q start {Budget.credit b - T} {T} {new-in (said b limit T h (n ∷ ns))} {pages-told (said b limit T h (n ∷ ns))} n ns v (Desk.from-text Q wire notice full q start (n ∷ ns) b limit T h v p) l)

    -- ms are any first pages, and n is the next one.
    for-work : (b : Budget) (limit T : Nat) (h : Store) (ms ns : List Nat) → T ≤ N → total (ms ++ ns) ≤ Budget.allowance b
             → suc (total ms) ≤ new-in (said b limit T h (ms ++ ns)) → T + (T + total ms) ≤ Budget.credit b
    for-work b limit T h ms ns v p l = with-replay (Budget.credit b) T (T + total ms) (up-to T (total ms)) (Desk.began Q wire notice full q start {Budget.credit b - T} {T} {new-in (said b limit T h (ms ++ ns))} {pages-told (said b limit T h (ms ++ ns))} ms ns v (Desk.from-text Q wire notice full q start (ms ++ ns) b limit T h v p) l)

    -- So the credit for all of the schedule's work, if its last page made anything.
    for-all-work : (b : Budget) (limit T : Nat) (h : Store) (n : Nat) (ns : List Nat) → T ≤ N → total (n ∷ ns) ≤ Budget.allowance b
                 → suc (before (n ∷ ns)) ≤ new-in (said b limit T h (n ∷ ns)) → replay T (n ∷ ns) ≤ Budget.credit b
    for-all-work b limit T h n ns v p l = subst (λ x → T + (T + x) ≤ Budget.credit b) (snd (apart n ns))
      (for-work b limit T h (firsts (n ∷ ns)) (last (n ∷ ns) ∷ []) v (subst (λ ns → total ns ≤ Budget.allowance b) (fst (apart n ns)) p)
        (subst₂ (snd (apart n ns)) (fst (apart n ns)) l))
      where
      subst₂ : {x x′ : Nat} {ns ns′ : List Nat} → x′ ≡ x → ns ≡ ns′ → suc x ≤ new-in (said b limit T h ns) → suc x′ ≤ new-in (said b limit T h ns′)
      subst₂ refl refl p = p

    --------------------------------------------------------------------
    -- All schedules of D by pages of at most L

    module _ (T D L : Nat) (v : T ≤ N) (some : 1 ≤ D) where
      private
        least-credit = Needs.credit (least T D L)

      -- Any schedule that makes D has `replay` as credit.
      makes-all : (b : Budget) (limit : Nat) (h : Store) (ns : List Nat) → Schedule D L ns → D ≤ new-in (said b limit T h ns) → replay T ns ≤ Budget.credit b
      makes-all b limit h []       (schedule _ e)          p = ⊥-elim (subst (1 ≤_) (sym e) some)
      makes-all b limit h (n ∷ ns) s@(schedule f e) p = for-all-work b limit T h n ns v (subst (_≤ Budget.allowance b) (sym e) (Covers-all.allowance needs-all)) (≤-trans (suc (before (n ∷ ns))) D _ more-than p)
        where
        none-above : (ns : List Nat) → Fits L ns → Reach.None-above L (pages-for ns)
        none-above []       f             = tt
        none-above (n ∷ ns) (_ , (p , f)) = p , none-above ns f
        needs-all : Covers-all (least T D L) b
        needs-all = Given.needed Q refuse-it wire notice full q start refl b limit T D L h (pages-for (n ∷ ns)) v some (none-above (n ∷ ns) f) p
        more-than : suc (before (n ∷ ns)) ≤ D
        more-than = subst (suc (before (n ∷ ns)) ≤_) (parts s) (subst (_≤ before (n ∷ ns) + last (n ∷ ns)) (comm (before (n ∷ ns)) 1) (on-left (before (n ∷ ns)) {1} {last (n ∷ ns)} (last-some n ns f)))

      least-ones : (ns : List Nat) → Schedule D L ns → (least-credit ≤ replay T ns) × ((replay T ns ≡ least-credit → last ns ≡ smaller D L) × (last ns ≡ smaller D L → replay T ns ≡ least-credit))
      least-ones ns s = no-cheaper s some T , ((λ e → only-these s some T (subst (replay T ns ≤_) e (≤-refl (replay T ns)))) , λ e → cheapest s some e T)

      early-comes : (b : Budget) (limit : Nat) (h : Store) → 1 ≤ L → Others b limit T (early D L) → least-credit ≤ Budget.credit b → said b limit T h (early D L) ≡ in-full T (early D L)
      early-comes b limit h p o c = all-come b limit T h (early D L) v o (subst (_≤ Budget.credit b) (sym (cheapest is some full-last-page T)) c)
        where open Early (early-is D L p)

      -- Nor with more pages.
      best-first : (b : Budget) (limit : Nat) (h : Store) (ns : List Nat) → Schedule D L ns → D ≤ new-in (said b limit T h ns) → Budget.credit b ≤ least-credit → first ns ≤ first-most D L
      best-first b limit h ns s p c = first-within s (only-these s some T (≤-trans (replay T ns) (Budget.credit b) least-credit (makes-all b limit h ns s p) c))
