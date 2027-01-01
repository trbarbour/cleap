{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38I, a saved search whose output may end between any two lines, also in the middle of a
-- command with many pages, any number of times. The user keeps the complete lines. To go on they need
--
--   the last number on the screen, or 0 if it shows no page;
--   the query, the first limit and the old layout, as in CA37T;
--   and what says the layout: any text of this search that is still there, or the layout itself.
--
-- `Journey` is what a user has after any commands, and any stops with such a restart.
--
--   `interrupted`   an interrupted command leaves the state of a command with fewer pages, and its
--                   number is the last one on the screen;
--   `one-search`    so the lines on the screen have the rows, in order, and the status of one search
--                   that never stopped, and the latest text has their number;
--   `readable`      whoever has the text, the screen and the old layout reads those rows;
--   `resumes`       a restart with such evidence always succeeds. It does so for any number, so it
--                   is no check of the number. CA38I.Controls has a wrong number that it accepts.
module CA38I.Between where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (cut; answers; status)
open import CA11J.Rounds using (Request)
open import CA11J.RoundsStores using (list)
open import CA22B.Text using (Symbol)
open import CA22M.Client using (Shown)
open import CA35I.Whole using (rows; last-status; last-number; lines-in; whole)
open import CA36I.Layouts using (Layout; Row; Sign; shown)
open import CA36I.Envelope
open import CA36I.EnvelopeRight using (look-sealed; look-saved)
open import CA36J.Stops
open import CA37I.Handing using (strip; module Strip)
open import CA37I.Releases using (read-knowing; layout-by)
open import CA37J.Owner using (Held; nothing-yet; holding; Command)
open import CA37T.Owner
open import CA37T.OwnerRight
open import CA38I.Resume
open import CA38I.Through hiding (stored; sealed-in)
open import Saved.Header using (exactly; within; admit; save)
open import Saved.HeaderRight using (own-exactly)
open import Saved.Opening using (owner-of)

private
  take-first : {A : Set} (as bs : List A) → take (length as) (as ++ bs) ≡ as
  take-first []       bs = refl
  take-first (a ∷ as) bs = cong (a ∷_) (take-first as bs)

  and-none : {A : Set} (as : List A) → as ++ [] ≡ as
  and-none []       = refl
  and-none (a ∷ as) = cong (a ∷_) (and-none as)

module _ (R : Row-queries) (q : Row-queries.Query R) (first : Nat) (old : Layout) where
  private
    Q = queries-of R
    Line = Shown Row
    at = place R q first old
    at-once = perform R q first old
  open Log
  open Good

  ----------------------------------------------------------------------
  -- What is still there after a stop

  -- A text of this search has a number, but which one doesn't matter. It may be one that the search
  -- was never stopped at.
  data Belongs (l : Layout) (limit : Nat) : Survivor → Set where
    of-this-search : (m : Nat) {t : List Symbol} → Stored R q first old l (at m) t → within limit (strip t) ≡ true → Belongs l limit (a-text t)
    as-it-is       : Belongs l limit (layout-is l)

  private
    untagged-at : (n : Nat) → look (at n) ≡ untagged
    untagged-at n = look-saved (owner-of Q q) first n

  Holds-at : Layout → Nat → Held → Set
  Holds-at l n h = Σ (List Symbol) λ t → (h ≡ holding t n) × Stored R q first old l (at n) t

  resumes : {l : Layout} {limit : Nat} {s : Survivor} → Belongs l limit s → (n : Nat) → Σ Held λ h → (resume R q first old limit s n ≡ just h) × Holds-at l n h
  resumes {l} as-it-is n = _ , (refl , (_ , (refl , sealed-in refl)))
  resumes {l} {limit} (of-this-search m {t} s w) n = by s
    where
    o = owner-of Q q
    ours : within limit (at m) ≡ true → admit limit (exactly first) o (at m) ≡ _
    ours = own-exactly limit o first m
    by : Stored R q first old l (at m) t → Σ Held λ h → (restart R q first old limit t n ≡ just h) × Holds-at l n h
    by (sealed-in refl)   = _ , (trans (cong (Restart.by R q first old limit t n) (look-sealed l (at m)))
      (cong (λ a → Restart.if-ours R q first old limit t n a (seal l (at n))) (ours (trans (cong (λ z → within limit (Strip.by t z)) (sym (look-sealed l (at m)))) w))) , (_ , (refl , sealed-in refl)))
    by (as-before refl j) = _ , (trans (cong (Restart.by R q first old limit t n) (untagged-at m))
      (cong (λ a → Restart.if-ours R q first old limit t n a (at n)) (ours (trans (cong (λ z → within limit (Strip.by t z)) (sym (untagged-at m))) w))) , (_ , (refl , as-before refl j)))

  ----------------------------------------------------------------------
  -- All complete lines on the screen, and the history of the commands that gave a text

  record Mirrors (g : Log R q first old) (ls : List Line) : Set where
    field
      same-rows  : rows (kept g) ≡ rows ls
      same-end   : last-status cut (kept g) ≡ last-status cut ls
      same-place : last-number 0 (kept g) ≡ last-number 0 ls
  open Mirrors

  private
    both : {g : Log R q first old} {ls : List Line} (o : List Line) → Mirrors g ls → {h : Held} {rs : List Request} {ss : List Sign} → Mirrors (log h rs (kept g ++ o) ss) (ls ++ o)
    both {g} {ls} o m = record
      { same-rows  = trans (rows-over (kept g) o) (trans (cong (_++ rows o) (same-rows m)) (sym (rows-over ls o)))
      ; same-end   = trans (status-over cut (kept g) o) (trans (cong (λ w → last-status w o) (same-end m)) (sym (status-over cut ls o)))
      ; same-place = trans (number-over 0 (kept g) o) (trans (cong (λ n → last-number n o) (same-place m)) (sym (number-over 0 ls o))) }

    only-seen : {g : Log R q first old} {ls o : List Line} → Silent o → Mirrors g ls → {h : Held} {ss : List Sign} → Mirrors (log h (asked g) (kept g) ss) (ls ++ o)
    only-seen {g} {ls} {o} s m = record
      { same-rows  = trans (same-rows m) (sym (trans (rows-over ls o) (trans (cong (rows ls ++_) (Silent.no-rows s)) (and-none (rows ls)))))
      ; same-end   = trans (same-end m) (sym (trans (status-over cut ls o) (Silent.same-status s _)))
      ; same-place = trans (same-place m) (sym (trans (number-over 0 ls o) (Silent.same-number s _))) }

    added : {g : Log R q first old} {ls : List Line} → Mirrors g ls → (rs : List Request) (d : Done R q first old) → (text-given R q first old d ≡ nothing → Silent (lines-shown R q first old d))
          → Mirrors (add R q first old g rs d) (ls ++ lines-shown R q first old d)
    added m rs (shows l r (just _) now) s = both (lines-in r) m
    added m rs (shows l r nothing now)  s = only-seen (s refl) m
    added m rs (not-opened _)           s = only-seen silent-none m
    added m rs not-latest               s = only-seen silent-none m

  mirrors-one : {g : Log R q first old} {ls : List Line} → Mirrors g ls → (v : Release) (c : Command) → Mirrors (after-one R q first old g (v , c)) (ls ++ lines-shown R q first old (at-once (was g) v c))
  mirrors-one {g} m v c = added m (Command.wanted c) (at-once (was g) v c) (quiet R q first old (was g) v c)

  ----------------------------------------------------------------------
  -- One interrupted command

  -- The state of the command with as many calls and pages as lines were seen
  after-part : Log R q first old → Release → Command → List Line → Log R q first old
  after-part g v c seen = after-one R q first old g (v , shorter (length seen) (was g) c)

  part-is : (g : Log R q first old) (v : Release) (c : Command) (seen rest : List Line) → lines-shown R q first old (at-once (was g) v c) ≡ seen ++ rest
          → lines-shown R q first old (at-once (was g) v (shorter (length seen) (was g) c)) ≡ seen
  part-is g v c seen rest e = trans (sym (cut-short R q first old (length seen) (was g) v c)) (trans (cong (take (length seen)) e) (take-first seen rest))

  written-as : Maybe Layout → List Row → List Sign
  written-as (just l) vs = shown l vs
  written-as nothing  vs = []

  -- What is on the screen is what that command shows, sign for sign.
  part-on-screen : (g : Log R q first old) (v : Release) (c : Command) (seen rest : List Line) → lines-shown R q first old (at-once (was g) v c) ≡ seen ++ rest
                 → screen (after-part g v c seen) ≡ screen g ++ written-as (layout-shown R q first old (at-once (was g) v c)) (rows seen)
  part-on-screen g v c seen rest e = trans (by (at-once (was g) v c′))
    (trans (cong (λ l → screen g ++ written-as l (rows (lines-shown R q first old (at-once (was g) v c′)))) (sym (cut-layout R q first old (length seen) (was g) v c)))
           (cong (λ ls → screen g ++ written-as (layout-shown R q first old (at-once (was g) v c)) (rows ls)) (part-is g v c seen rest e)))
    where
    c′ = shorter (length seen) (was g) c
    by : (d : Done R q first old) → screen (add R q first old g (Command.wanted c′) d) ≡ screen g ++ written-as (layout-shown R q first old d) (rows (lines-shown R q first old d))
    by (shows l r (just _) now) = refl
    by (shows l r nothing now)  = refl
    by (not-opened _)           = sym (and-none (screen g))
    by not-latest               = sym (and-none (screen g))

  interrupted : {l : Layout} {g : Log R q first old} {ls : List Line} → Good R q first old l g → Mirrors g ls
              → (v : Release) → Honestly R q first old v → (c : Command) (seen rest : List Line) → lines-shown R q first old (at-once (was g) v c) ≡ seen ++ rest
              → Σ (Good R q first old l (after-part g v c seen)) λ now → Mirrors (after-part g v c seen) (ls ++ seen) × (number now ≡ last-number 0 (ls ++ seen))
  interrupted {l} {g} {ls} now m v honest c seen rest e = now′ , (m′ , trans (counted now′) (same-place m′))
    where
    now′ = same-layout-after-one R q first old now v honest (shorter (length seen) (was g) c)
    m′ : Mirrors (after-part g v c seen) (ls ++ seen)
    m′ = subst (λ o → Mirrors (after-part g v c seen) (ls ++ o)) (part-is g v c seen rest e) (mirrors-one m v (shorter (length seen) (was g) c))

  ----------------------------------------------------------------------
  -- Any commands, and any stops

  layout-of : Held → Layout
  layout-of nothing-yet   = old
  layout-of (holding t _) = layout-by R q first old (look t)

  data Journey : Log R q first old → List Line → Set where
    nothing-so-far : Journey (nothing-done R q first old) []
    whole-command  : {g : Log R q first old} {ls : List Line} → Journey g ls
                   → (v : Release) → Honestly R q first old v → (c : Command)
                   → Journey (after-one R q first old g (v , c)) (ls ++ lines-shown R q first old (at-once (was g) v c))
    stopped        : {g : Log R q first old} {ls : List Line} → Journey g ls
                   → (v : Release) → Honestly R q first old v → (c : Command)
                   → (seen rest : List Line) → lines-shown R q first old (at-once (was g) v c) ≡ seen ++ rest
                   → (limit : Nat) (s : Survivor) → Belongs (layout-of (was (after-part g v c seen))) limit s
                   → {h : Held} → resume R q first old limit s (last-number 0 (ls ++ seen)) ≡ just h
                   → Journey (again R q first old h (after-part g v c seen)) (ls ++ seen)

  private
    just-is : {A : Set} {a b : A} → just a ≡ just b → a ≡ b
    just-is {a = a} e = cong (λ { (just c) → c ; nothing → a }) e

    layout-held : {l : Layout} {g : Log R q first old} → Good R q first old l g → layout-of (was g) ≡ l
    layout-held {l} {g} now = trans (cong layout-of (holds now)) (by {last-number 0 (kept g)} (stored-at (stored now)))
      where
      inner-is : inner now ≡ at (last-number 0 (kept g))
      inner-is = its-text Q q first (history now)
      stored-at : Stored R q first old l (inner now) (text now) → Stored R q first old l (at (last-number 0 (kept g))) (text now)
      stored-at = subst (λ i → Stored R q first old l i (text now)) inner-is
      by : {n : Nat} {t : List Symbol} → Stored R q first old l (at n) t → layout-by R q first old (look t) ≡ l
      by {n} (sealed-in refl)   = cong (layout-by R q first old) (look-sealed l (at n))
      by {n} (as-before refl j) = trans (cong (layout-by R q first old) (untagged-at n)) (sym j)

    put-in : {l : Layout} {g : Log R q first old} → Good R q first old l g → {h : Held} {n : Nat} → n ≡ last-number 0 (kept g) → Holds-at l n h → Good R q first old l (again R q first old h g)
    put-in {l} {g} now {h} {n} i (t , (j , s)) = good t (at n) n j s (subst (Kept Q q first (asked g) (kept g)) (trans (its-text Q q first (history now)) (cong at (sym i))) (history now)) i (looks now)

    -- Before the first page the screen is empty, and the text has the number 0.
    at-the-start : Good R q first old old (again R q first old (holding (at 0) 0) (nothing-done R q first old))
    at-the-start = good (at 0) (at 0) 0 refl (as-before refl refl) (begun list [] refl) refl refl

    continued : {g : Log R q first old} {ls : List Line} → Fine R q first old g → Mirrors g ls → {limit : Nat} {s : Survivor} {h : Held}
              → Belongs (layout-of (was g)) limit s → resume R q first old limit s (last-number 0 ls) ≡ just h → Fine R q first old (again R q first old h g)
    continued {g} {ls} f m {limit} {s} {h} b r = by f
      where
      it = resumes b (last-number 0 ls)
      its : Holds-at (layout-of (was g)) (last-number 0 ls) h
      its = subst (Holds-at (layout-of (was g)) (last-number 0 ls)) (just-is (trans (sym (fst (snd it))) r)) (snd (snd it))
      by : Fine R q first old g → Fine R q first old (again R q first old h g)
      by (not-begun refl)  = begun-in old (put-in at-the-start (sym (same-place m)) its)
      by (begun-in l now) = begun-in l (put-in now (sym (same-place m)) (subst (λ l → Holds-at l (last-number 0 ls) h) (layout-held now) its))

  right : {g : Log R q first old} {ls : List Line} → Journey g ls → Fine R q first old g × Mirrors g ls
  right nothing-so-far = not-begun refl , record { same-rows = refl ; same-end = refl ; same-place = refl }
  right (whole-command j v honest c) = let f , m = right j in fine-on R q first old f ((v , c) ∷ []) (honest , tt) , mirrors-one m v c
  right (stopped {g} {ls} j v honest c seen rest e limit s b r) = continued f′ m′ b r , record { same-rows = same-rows m′ ; same-end = same-end m′ ; same-place = same-place m′ }
    where
    c′ = shorter (length seen) (was g) c
    f′ : Fine R q first old (after-part g v c seen)
    f′ = fine-on R q first old (fst (right j)) ((v , c′) ∷ []) (honest , tt)
    m′ : Mirrors (after-part g v c seen) (ls ++ seen)
    m′ = subst (λ o → Mirrors (after-part g v c seen) (ls ++ o)) (part-is g v c seen rest e) (mirrors-one (snd (right j)) v c′)

  module _ {g : Log R q first old} {ls : List Line} (j : Journey g ls) {t : List Symbol} {n : Nat} (h : was g ≡ holding t n) where
    private
      read = one-reading R q first old (fst (right j)) h

    readable : read-knowing R q first old t (screen g) ≡ just (answers (whole Q q first (asked g)))
    readable = fst read

    one-search : (rows ls ≡ answers (whole Q q first (asked g))) × ((last-status cut ls ≡ status (whole Q q first (asked g))) × (n ≡ last-number 0 ls))
    one-search = by (fst (right j))
      where
      m = snd (right j)
      by : Fine R q first old g → (rows ls ≡ answers (whole Q q first (asked g))) × ((last-status cut ls ≡ status (whole Q q first (asked g))) × (n ≡ last-number 0 ls))
      by (not-begun refl) = ⊥-elim (none h)
        where
        none : nothing-yet ≡ holding t n → ⊥
        none ()
      by (begun-in l now) = trans (sym (same-rows m)) (fst (as-one Q q first (history now)))
        , (trans (sym (same-end m)) (snd read)
        , trans (same-number (trans (sym h) (holds now))) (trans (counted now) (same-place m)))
        where
        same-number : {t t′ : List Symbol} {n n′ : Nat} → holding t n ≡ holding t′ n′ → n ≡ n′
        same-number {n = n} e = cong (λ { (holding _ k) → k ; nothing-yet → n }) e
