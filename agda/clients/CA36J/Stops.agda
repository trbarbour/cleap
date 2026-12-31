{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36J, a search that is stopped any number of times, for any `Queries`. `Kept` says what a
-- user has after the first process and any number of reopenings: the requests so far, all lines so
-- far, and the last text. Each reopening has a store, a limit on the text, calls and pages of its
-- own. A user can check its premises: the calls allow the last number in the lines so far, and the
-- process gave a text.
--
--   `as-one`          the rows of all lines, in order, and the last status are those of one search
--                     that never stopped, and so is the number;
--   `its-text`        the last text is the one that belongs to that number. So `never-stopped`: a
--                     process that was asked for all pages at once gives the same text;
--   `however-stopped` two ways to stop, with the same pages in all, leave the same rows, status and
--                     text. So whatever is asked next gets the same reply (`next-alike`);
--   `goes-on-so`      with enough calls a reopening always gives a text;
--   `nothing-lost`    at `exhausted` each row is there as often as in any complete search.
--
-- A process may show no page, or pages without a row. Nothing here is for a changed program or
-- another way to write rows.
module CA36J.Stops where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import CA11J.Rounds using (Request; Session; by-rounds)
open import CA11J.RoundsStores using (Keeping; SessionIn)
open import CA21A.Counting using (reply-in; more-counted-in)
open import CA22B.Text using (Symbol)
open import CA22M.Client using (Client; checking; ready; refused; Event; page; Shown; answered; there; missing; no-such-number; step; _then_)
open import CA22M.Exact using (sum; calls; countdown; expected; as-read) renaming (told to left-or-there)
open import Saved.Header using (as-stored; within; save)
open import Saved.Opening hiding (refused)
open import Saved.OpeningRight
open import Saved.Replies hiding (refused)
open import Saved.RepliesRight
open import CA35I.Whole as Two using (pages; rows; last-status; last-number; lines-of; end-of; lines-in; text-in; whole; in-one)

private variable
  A : Set

------------------------------------------------------------------------
-- Lines, one list after another

private
  over : (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  over []       ys zs = refl
  over (x ∷ xs) ys zs = cong (x ∷_) (over xs ys zs)

rows-over : (os os′ : List (Shown A)) → rows (os ++ os′) ≡ rows os ++ rows os′
rows-over []                     os′ = refl
rows-over (answered vs _ _ ∷ os) os′ = trans (cong (vs ++_) (rows-over os os′)) (sym (over vs (rows os) (rows os′)))
rows-over (there ∷ os)           os′ = rows-over os os′
rows-over (missing _ ∷ os)       os′ = rows-over os os′
rows-over (no-such-number ∷ os)  os′ = rows-over os os′

status-over : (w : Status) (os os′ : List (Shown A)) → last-status w (os ++ os′) ≡ last-status (last-status w os) os′
status-over w []                    os′ = refl
status-over _ (answered _ _ w ∷ os) os′ = status-over w os os′
status-over w (there ∷ os)          os′ = status-over w os os′
status-over w (missing _ ∷ os)      os′ = status-over w os os′
status-over w (no-such-number ∷ os) os′ = status-over w os os′

number-over : (T : Nat) (os os′ : List (Shown A)) → last-number T (os ++ os′) ≡ last-number (last-number T os) os′
number-over T []                    os′ = refl
number-over _ (answered _ T _ ∷ os) os′ = number-over T os os′
number-over T (there ∷ os)          os′ = number-over T os os′
number-over T (missing _ ∷ os)      os′ = number-over T os os′
number-over T (no-such-number ∷ os) os′ = number-over T os os′

-- Lines that only answer calls
record Silent (os : List (Shown A)) : Set where
  field
    no-rows : rows os ≡ []
    same-status : (w : Status) → last-status w os ≡ w
    same-number : (T : Nat) → last-number T os ≡ T
open Silent

silent-then : {os : List (Shown A)} (o : Shown A) → Silent (o ∷ []) → Silent os → Silent (o ∷ os)
silent-then {os = os} o s t = record
  { no-rows = trans (rows-over (o ∷ []) os) (trans (cong (_++ rows os) (no-rows s)) (no-rows t))
  ; same-status = λ w → trans (status-over w (o ∷ []) os) (trans (cong (λ w → last-status w os) (same-status s w)) (same-status t w))
  ; same-number = λ T → trans (number-over T (o ∷ []) os) (trans (cong (λ T → last-number T os) (same-number s T)) (same-number t T)) }

silent-none : Silent {A} []
silent-none = record { no-rows = refl ; same-status = λ _ → refl ; same-number = λ _ → refl }

silent-verdict : (m : Nat) → Silent {A} (left-or-there m ∷ [])
silent-verdict zero    = record { no-rows = refl ; same-status = λ _ → refl ; same-number = λ _ → refl }
silent-verdict (suc m) = record { no-rows = refl ; same-status = λ _ → refl ; same-number = λ _ → refl }

silent-calls : (ws : List Nat) (R : Nat) → Silent {A} (countdown left-or-there ws R)
silent-calls []       R = silent-none
silent-calls (w ∷ ws) R = silent-then (left-or-there (R - w)) (silent-verdict (R - w)) (silent-calls ws (R - w))
  where open import Agda.Builtin.Nat using (_-_)

------------------------------------------------------------------------
-- A reply, its lines and its text

module _ (Q : Queries) where
  open Queries Q

  private variable
    q : Query

  told-lines : (os : List (Shown Answer)) (t : Told Q) → lines-of (lines-then Q os t) ≡ os ++ lines-of t
  told-lines []       t = refl
  told-lines (o ∷ os) t = cong (o ∷_) (told-lines os t)

  told-end : (os : List (Shown Answer)) (t : Told Q) → end-of (lines-then Q os t) ≡ end-of t
  told-end []       t = refl
  told-end (o ∷ os) t = told-end os t

  ++-none : (os : List (Shown Answer)) → os ++ [] ≡ os
  ++-none []       = refl
  ++-none (o ∷ os) = cong (o ∷_) (++-none os)

  run-lines : (es : List Event) (r : Running Q q) → lines-of (run-on Q es r) ≡ shows Q es r
  run-lines es r = trans (cong lines-of (as-shown Q es r)) (trans (told-lines (shows Q es r) _) (++-none (shows Q es r)))

  run-end : (es : List Event) (r : Running Q q) → end-of (run-on Q es r) ≡ text-of Q (after Q es r)
  run-end es r = trans (cong end-of (as-shown Q es r)) (told-end (shows Q es r) _)

  shows-over : (es es′ : List Event) (r : Running Q q) → shows Q (es ++ es′) r ≡ shows Q es r ++ shows Q es′ (after Q es r)
  shows-over []       es′ (c with-first f) = refl
  shows-over {q} (e ∷ es) es′ (c with-first f) with step tree f q e c
  ... | o then c′ = cong (o ∷_) (shows-over es es′ (c′ with-first f))

  after-over : (es es′ : List Event) (r : Running Q q) → after Q (es ++ es′) r ≡ after Q es′ (after Q es r)
  after-over []       es′ (c with-first f) = refl
  after-over (e ∷ es) es′ (c with-first f) = after-over es es′ (_ with-first f)

pages-over : (rs rs′ : List Request) → pages (rs ++ rs′) ≡ pages rs ++ pages rs′
pages-over []       rs′ = refl
pages-over (r ∷ rs) rs′ = cong (page r ∷_) (pages-over rs rs′)

------------------------------------------------------------------------
-- One query

module _ (Q : Queries) (q : Queries.Query Q) (first : Nat) where
  open Queries Q

  began : Keeping → List Request → Reply Q
  began h rs = reply Q (begin h first q (pages rs))

  went-on : Keeping → (limit : Nat) → List Symbol → List Nat → List Request → Reply Q
  went-on h limit text ws rs = reply Q (go-on h limit as-stored q text (calls ws ++ pages rs))

  -- What a user has: all requests, all lines and the last text
  data Kept : List Request → List (Shown Answer) → List Symbol → Set where
    begun     : (h : Keeping) (rs : List Request) {text : List Symbol} → text-in (began h rs) ≡ just text → Kept rs (lines-in (began h rs)) text
    and-again : {rs : List Request} {os : List (Shown Answer)} {text : List Symbol} → Kept rs os text
              → (h : Keeping) (limit : Nat) (ws : List Nat) (rs′ : List Request) {text′ : List Symbol}
              → within limit text ≡ true → last-number 0 os ≤ sum ws → text-in (went-on h limit text ws rs′) ≡ just text′
              → Kept (rs ++ rs′) (os ++ lines-in (went-on h limit text ws rs′)) text′

  stops : {rs : List Request} {os : List (Shown Answer)} {text : List Symbol} → Kept rs os text → Nat
  stops (begun _ _ _)               = 0
  stops (and-again k _ _ _ _ _ _ _) = suc (stops k)

  private
    start : Keeping → Running Q q
    start = from-the-start Q q first

    -- After pages a search is ready, at the number that was shown last.
    Ready-at : Nat → Running Q q → Set
    Ready-at T (c with-first f) = (f ≡ first) × (Σ Keeping λ h → Σ (SessionIn h Answer) λ x → c ≡ ready h T x)

    still-ready : (rs : List Request) (h : Keeping) (T : Nat) (x : SessionIn h Answer) → Ready-at (last-number T (shows Q {q} (pages rs) (ready h T x with-first first))) (after Q (pages rs) (ready h T x with-first first))
    still-ready []       h T x = refl , (h , (x , refl))
    still-ready (r ∷ rs) h T x with more-counted-in h r x
    ... | reply-in vs x′ n = still-ready rs h (T + n) x′

    ready-text : (T : Nat) (r : Running Q q) → Ready-at T r → text-of Q r ≡ just (save (owner-of Q q) first T)
    ready-text T (_ with-first _) (refl , (h , (x , refl))) = refl

    its-number : (r : Running Q q) (T : Nat) → Ready-at T r → (real : Real Q r) (limit : Nat) (text : List Symbol) (e : text-of Q r ≡ just text) (s : within limit text ≡ true)
               → number-in Q (goes-on Q r real limit text e s) ≡ T
    its-number (_ with-first _) T (_ , (h , (x , refl))) real limit text e s = refl

    -- The one search that all processes go on with: that of the first process, if it hadn't stopped
    record Alike (h : Keeping) (rs : List Request) (os : List (Shown Answer)) : Set where
      field
        same-rows   : rows os ≡ rows (shows Q (pages rs) (start h))
        same-end    : last-status cut os ≡ last-status cut (shows Q (pages rs) (start h))
        same-place  : last-number 0 os ≡ last-number 0 (shows Q (pages rs) (start h))
    open Alike

    -- What a reopening shows after `rs`, for any lines before it
    module Again (h h′ : Keeping) (rs rs′ : List Request) (os : List (Shown Answer)) (a : Alike h rs os) (limit : Nat) (ws : List Nat) where
      r : Running Q q
      r = after Q (pages rs) (start h)
      T : Nat
      T = last-number 0 (shows Q (pages rs) (start h))
      text : List Symbol
      text = save (owner-of Q q) first T
      is-text : text-of Q r ≡ just text
      is-text = ready-text T r (still-ready rs h 0 _)
      real : Real Q r
      real = real-after Q (pages rs) (start h) (real-start Q q first h)

      module _ (s : within limit text ≡ true) (enough : last-number 0 os ≤ sum ws) where
        n = number-in Q (goes-on Q r real limit text is-text s)
        n≤ : n ≤ sum ws
        n≤ = subst (_≤ sum ws) (trans (same-place a) (sym (its-number r T (still-ready rs h 0 _) real limit text is-text s))) enough
        cs : List (Shown Answer)
        cs = countdown left-or-there ws n
        on : Told Q
        on = run-on Q (pages rs′) r
        more = shows Q (pages rs′) r
        is-told : went-on h′ limit text ws rs′ ≡ told (lines-then Q cs on)
        is-told = resumed Q r real limit text is-text s h′ ws (pages rs′) n≤
        its-lines : lines-in (went-on h′ limit text ws rs′) ≡ cs ++ more
        its-lines = trans (cong lines-in is-told) (trans (told-lines Q cs on) (cong (cs ++_) (run-lines Q (pages rs′) r)))
        its-end : text-in (went-on h′ limit text ws rs′) ≡ text-of Q (after Q (pages (rs ++ rs′)) (start h))
        its-end = trans (cong text-in is-told) (trans (told-end Q cs on) (trans (run-end Q (pages rs′) r)
          (cong (text-of Q) (trans (sym (after-over Q (pages rs) (pages rs′) (start h))) (cong (λ es → after Q es (start h)) (sym (pages-over rs rs′)))))))
        whole-lines : shows Q (pages (rs ++ rs′)) (start h) ≡ shows Q (pages rs) (start h) ++ more
        whole-lines = trans (cong (λ es → shows Q es (start h)) (pages-over rs rs′)) (shows-over Q (pages rs) (pages rs′) (start h))
        quiet = silent-calls {Answer} ws n

        alike : Alike h (rs ++ rs′) (os ++ lines-in (went-on h′ limit text ws rs′))
        alike = record
          { same-rows = trans (rows-over os _) (trans (cong (rows os ++_) (trans (cong rows its-lines) (trans (rows-over cs more) (cong (_++ rows more) (no-rows quiet)))))
              (trans (cong (_++ rows more) (same-rows a)) (sym (trans (cong rows whole-lines) (rows-over (shows Q (pages rs) (start h)) more)))))
          ; same-end = trans (status-over cut os _) (trans (cong (last-status (last-status cut os)) its-lines) (trans (status-over _ cs more) (trans (cong (λ w → last-status w more) (same-status quiet _))
              (trans (cong (λ w → last-status w more) (same-end a)) (sym (trans (cong (last-status cut) whole-lines) (status-over cut (shows Q (pages rs) (start h)) more)))))))
          ; same-place = trans (number-over 0 os _) (trans (cong (last-number (last-number 0 os)) its-lines) (trans (number-over _ cs more) (trans (cong (λ T → last-number T more) (same-number quiet _))
              (trans (cong (λ T → last-number T more) (same-place a)) (sym (trans (cong (last-number 0) whole-lines) (number-over 0 (shows Q (pages rs) (start h)) more)))))))
          }

    just-one : {a b : List Symbol} → just a ≡ just b → a ≡ b
    just-one {a} e = cong (λ { (just t) → t ; nothing → a }) e

    text-after : (h : Keeping) (rs : List Request) → text-of Q (after Q (pages rs) (start h)) ≡ just (save (owner-of Q q) first (last-number 0 (shows Q (pages rs) (start h))))
    text-after h rs = ready-text _ _ (still-ready rs h 0 _)

    known : {rs : List Request} {os : List (Shown Answer)} {text : List Symbol} → Kept rs os text
          → Σ Keeping λ h → Alike h rs os × (text ≡ save (owner-of Q q) first (last-number 0 (shows Q (pages rs) (start h))))
    known (begun h rs e) = h , (record { same-rows = cong rows its ; same-end = cong (last-status cut) its ; same-place = cong (last-number 0) its }
                              , just-one (trans (sym e) (trans (run-end Q (pages rs) (start h)) (text-after h rs))))
      where
      its : lines-in (began h rs) ≡ shows Q (pages rs) (start h)
      its = run-lines Q (pages rs) (start h)
    known (and-again {rs} {os} {text} k h′ limit ws rs′ {text′} s p e) = by (known k)
      where
      by : (Σ Keeping λ h → Alike h rs os × (text ≡ save (owner-of Q q) first (last-number 0 (shows Q (pages rs) (start h)))))
         → Σ Keeping λ h → Alike h (rs ++ rs′) (os ++ lines-in (went-on h′ limit text ws rs′)) × (text′ ≡ save (owner-of Q q) first (last-number 0 (shows Q (pages (rs ++ rs′)) (start h))))
      by (h , (a , i)) = h , (subst (λ t → Alike h (rs ++ rs′) (os ++ lines-in (went-on h′ limit t ws rs′))) (sym i) (alike s′ p)
                            , just-one (trans (sym e) (trans (cong (λ t → text-in (went-on h′ limit t ws rs′)) i) (trans (its-end s′ p) (text-after h (rs ++ rs′))))))
        where
        open Again h h′ rs rs′ os a limit ws
        s′ : within limit (save (owner-of Q q) first (last-number 0 (shows Q (pages rs) (start h)))) ≡ true
        s′ = subst (λ t → within limit t ≡ true) i s

    -- The number of a search on the list, so for both stores one
    number-is : (h : Keeping) (rs : List Request) → last-number 0 (shows Q (pages rs) (start h)) ≡ last-number 0 (expected (pages rs) 0 0 (by-rounds first (tree q)))
    number-is h rs = cong (last-number 0) (as-read tree first q h 0 tt (pages rs))

  ----------------------------------------------------------------------

  module _ {rs : List Request} {os : List (Shown Answer)} {text : List Symbol} (k : Kept rs os text) where

    as-one : (rows os ≡ answers (whole Q q first rs)) × (last-status cut os ≡ status (whole Q q first rs))
    as-one = by (known k)
      where
      by : (Σ Keeping λ h → Alike h rs os × (text ≡ save (owner-of Q q) first (last-number 0 (shows Q (pages rs) (start h))))) → (rows os ≡ answers (whole Q q first rs)) × (last-status cut os ≡ status (whole Q q first rs))
      by (h , (a , _)) = trans (trans (same-rows a) (cong rows (sym its))) (fst at-once) , trans (trans (same-end a) (cong (last-status cut) (sym its))) (snd at-once)
        where
        at-once = in-one Q q first h rs
        its = run-lines Q (pages rs) (start h)

    its-text : text ≡ save (owner-of Q q) first (last-number 0 os)
    its-text = by (known k)
      where
      by : (Σ Keeping λ h → Alike h rs os × (text ≡ save (owner-of Q q) first (last-number 0 (shows Q (pages rs) (start h))))) → text ≡ save (owner-of Q q) first (last-number 0 os)
      by (h , (a , i)) = trans i (cong (save (owner-of Q q) first) (sym (same-place a)))

    the-number : last-number 0 os ≡ last-number 0 (expected (pages rs) 0 0 (by-rounds first (tree q)))
    the-number = by (known k)
      where
      by : (Σ Keeping λ h → Alike h rs os × (text ≡ save (owner-of Q q) first (last-number 0 (shows Q (pages rs) (start h))))) → last-number 0 os ≡ last-number 0 (expected (pages rs) 0 0 (by-rounds first (tree q)))
      by (h , (a , _)) = trans (same-place a) (number-is h rs)

    -- With enough calls, a reopening goes on and gives a text.
    goes-on-so : (h′ : Keeping) (limit : Nat) (ws : List Nat) (rs′ : List Request) → within limit text ≡ true → last-number 0 os ≤ sum ws
               → Σ (List Symbol) λ text′ → text-in (went-on h′ limit text ws rs′) ≡ just text′
    goes-on-so h′ limit ws rs′ s p = by (known k)
      where
      by : (Σ Keeping λ h → Alike h rs os × (text ≡ save (owner-of Q q) first (last-number 0 (shows Q (pages rs) (start h))))) → Σ (List Symbol) λ text′ → text-in (went-on h′ limit text ws rs′) ≡ just text′
      by (h , (a , i)) = _ , trans (cong (λ t → text-in (went-on h′ limit t ws rs′)) i) (trans (its-end (subst (λ t → within limit t ≡ true) i s) p) (text-after h (rs ++ rs′)))
        where open Again h h′ rs rs′ os a limit ws

    nothing-lost : (n : Nat) → Exhausted (last-status cut os) → Exhausted (status (search n [] (tree q))) → (v : Answer) → v ∈ rows os ≅ v ∈ answers (search n [] (tree q))
    nothing-lost n x y v = subst (λ vs → v ∈ vs ≅ v ∈ answers (search n [] (tree q))) (sym (fst as-one)) (Two.nothing-lost Q q first rs n (subst Exhausted (snd as-one) x) y v)

  -- The same pages in all, stopped in two ways
  however-stopped : {rs : List Request} {os os′ : List (Shown Answer)} {text text′ : List Symbol} → Kept rs os text → Kept rs os′ text′
                  → (rows os ≡ rows os′) × ((last-status cut os ≡ last-status cut os′) × (text ≡ text′))
  however-stopped k k′ = trans (fst (as-one k)) (sym (fst (as-one k′))) , (trans (snd (as-one k)) (sym (snd (as-one k′)))
    , trans (its-text k) (trans (cong (save (owner-of Q q) first) (trans (the-number k) (sym (the-number k′)))) (sym (its-text k′))))

  -- So one more page, or anything else, is answered in the same way after both.
  next-alike : {rs : List Request} {os os′ : List (Shown Answer)} {text text′ : List Symbol} → Kept rs os text → Kept rs os′ text′
             → (h : Keeping) (limit : Nat) (es : List Event) → reply Q (go-on h limit as-stored q text es) ≡ reply Q (go-on h limit as-stored q text′ es)
  next-alike k k′ h limit es = cong (λ t → reply Q (go-on h limit as-stored q t es)) (snd (snd (however-stopped k k′)))

  -- A process that gets all pages at once
  never-stopped : (h : Keeping) {rs : List Request} {os : List (Shown Answer)} {text : List Symbol} → Kept rs os text → text-in (began h rs) ≡ just text
  never-stopped h {rs} k = trans in-text (cong just (sym (snd (snd (however-stopped k (begun h rs in-text))))))
    where
    in-text : text-in (began h rs) ≡ just _
    in-text = trans (run-end Q (pages rs) (start h)) (text-after h rs)
