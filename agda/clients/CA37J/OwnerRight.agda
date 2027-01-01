{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37J, the owner of a stored search is right after any commands, for any `Queries`:
--
--   `always-a-history`  the commands that gave a text are a history of CA36J, with the latest text
--                       and the last number. No premise about texts or calls is left to the user;
--   `whole-screen`      all lines that the user ever saw, also those of commands that failed, have
--                       the rows, the status and the number of one search that never stopped;
--   `refused-as-is`     a command that gives no text leaves the owner as it was;
--   `never-short`       with `as-needed`, and a limit that the text fits, there is always a text;
--   `starts`            and so there is at the beginning;
--   `older-refused`     another text than the latest one is noticed, also a valid one;
--   `number-in-text`    the number that the owner keeps is also in the text.
module CA37J.OwnerRight where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (cut; answers; status; _≤_)
open import CA11J.Rounds using (Request)
open import CA11J.RoundsStores using (Keeping; list)
open import CA22B.Text using (Symbol; same; same-text)
open import CA22M.Client using (Shown)
open import CA22M.Exact using (sum; calls)
open import CA35I.Whole using (pages; rows; last-status; last-number; lines-in; text-in; whole)
open import CA36J.Stops
open import CA36J.Failing using (too-few; not-taken)
open import CA37J.Owner
open import Saved.Header as Header using (First; as-stored; Owner; within; admit; admitted; save; Admitted)
open import Saved.HeaderRight using (own)
open import Saved.Opening using (Queries; owner-of)
open import Saved.OpeningRight using (refused-by)
open import Saved.Replies

private
  compared : (a b : Nat) → (a ≤ b) ⊎ (suc b ≤ a)
  compared zero    b       = inl tt
  compared (suc a) zero    = inr tt
  compared (suc a) (suc b) = compared a b

  long : (limit : Nat) (w : First) (o : Owner) (text : List Symbol) → within limit text ≡ false → admit limit w o text ≡ Header.refused Header.too-long
  long limit w o text e with within limit text
  ... | false = refl

  size : List Symbol → Nat
  size []       = 0
  size (_ ∷ cs) = suc (size cs)

  within-size : (cs : List Symbol) → within (size cs) cs ≡ true
  within-size []       = refl
  within-size (_ ∷ cs) = within-size cs

  itself-≤ : (n : Nat) → n ≤ sum (n ∷ [])
  itself-≤ zero    = tt
  itself-≤ (suc n) = itself-≤ n

module _ (Q : Queries) (q : Queries.Query Q) (first : Nat) where
  open Queries Q
  open Command

  starts : (h : Keeping) (rs : List Request) → Σ (List Symbol) λ text → text-in (began Q q first h rs) ≡ just text
  starts h rs = _ , never-stopped Q q first h (and-again at-the-start h (size zero-text) [] rs (within-size zero-text) tt (snd on))
    where
    zero-text = save (owner-of Q q) first 0
    at-the-start : Kept Q q first [] [] zero-text
    at-the-start = begun h [] refl
    on : Σ (List Symbol) λ t → text-in (went-on Q q first h (size zero-text) zero-text [] rs) ≡ just t
    on = goes-on-so Q q first at-the-start h (size zero-text) [] rs (within-size zero-text) tt

  -- What there is after some commands: the state, the requests and lines of the commands that gave
  -- a text, and all lines that the user saw
  record Log : Set where
    constructor log
    field
      held  : Held
      asked : List Request
      kept  : List (Shown Answer)
      seen  : List (Shown Answer)
  open Log

  nothing-done : Log
  nothing-done = log nothing-yet [] [] []

  add : Log → Command → Done Q → Log
  add l c o = by (gave Q q first o)
    module Add where
    by : Maybe (List Symbol) → Log
    by (just _) = log (held-after Q q first (held l) o) (asked l ++ wanted c) (kept l ++ shown-by Q q first o) (seen l ++ shown-by Q q first o)
    by nothing  = log (held-after Q q first (held l) o) (asked l) (kept l) (seen l ++ shown-by Q q first o)

  after-one : Log → Command → Log
  after-one l c = add l c (perform Q q first (held l) c)

  after-all : Log → List Command → Log
  after-all l []       = l
  after-all l (c ∷ cs) = after-all (after-one l c) cs

  -- The owner holds what CA36J's rules ask for
  Rightly : Held → List Request → List (Shown Answer) → Set
  Rightly nothing-yet      rs os = (rs ≡ []) × (os ≡ [])
  Rightly (holding text n) rs os = Kept Q q first rs os text × (n ≡ last-number 0 os)

  record Fine (l : Log) : Set where
    field
      rightly     : Rightly (held l) (asked l) (kept l)
      same-rows   : rows (seen l) ≡ rows (kept l)
      same-end    : last-status cut (seen l) ≡ last-status cut (kept l)
      same-place  : last-number 0 (seen l) ≡ last-number 0 (kept l)
  open Fine

  ----------------------------------------------------------------------
  -- One command to a held text

  data Went (text : List Symbol) (n : Nat) (rs : List Request) (os : List (Shown Answer)) (c : Command) (r : Reply Q) : Set where
    on    : (t : List Symbol) → text-in r ≡ just t → Kept Q q first (rs ++ wanted c) (os ++ lines-in r) t → Went text n rs os c r
    stays : text-in r ≡ nothing → Silent (lines-in r) → Went text n rs os c r

  went : {rs : List Request} {os : List (Shown Answer)} {text : List Symbol} {n : Nat} → Kept Q q first rs os text → n ≡ last-number 0 os
       → (c : Command) → Went text n rs os c (went-on Q q first (store c) (limit c) text (allowed (allowance c) n) (wanted c))
  went {os = os} {text} {n} k i c = by (within (limit c) text) refl
    where
    ws = allowed (allowance c) n
    r  = went-on Q q first (store c) (limit c) text ws (wanted c)
    enough : within (limit c) text ≡ true → (last-number 0 os ≤ sum ws) ⊎ (suc (sum ws) ≤ last-number 0 os) → Went text n _ os c r
    enough s (inl p) = let t , g = goes-on-so Q q first k (store c) (limit c) ws (wanted c) s p in on t g (and-again k (store c) (limit c) ws (wanted c) s p g)
    enough s (inr p) = let quiet , none = too-few Q q first k (store c) (limit c) ws (wanted c) s p in stays none quiet
    by : (b : Bool) → within (limit c) text ≡ b → Went text n _ os c r
    by true  s = enough s (compared (last-number 0 os) (sum ws))
    by false s = stays (cong text-in is-refused) (subst Silent (sym (cong lines-in is-refused)) silent-none)
      where
      is-refused : r ≡ refused Header.too-long
      is-refused = not-taken Q q first (store c) (limit c) text ws (wanted c) Header.too-long (refused-by Q (limit c) as-stored q (store c) text Header.too-long (long (limit c) as-stored (owner-of Q q) text s))

  ----------------------------------------------------------------------

  private
    over-rows : (os os′ new : List (Shown Answer)) → rows os ≡ rows os′ → rows (os ++ new) ≡ rows (os′ ++ new)
    over-rows os os′ new e = trans (rows-over os new) (trans (cong (_++ rows new) e) (sym (rows-over os′ new)))
    over-end : (os os′ new : List (Shown Answer)) → last-status cut os ≡ last-status cut os′ → last-status cut (os ++ new) ≡ last-status cut (os′ ++ new)
    over-end os os′ new e = trans (status-over cut os new) (trans (cong (λ w → last-status w new) e) (sym (status-over cut os′ new)))
    over-place : (os os′ new : List (Shown Answer)) → last-number 0 os ≡ last-number 0 os′ → last-number 0 (os ++ new) ≡ last-number 0 (os′ ++ new)
    over-place os os′ new e = trans (number-over 0 os new) (trans (cong (λ T → last-number T new) e) (sym (number-over 0 os′ new)))

    and-none : {A : Set} (xs : List A) → xs ++ [] ≡ xs
    and-none []       = refl
    and-none (x ∷ xs) = cong (x ∷_) (and-none xs)

    quiet-too : {l : Log} {new : List (Shown Answer)} → Fine l → Silent new → Fine (log (held l) (asked l) (kept l) (seen l ++ new))
    quiet-too {l} {new} f s = record { rightly = rightly f
      ; same-rows = trans (rows-over (seen l) new) (trans (cong (rows (seen l) ++_) (Silent.no-rows s)) (trans (and-none _) (same-rows f)))
      ; same-end = trans (status-over cut (seen l) new) (trans (Silent.same-status s _) (same-end f))
      ; same-place = trans (number-over 0 (seen l) new) (trans (Silent.same-number s _) (same-place f)) }

    longer : {l : Log} {rs′ : List Request} {new : List (Shown Answer)} (held′ : Held) → Fine l → Rightly held′ (asked l ++ rs′) (kept l ++ new) → Fine (log held′ (asked l ++ rs′) (kept l ++ new) (seen l ++ new))
    longer {l} {new = new} held′ f r = record { rightly = r ; same-rows = over-rows (seen l) (kept l) new (same-rows f) ; same-end = over-end (seen l) (kept l) new (same-end f) ; same-place = over-place (seen l) (kept l) new (same-place f) }

    -- After a reply, by whether it gave a text
    with-text : (l : Log) (c : Command) (r : Reply Q) (t : List Symbol) → Fine l → text-in r ≡ just t
              → Rightly (Next.by Q q first (held l) r (held l) (just t)) (asked l ++ wanted c) (kept l ++ lines-in r) → Fine (add l c (keeping Q q first (held l) r))
    with-text l c r t f e k = subst (λ m → Fine (Add.by l c (keeping Q q first (held l) r) m)) (sym e)
      (longer _ f (subst (λ m → Rightly (Next.by Q q first (held l) r (held l) m) (asked l ++ wanted c) (kept l ++ lines-in r)) (sym e) k))

    without-text : (l : Log) (c : Command) (r : Reply Q) → Fine l → text-in r ≡ nothing → Silent (lines-in r) → Fine (add l c (keeping Q q first (held l) r))
    without-text l c r f e s = subst (λ m → Fine (Add.by l c (keeping Q q first (held l) r) m)) (sym e)
      (subst (λ m → Fine (log (Next.by Q q first (held l) r (held l) m) (asked l) (kept l) (seen l ++ lines-in r))) (sym e) (quiet-too f s))

    by-outcome : (h : Held) (rs : List Request) (os ss : List (Shown Answer)) (c : Command) → Fine (log h rs os ss) → Fine (after-one (log h rs os ss) c)
    by-outcome nothing-yet rs os ss (command h limit a (just t) rs′) f = quiet-too f silent-none
    by-outcome nothing-yet rs os ss c@(command h limit a nothing rs′) f =
      let t , e = starts h rs′ in with-text (log nothing-yet rs os ss) c (began Q q first h rs′) t f e (new-history t e (rightly f))
      where
      r = began Q q first h rs′
      new-history : (t : List Symbol) → text-in r ≡ just t → (rs ≡ []) × (os ≡ []) → Kept Q q first (rs ++ rs′) (os ++ lines-in r) t × (last-number 0 (lines-in r) ≡ last-number 0 (os ++ lines-in r))
      new-history t e (refl , refl) = begun h rs′ e , refl
    by-outcome (holding text n) rs os ss c f = latest-or (is-latest Q q first (believed c) text)
      where
      l = log (holding text n) rs os ss
      r = went-on Q q first (store c) (limit c) text (allowed (allowance c) n) (wanted c)
      by : Went text n rs os c r → Fine (add l c (keeping Q q first (holding text n) r))
      by (on t e k)  = with-text l c r t f e (k , trans (cong (λ T → last-number T (lines-in r)) (snd (rightly f))) (sym (number-over 0 os (lines-in r))))
      by (stays e s) = without-text l c r f e s
      latest-or : (b : Bool) → Fine (add l c (if-latest Q q first b (holding text n) r))
      latest-or true  = by (went (fst (rightly f)) (snd (rightly f)) c)
      latest-or false = quiet-too f silent-none

  fine : (cs : List Command) → Fine (after-all nothing-done cs)
  fine cs = from nothing-done cs record { rightly = refl , refl ; same-rows = refl ; same-end = refl ; same-place = refl }
    where
    from : (l : Log) (cs : List Command) → Fine l → Fine (after-all l cs)
    from l []       f = f
    from l (c ∷ cs) f = from (after-one l c) cs (by-outcome (held l) (asked l) (kept l) (seen l) c f)

  ----------------------------------------------------------------------
  -- What a user gets, after any commands

  module _ (cs : List Command) where
    private l = after-all nothing-done cs

    always-a-history : {text : List Symbol} {n : Nat} → held l ≡ holding text n → Kept Q q first (asked l) (kept l) text × (n ≡ last-number 0 (kept l))
    always-a-history e = subst (λ h → Rightly h (asked l) (kept l)) e (rightly (fine cs))

    whole-screen : (rows (seen l) ≡ answers (whole Q q first (asked l))) × (last-status cut (seen l) ≡ status (whole Q q first (asked l)))
    whole-screen = trans (same-rows f) (fst (as-kept (held l) (rightly f))) , trans (same-end f) (snd (as-kept (held l) (rightly f)))
      where
      f = fine cs
      none : (rows {Answer} [] ≡ answers (whole Q q first [])) × (last-status {Answer} cut [] ≡ status (whole Q q first []))
      none = as-one Q q first (begun list [] refl)
      as-kept : (h : Held) → Rightly h (asked l) (kept l) → (rows (kept l) ≡ answers (whole Q q first (asked l))) × (last-status cut (kept l) ≡ status (whole Q q first (asked l)))
      as-kept (holding text n) (k , _) = as-one Q q first k
      as-kept nothing-yet      (i , j) = trans (cong rows j) (trans (fst none) (cong (λ rs → answers (whole Q q first rs)) (sym i)))
                                       , trans (cong (last-status cut) j) (trans (snd none) (cong (λ rs → status (whole Q q first rs)) (sym i)))

    never-short : {text : List Symbol} {n : Nat} → held l ≡ holding text n → (h : Keeping) (limit : Nat) (rs : List Request) → within limit text ≡ true
                → Σ (List Symbol) λ t → gave Q q first (perform Q q first (held l) (command h limit as-needed nothing rs)) ≡ just t
    never-short {text} {n} e h limit rs s =
      let k , i = always-a-history e ; t , g = goes-on-so Q q first k h limit (n ∷ []) rs s (subst (_≤ sum (n ∷ [])) i (itself-≤ n))
      in t , trans (cong (λ h′ → gave Q q first (perform Q q first h′ (command h limit as-needed nothing rs))) e) g

    -- The number is in the text too, so the text alone would do.
    number-in-text : {text : List Symbol} {n : Nat} → held l ≡ holding text n → (limit : Nat) → within limit text ≡ true → admit limit as-stored (owner-of Q q) text ≡ admitted first n
    number-in-text {text} {n} e limit s =
      let k , i = always-a-history e ; j = trans (its-text Q q first k) (cong (save (owner-of Q q) first) (sym i))
      in trans (cong (admit limit as-stored (owner-of Q q)) j) (own limit as-stored (owner-of Q q) first n (subst (λ t → within limit t ≡ true) j s))

  -- For any state
  refused-as-is : (h : Held) (c : Command) → gave Q q first (perform Q q first h c) ≡ nothing → held-after Q q first h (perform Q q first h c) ≡ h
  refused-as-is nothing-yet      (command h limit a (just t) rs) e = refl
  refused-as-is nothing-yet      (command h limit a nothing rs)  e = cong (Next.by Q q first nothing-yet (began Q q first h rs) nothing-yet) e
  refused-as-is (holding text n) c e = by (is-latest Q q first (believed c) text) e
    where
    r = went-on Q q first (store c) (limit c) text (allowed (allowance c) n) (wanted c)
    by : (b : Bool) → gave Q q first (if-latest Q q first b (holding text n) r) ≡ nothing → held-after Q q first (holding text n) (if-latest Q q first b (holding text n) r) ≡ holding text n
    by true  e = cong (Next.by Q q first (holding text n) r (holding text n)) e
    by false e = refl

  older-refused : (older text : List Symbol) (n : Nat) (h : Keeping) (limit : Nat) (a : Allowance) (rs : List Request) → (older ≡ text → ⊥)
                → perform Q q first (holding text n) (command h limit a (just older) rs) ≡ not-latest
  older-refused older text n h limit a rs d = by (same older text) refl
    where
    by : (b : Bool) → same older text ≡ b → if-latest Q q first b (holding text n) _ ≡ not-latest
    by true  s = ⊥-elim (d (same-text older text s))
    by false _ = refl
