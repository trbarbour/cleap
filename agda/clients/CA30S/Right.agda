{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30S, what holds of both together, for every client of Saved.Opening, every caller, all limits,
-- both ways without credit, and every way of writing.
--
--   `as-scanned`   each command is served as at CA30M's desk, which scans all open searches, and
--                  afterwards both sums agree with a scan, also if a page wasn't sent and the search
--                  has to be replayed;
--   `same-lines`   so all lines are those of CA30M's desk, with all that is charged;
--   `books-right`  after every command and every last frame the sums are those of a scan;
--   `limits`       what is sent fits, all work is within its limits, and every open search has its last
--                  frame. This is CA30M's theorem, about these lines.
module CA30S.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Agda.Builtin.Nat using (_<_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request)
open import CA11J.RoundsStores using () renaming (Keeping to Store)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (Standing; replaying; ready; work; page; move-to) renaming (refused to is-refused)
open import CA25I.Desk using (Held; held; Command; open-text; tell; text-of; close)
import CA26Q.Desk as D
import CA26Q.Right as R
open D using (reserving)
open import CA27Q.Shared as S using (seen_replaying_adding_reading_leaving_; _with-pages_)
import CA27Q.Right as SR
open import Saved.Opening using (Queries)
import CA29K.Right as KR
open import CA29K.Room as Room using (Shows; Line; Caller; done; ask; table-of; _with-room_)
open import CA30L.Kept using (Sums; owing; at-once; Desk; _with-room_owing_and_)
import CA30L.Kept as L
import CA30L.Right as LR
open import CA30M.Returning using (When-short; keep-it; refuse-it; Way-back; comes-to; not-paid; no-page)
import CA30M.Right as MR
open import CA30S.Joined

private
  at-once-is : (w : Sums) → at-once w ≡ w
  at-once-is (owing zero    zero)    = refl
  at-once-is (owing zero    (suc _)) = refl
  at-once-is (owing (suc _) zero)    = refl
  at-once-is (owing (suc _) (suc _)) = refl

  frames-in asides-in : Sums → Nat
  frames-in (owing f _) = f
  asides-in (owing _ a) = a

module _ (Q : Queries) (σ : When-short) (wire : S.Seen Q → List Symbol) (notice full : List Symbol) where
  open Queries Q
  open Joined Q σ wire notice full
  private
    module Shared = S.Serving Q reserving
    module One = L.Keeping Q wire notice full

  -- CA30L's, for these words.
  scan     = LR.scan Q wire notice full
  forget   = LR.forget Q wire notice full
  forgets  = LR.forgets Q wire notice full
  Agrees   = LR.Agrees Q wire notice full
  All-agree = LR.All-agree Q wire notice full
  rests    = LR.rests Q wire notice full

  --------------------------------------------------------------------
  -- One command

  private
    -- The desk to come back to is the one after a move of that search.
    Back : Nat → S.Desk Q → Way-back Q → Set
    Back n d (comes-to d′)  = Σ Store λ h → d′ ≡ SR.next Q (Shared.serve-one (tell n (move-to h)) d)
    Back n d (not-paid _ _) = ⊤
    Back n d no-page        = ⊤

    sets : (n : Nat) (d : S.Desk Q) (h : Store) (s : S.Served Q) → s ≡ Shared.serve-one (tell n (move-to h)) d → Back n d (Pages.set-aside s)
    sets n d h (seen _ replaying _ adding _ reading _ leaving (D.desk _ _ _ _ _ with-pages _)) e = h , cong (SR.next Q) e

    backs : (n : Nat) (d : S.Desk Q) → Back n d (Pages.way-back n d)
    backs n d@(D.desk C _ _ _ hs with-pages _) with D.at Q n hs
    ... | nothing                               = tt
    ... | just (held _ _ _ (replaying _ _ _))   = tt
    ... | just (held _ _ _ is-refused)          = tt
    ... | just (held _ _ T (ready h _)) with C < T
    ...   | true  = tt
    ...   | false = sets n d h _ refl

    -- Whatever desk there is to come back to, if its sums are right.
    settles : (d₀ : S.Desk Q) (R : Nat) (s : S.Served Q) (short : Bool) → let w = scan (table-of Q (SR.next Q s)) ; old = as-before d₀ (scan (table-of Q d₀)) in
              (forgets (settle short old R s w) ≡ Scan.settle short (just d₀) R s) × All-agree (settle short old R s w)
    settles d₀                              R (seen o replaying n adding a reading i leaving d) false = refl , refl
    settles (D.desk _ _ _ _ _ with-pages _) R (seen o replaying n adding a reading i leaving d) true  = refl , refl

    judges : (d₀ : S.Desk Q) (R : Nat) (s : S.Served Q) (w back : Sums) → w ≡ scan (table-of Q (SR.next Q s)) → back ≡ scan (table-of Q d₀)
           → (forgets (judged (as-before d₀ back) R s w) ≡ Scan.taken (just d₀) R s) × All-agree (judged (as-before d₀ back) R s w)
    judges d₀ R s@(seen o replaying _ adding _ reading _ leaving d) _ _ refl refl = settles d₀ R s (R < length (wire o) + Scan.owed (table-of Q d))

    takes : (n : Nat) (r : Request) (d d₀ : S.Desk Q) (R : Nat) (s : S.Served Q) (rest back : Sums) → after-it (tell n (page r)) (SR.sight Q s) (table-of Q (SR.next Q s)) rest ≡ scan (table-of Q (SR.next Q s)) → back ≡ scan (table-of Q d₀)
          → (forgets (taken (tell n (page r)) (as-before d₀ back) R rest s) ≡ Scan.taken (just d₀) R s) × All-agree (taken (tell n (page r)) (as-before d₀ back) R rest s)
    takes n r d d₀ R s@(seen o replaying _ adding _ reading _ leaving _) rest back e f = judges d₀ R s _ back (trans (at-once-is _) e) f

    without : Command Q → S.Desk Q → Sums
    without c d = before-it c (table-of Q d) (scan (table-of Q d))

    -- What isn't new is CA30L's.
    begun-right : (c : Command Q) (d : S.Desk Q) (R : Nat) → (R < length notice + Scan.owed (table-of Q d)) ≡ false
                → (forgets (begun c d R (scan (table-of Q d)) (at-once (without c d))) ≡ Scan.unless false c d R) × All-agree (begun c d R (scan (table-of Q d)) (at-once (without c d)))
    begun-right c d R e = subst (λ b → (forgets (One.unless b c d R w) ≡ Scan.unless b c d R) × All-agree (One.unless b c d R w)) e (LR.as-scanned Q wire notice full c (d with-room R owing Scan.owed (table-of Q d) and R.aside Q (table-of Q d)) refl)
      where
      w = scan (table-of Q d)

    returning-right : (n : Nat) (r : Request) (d d′ : S.Desk Q) (R : Nat) (h : Store) → d′ ≡ SR.next Q (Shared.serve-one (tell n (move-to h)) d) → (rest back : Sums) → rest ≡ without (tell n (page r)) d → back ≡ more n (D.at Q n (table-of Q d′)) (without (tell n (page r)) d)
                    → (forgets (returning n r d R rest back d′) ≡ Scan.taken (just d′) R (Shared.serve-one (tell n (page r)) d)) × All-agree (returning n r d R rest back d′)
    returning-right n r d d′ R h i rest@(owing _ _) back@(owing _ _) e f = takes n r d d′ R (Shared.serve-one (tell n (page r)) d) rest back
      (trans (cong (after-it (tell n (page r)) (SR.sight Q s) (table-of Q (SR.next Q s))) e) (stepped s (LR.step-right Q wire notice full (tell n (page r)) d)))
      (trans f (trans (cong (λ d′ → more n (D.at Q n (table-of Q d′)) (without (tell n (page r)) d)) i) (trans (moved m (LR.step-right Q wire notice full (tell n (move-to h)) d)) (cong (λ d′ → scan (table-of Q d′)) (sym i)))))
      where
      s = Shared.serve-one (tell n (page r)) d
      m = Shared.serve-one (tell n (move-to h)) d
      stepped : (s : S.Served Q) → LR.Kept-right Q wire notice full (tell n (page r)) d s → after-it (tell n (page r)) (SR.sight Q s) (table-of Q (SR.next Q s)) (without (tell n (page r)) d) ≡ scan (table-of Q (SR.next Q s))
      stepped (seen _ replaying _ adding _ reading _ leaving _) e = e
      moved : (s : S.Served Q) → LR.Kept-right Q wire notice full (tell n (move-to h)) d s → more n (D.at Q n (table-of Q (SR.next Q s))) (without (tell n (page r)) d) ≡ scan (table-of Q (SR.next Q s))
      moved (seen _ replaying _ adding _ reading _ leaving _) e = e

    page-right : (n : Nat) (r : Request) (d : S.Desk Q) (R : Nat) → (R < length notice + Scan.owed (table-of Q d)) ≡ false → (b : Way-back Q) → Back n d b → (σ : When-short)
               → let w = scan (table-of Q d) ; t = page-with b σ n r d R w (at-once (without (tell n (page r)) d)) in (forgets t ≡ Pages.page-with b σ n r d R) × All-agree t
    page-right n r d R e (comes-to d′) (h , i) σ = returning-right n r d d′ R h i _ _ (at-once-is _) (trans (at-once-is _) (cong (more n (D.at Q n (table-of Q d′))) (at-once-is _)))
    page-right n r d R e no-page       _ σ         = begun-right (tell n (page r)) d R e
    page-right n r d R e (not-paid T C) _ keep-it   = begun-right (tell n (page r)) d R e
    page-right n r d R e (not-paid T C) _ refuse-it = judges d R (Pages.declined T C d) _ _ refl refl

  as-scanned : (c : Command Q) (d : Desk Q) → Agrees d → (forgets (serve-one c d) ≡ Pages.serve-one c (forget d)) × All-agree (serve-one c d)
  as-scanned c (d with-room R owing _ and _) e = agreed (cong frames-in e) (cong asides-in e)
    where
    w = scan (table-of Q d)
    by : (short : Bool) → (R < length notice + Scan.owed (table-of Q d)) ≡ short → (c : Command Q) → (forgets (unless short c d R w) ≡ Pages.unless′ short c d R) × All-agree (unless short c d R w)
    by true  i c                       = refl , tt
    by false i (tell n (page r))       = page-right n r d R i (Pages.way-back n d) (backs n d) σ
    by false i c@(tell _ (work _))     = begun-right c d R i
    by false i c@(tell _ (move-to _))  = begun-right c d R i
    by false i c@(open-text _ _ _ _ _) = begun-right c d R i
    by false i c@(text-of _)           = begun-right c d R i
    by false i c@(close _)             = begun-right c d R i
    agreed : {f a : Nat} → f ≡ Scan.owed (table-of Q d) → a ≡ R.aside Q (table-of Q d) → let t = serve-one c (d with-room R owing f and a) in (forgets t ≡ Pages.serve-one c (d with-room R)) × All-agree t
    agreed refl refl = by (R < length notice + Scan.owed (table-of Q d)) refl c

  --------------------------------------------------------------------
  -- All commands

  same-serve : (m : Nat) (k : Caller Q) (d : Desk Q) → Agrees d → serve m k d ≡ Pages.serve m k (forget d)
  same-serve m       done      d e = by m
    where
    by : (m : Nat) → serve m done d ≡ Pages.serve m done (forget d)
    by zero    = refl
    by (suc m) = refl
  same-serve zero    (ask _ _) (d with-room _ owing _ and _) e = refl
  same-serve (suc m) (ask c k) d e = trans (on (serve-one c d) (snd (as-scanned c d e))) (cong (Pages.serve-then m k) (fst (as-scanned c d e)))
    where
    on : (t : Served) → All-agree t → serve-then m k t ≡ Pages.serve-then m k (forgets t)
    on (shut _)                           _ = refl
    on (o again _ new _ reading _ then d) e = cong (_ ∷_) (same-serve m (k o) d e)

  same-lines : (m C P R I S : Nat) (k : Caller Q) → all-lines m k (start C P R I S) ≡ Pages.all-lines m k (Pages.start C P R I S)
  same-lines m C P R I S k with R < Scan.for-end
  ... | true  = refl
  ... | false = same-serve m k _ refl

  limits : (m C P R I S : Nat) (k : Caller Q) → KR.Limits Q wire notice full m C P R I S (all-lines m k (start C P R I S))
  limits m C P R I S k = subst (KR.Limits Q wire notice full m C P R I S) (sym (same-lines m C P R I S k)) (MR.limits Q σ wire notice full m C P R I S k)

  --------------------------------------------------------------------
  -- The sums after every command and after every last frame

  scans      : (commands : Nat) → Caller Q → Room.Desk Q → List Sums
  scans-then : (commands : Nat) → (Shows Q → Caller Q) → Room.Desk Q → Scan.Served → List Sums
  scans m       done      d                    = []
  scans zero    (ask _ _) (d with-room _)      = rests (table-of Q d)
  scans (suc m) (ask c k) d                    = scans-then m k d (Pages.serve-one c d)
  scans-then m k (d with-room _) (Scan.shut _) = rests (table-of Q d)
  scans-then m k _ (Scan._again_new_reading_then_ o _ _ _ (d with-room R)) = scan (table-of Q d) ∷ scans m (k o) (d with-room R)

  private
    ends : (c : Command Q) (k : Shows Q → Caller Q) (d : Desk Q) → Agrees d → at-end d ≡ scans 0 (ask c k) (forget d)
    ends c k d@(_ with-room _ owing _ and _) e = LR.books-right Q wire notice full 0 (ask c k) d e

  books-right : (m : Nat) (k : Caller Q) (d : Desk Q) → Agrees d → books m k d ≡ scans m k (forget d)
  books-right m       done      d e = by m
    where
    by : (m : Nat) → books m done d ≡ scans m done (forget d)
    by zero    = refl
    by (suc m) = refl
  books-right zero    (ask c k) d e = ends c k d e
  books-right (suc m) (ask c k) d₀@(d with-room R owing _ and _) e₀ = trans (on (serve-one c d₀) (snd (as-scanned c d₀ e₀))) (cong (scans-then m k (d with-room R)) (fst (as-scanned c d₀ e₀)))
    where
    on : (t : Served) → All-agree t → books-then m k d₀ t ≡ scans-then m k (d with-room R) (forgets t)
    on (shut _)                                                         _ = ends c k d₀ e₀
    on (o again _ new _ reading _ then (d′ with-room R′ owing f and s)) e = trans (cong (_∷ books m (k o) (d′ with-room R′ owing f and s)) e) (cong (_ ∷_) (books-right m (k o) _ e))
