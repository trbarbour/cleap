{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24P: the private copy against CA19F as it landed, for every offer, supply,
-- environment, budget and fuel. With the same keys what a user sees is equal: the answers,
-- what is told of the status, and the settled outcome. With the shorter list the answers
-- and the settled outcome are equal, and what is told is right, so the two never disagree.
module CA24P.Right where

open import Kics.Base
open import Kics.Bag using (trans; sym; cong; subst)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ; observePair)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Prune using (Told; not-known; Report; Skip; found; walked; skipped; fuel; decisions; subtree; tells) renaming (it-is to told-is)
import CA15E.Prune as Prune
open import CA15E.Sound using (Each)
open import CA18B.Hints using (size; key; hinted; items-tree; items)
open import CA18B.Justified using (items-justified)
open import CA19F.Program using (Point; keys-of)
open import CA19F.Package using (report-at)
import CA19F.Package as Landed
import CA19F.Right as F
open import CA20F.Judge using (Verdict; it-is; unknown; too-little-fuel; judge; ends; all-end; says)
import CA20F.Judge as J
import CA20F.Use as T
open import CA20F.Use using (Evidence; none; all-draws; the-sum's)
open import CA20F.Right using (items-front)
open import CA22L.Judge using (has-fuel; settle-once; judge-once)
open import CA22L.Level using (all-say)
import CA22L.Right as LR
open import CA22O.Search using (Made; made; kept-of)
open import CA22O.Use using (draw-keys; made-on)
open import CA22O.Right using (same-draw-keys; same-made)
open import CA23Q.Use using (told-late; settled-late; says-late; test-first)
import CA23Q.Right as Q
open import CA24P.Package

------------------------------------------------------------------------
-- 1. CA20F's judgement by the solver's own keys is CA15E's, without the reason.

module _ (ks : List ID) (k : Nat) where

  private
    Skips : Set
    Skips = List (Skip (size ks) (Nat × Nat))

  same-tests : (us : Skips) → all-end (just ks) us ≡ Prune.all-ample (size ks) (key ks) k us
  same-tests []       = refl
  same-tests (u ∷ us) = cong (ends (just ks) u &&_) (same-tests us)

  same-says : (R : Report (size ks) (Nat × Nat)) → forget (judge (just ks) R) ≡ Prune.status-known (size ks) (key ks) k R
  same-says R = trans (by (walked R) (all-end (just ks) (skipped R))) (cong (tells (walked R)) (same-tests (skipped R)))
    where
    by : (w : Status) (b : Bool) → forget (says {size ks} {Nat × Nat} w b too-little-fuel) ≡ tells w b
    by cut       b     = refl
    by exhausted true  = refl
    by exhausted false = refl

  same-settling : (us : Skips) → J.settle (just ks) us ≡ Prune.settle (size ks) (key ks) k us
  same-settling []       = refl
  same-settling (u ∷ us) = trans (cong (both (J.settle-one (ends (just ks) u) u)) (same-settling us))
    (cong (λ s → both s (Prune.settle (size ks) (key ks) k us)) (one (ends (just ks) u)))
    where
    one : (b : Bool) → J.settle-one b u ≡ Prune.settle-one (size ks) (key ks) k b u
    one true  = refl
    one false = refl

------------------------------------------------------------------------
-- 2. CA22L's rule for CA19F's report: one test answers for all skipped subtrees.

module _ (k m t : Nat) (P : Point) where

  private
    γ  = Point.numbers P
    ks = keys-of P
    us = items (Point.sum P)
    R  = report-at k m t P

  alike : Each (λ u → ends (just ks) u ≡ has-fuel (just ks) m) (skipped R)
  alike = all-say (size ks) (key ks) k ks (fst h) (has-fuel (just ks) m) m
    (hinted (Point.sum P) t γ (Point.after P) ks) (items-tree γ ks (ret tt) (just t) us)
    (items-front γ ks (observePair (Point.after P)) (just t) us) (items-justified γ ks (ret tt) (just t) us) (LR.items-drawn ks ks γ (just t) us (snd h)) refl
    where h = LR.counts k m t P all-draws

  told-same : told-late m (just ks) (kept-of R) ≡ (found R , judge (just ks) R)
  told-same = cong (found R ,_) (trans (Q.same-late (walked R) (skipped R) (has-fuel (just ks) m) too-little-fuel) (LR.same-judge (just ks) m R alike))

  settled-same : settled-late m (just ks) (kept-of R) ≡ Prune.finish (size ks) (key ks) k R
  settled-same = cong (λ s → outcome (found R) (both (walked R) s))
    (trans (Q.same-settle-late (skipped R) (has-fuel (just ks) m)) (trans (LR.same-settle (just ks) m (skipped R) alike) (same-settling ks k (skipped R))))

------------------------------------------------------------------------
-- 3. With the same keys the copy is CA19F's interface.

module _ (k m : Nat) where

  same-quick : (r : Route) (T : Tree (Nat × Nat)) → quick k m same-keys r T ≡ Landed.quick k m r T
  same-quick plain           T = refl
  same-quick (hints-for t P) T = trans (cong (λ ks → without-reason (told-late m (just ks) (made-on k m true ks t P))) (same-draw-keys true P))
    (trans (cong (λ M → without-reason (told-late m (just (keys-of P)) M)) (same-made k m true (keys-of P) t P))
    (trans (cong without-reason (told-same k m t P)) (cong (found (report-at k m t P) ,_) (same-says (keys-of P) k (report-at k m t P)))))

  same-whole : (r : Route) (T : Tree (Nat × Nat)) → whole k m same-keys r T ≡ Landed.whole k m r T
  same-whole plain           T = refl
  same-whole (hints-for t P) T = trans (cong (λ ks → settled-late m (just ks) (made-on k m true ks t P)) (same-draw-keys true P))
    (trans (cong (settled-late m (just (keys-of P))) (same-made k m true (keys-of P) t P)) (settled-same k m t P))

  private
    verdict-in : {n : Nat} → Bool → Made n (Nat × Nat) → Verdict
    verdict-in b (made _ w us) = says-late w us b too-little-fuel

    late : {n : Nat} {ks : List ID} (M : Made n (Nat × Nat)) → snd (told-late m (just ks) M) ≡ verdict-in (has-fuel (just ks) m) M
    late (made _ _ _) = refl

  -- The verdict alone. A test that holds before any search says that the search ends.
  same-alone : (r : Route) (T : Tree (Nat × Nat)) → F.Right (snd (quick k m same-keys r T)) (search m [] T) → J.Right (status-of k m (shorter all-draws) r T) (search m [] T)
             → status-of k m same-keys r T ≡ snd (explained k m same-keys r T)
  same-alone plain           T _ _ = refl
  same-alone (hints-for t P) T h g = by (has-fuel (just ks) m) refl
    where
    ks = draw-keys true P
    M  = made-on k m true ks t P
    ended : (b : Bool) → b ≡ true → J.Right (test-first k m both-indexes t P b) (search m [] T) → exhausted ≡ status (search m [] T)
    ended true  _ g = g
    ended false () _
    on : (b : Bool) → b ≡ true → (M : Made (size ks) (Nat × Nat)) → F.Right (forget (verdict-in b M)) (search m [] T) → exhausted ≡ status (search m [] T)
       → it-is exhausted ≡ verdict-in b M
    on true  _ (made xs cut       us)      h g = no (trans h (sym g))
      where
      no : {A : Set} → cut ≡ exhausted → A
      no ()
    on true  _ (made xs exhausted [])      h g = refl
    on true  _ (made xs exhausted (_ ∷ _)) h g = refl
    on false () M h g
    by : (b : Bool) → has-fuel (just ks) m ≡ b → status-by k m t P ks b ≡ snd (told-late m (just ks) M)
    by false _ = refl
    by true  e = trans (on (has-fuel (just ks) m) e M (subst (λ w → F.Right (forget w) (search m [] T)) (late M) h) (ended (has-fuel (just ks) m) e g)) (sym (late M))

  ----------------------------------------------------------------------
  -- 4. What a user of an offer sees

  module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

    private
      r = route o s γ
      tr = tree o s γ
      reference = search m [] tr

    -- The first form: the same type and the same value
    ask-quick-same : ask-quick k m same-keys o s γ ≡ Landed.ask-quick k m o s γ
    ask-quick-same = same-quick r tr

    ask-same : ask k m same-keys o s γ ≡ Landed.ask k m o s γ
    ask-same = same-whole r tr

    -- The second form: the same answers and the same outcome. What it says is CA20F's.
    answers-same : (v : Evidence) → fst (ask-quick k m (shorter v) o s γ) ≡ fst (Landed.ask-quick k m o s γ)
    answers-same v = trans (Q.answers-one k m both-indexes v o s γ) (sym (F.answers-right k m o s γ))

    outcome-same : (v : Evidence) → ask k m (shorter v) o s γ ≡ Landed.ask k m o s γ
    outcome-same v = trans (Q.outcome-one k m both-indexes v o s γ) (sym (F.outcome-right k m o s γ))

    explained-same : (v : Evidence) → ask-explained k m (shorter v) o s γ ≡ T.ask-quick k m v o s γ
    explained-same v = Q.same-ask k m both-indexes v o s γ

    -- For either form: the outcome is the search's, and what is told is right.
    ask-right : (c : Form) → ask k m c o s γ ≡ reference
    ask-right same-keys   = trans ask-same (F.outcome-right k m o s γ)
    ask-right (shorter v) = Q.outcome-one k m both-indexes v o s γ

    told-right : (c : Form) → F.Right (snd (ask-quick k m c o s γ)) reference
    told-right same-keys   = subst (λ w → F.Right w reference) (sym (cong snd ask-quick-same)) (F.told-right k m o s γ)
    told-right (shorter v) = by (snd (ask-explained k m (shorter v) o s γ)) (Q.verdict-one k m both-indexes v o s γ)
      where
      by : (w : Verdict) → J.Right w reference → F.Right (forget w) reference
      by (it-is _)   h = h
      by (unknown _) h = tt

    -- So the copy never contradicts CA19F, where both know the status.
    no-contradiction : (c : Form) (a b : Status) → snd (ask-quick k m c o s γ) ≡ told-is a → snd (Landed.ask-quick k m o s γ) ≡ told-is b → a ≡ b
    no-contradiction c a b p q = trans (subst (λ w → F.Right w reference) p (told-right c)) (sym (subst (λ w → F.Right w reference) q (F.told-right k m o s γ)))

    -- The verdict alone is the one that comes with the answers.
    status-same : (c : Form) → ask-status k m c o s γ ≡ snd (ask-explained k m c o s γ)
    status-same same-keys   = same-alone r tr (told-right same-keys) (Q.alone-right k m both-indexes all-draws o s γ)
    status-same (shorter v) = trans (Q.same-alone k m both-indexes v o s γ) (sym (cong snd (explained-same v)))
