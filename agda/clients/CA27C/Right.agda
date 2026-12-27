{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27C, the theorems. With one list of keys, a larger solver budget never knows a
-- status that a smaller one leaves unknown. So a combined reply says what the smaller
-- budget says, and only the work can be different.
module CA27C.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Prune using (Report; Skip; Told; not-known; walked; skipped; visits; tells; all-ample; status-known) renaming (it-is to told-is)
open import CA18B.Hints using (size; key; hinted)
open import CA19F.Client using (Offer; Route; hints-for; plain; route; tree; report-at)
import CA19F.Client as Client
import CA19F.ClientRight as ClientRight
import CA19F.Package as Package
open import CA19F.Program using (Point; keys-of)
open import CA20F.Judge using (Verdict; it-is; unknown; Why; why; Priced; judge)
open import CA20F.Support using (support)
open import CA20F.Use using (Evidence; none; all-draws; the-sum's; priced; report-on; report-with)
import CA20F.Use as Short
open import CA22L.Judge using (has-fuel; judge-once; says-once)
open import CA22L.Right using (same-judge; all-alike; counts)
open import CA24P.Package using (forget)
import CA24P.Right as Copy
open import CA27C.Ahead
open import CA27C.Use

private variable
  Δ : Ctx

------------------------------------------------------------------------
-- 1. One rule for a report judges alike whatever the budget. So what the report with the
-- larger budget tells, the one with the smaller budget tells.

private
  A = Nat × Nat

  first-part : (a b : Nat) → a ≤ a + b
  first-part zero    b = tt
  first-part (suc a) b = first-part a b

  second-part : (a b : Nat) → b ≤ a + b
  second-part zero    b = ≤-refl b
  second-part (suc a) b = more b (a + b) (second-part a b)
    where
    more : (a b : Nat) → a ≤ b → a ≤ suc b
    more zero    b       _ = tt
    more (suc a) (suc b) h = more a b h

  plus-zero : (a : Nat) → a + 0 ≡ a
  plus-zero zero    = refl
  plus-zero (suc a) = cong suc (plus-zero a)

KnowsT : Told → Set
KnowsT (told-is _) = ⊤
KnowsT not-known   = ⊥

private
  -- Two right replies: if the first knows, it knows what the second knows.
  the-same : (o : Outcome A) (a b : Told) (c : Status) → KnowsT a → b ≡ told-is c → ClientRight.Right a o → ClientRight.Right b o → a ≡ told-is c
  the-same o (told-is s) b c _ x p q = cong told-is (trans p (sym (subst (λ b → ClientRight.Right b o) x q)))
  the-same o not-known   b c () x p q

Knows : Verdict → Set
Knows (it-is _)   = ⊤
Knows (unknown _) = ⊥

module _ {n : Nat} (js : Priced) (m : Nat) (R S : Report n A) (d : Dominates n R S) where

  knows-too : Knows (judge-once js m S) → Knows (judge-once js m R)
  knows-too h = by (has-fuel js m) (walked S) (skipped S) refl refl h
    where
    told-at-once : (b : Bool) (w : Status) (us : List (Skip n A)) (y : Why) → w ≡ cut → Knows (says-once w b us y)
    told-at-once b .cut us y refl = tt
    no-skips : (b : Bool) (w : Status) (us : List (Skip n A)) (y : Why) → us ≡ [] → Knows (says-once w b us y)
    no-skips b     cut       .[] y refl = tt
    no-skips true  exhausted .[] y refl = tt
    no-skips false exhausted .[] y refl = tt
    with-fuel : (w : Status) (us : List (Skip n A)) (y : Why) → Knows (says-once w true us y)
    with-fuel cut       us y = tt
    with-fuel exhausted us y = tt
    by : (b : Bool) (w : Status) (us : List (Skip n A)) → walked S ≡ w → skipped S ≡ us → Knows (says-once w b us (why js)) → Knows (says-once (walked R) b (skipped R) (why js))
    by true  w         us       p q h = with-fuel (walked R) (skipped R) (why js)
    by false cut       us       p q h = told-at-once false (walked R) (skipped R) (why js) (cut-too d p)
    by false exhausted []       p q h = no-skips false (walked R) (skipped R) (why js) (skips-too d q)
    by false exhausted (_ ∷ _)  p q ()

module _ (k l m : Nat) (small : k ≤ l) where

  -- The reports of two budgets with one list, for any query at its test
  reports : (ks : List ID) (t : Nat) (P : Point) → Dominates (size ks) (report-with k m ks t P) (report-with l m ks t P)
  reports ks t P = smaller-dominates (size ks) (key ks) k l small m (hinted (Point.sum P) t (Point.numbers P) (Point.after P) ks)

  private
    draws-too : (t : Nat) (P : Point) → Knows (judge (just (keys-of P)) (report-at l m t P)) → Knows (judge (just (keys-of P)) (report-at k m t P))
    draws-too t P h = subst Knows (same-judge js m (report-at k m t P) (Copy.alike k m t P))
      (knows-too js m (report-at k m t P) (report-at l m t P) (reports (keys-of P) t P) (subst Knows (sym (same-judge js m (report-at l m t P) (Copy.alike l m t P))) h))
      where js = just (keys-of P)

    sum-too : (v : Evidence) (t : Nat) (P : Point) → Knows (judge (priced v P) (report-on l m t P)) → Knows (judge (priced v P) (report-on k m t P))
    sum-too v t P h = subst Knows (same-judge js m (report-on k m t P) (all-alike k m t P js (counts k m t P v)))
      (knows-too js m (report-on k m t P) (report-on l m t P) (reports (support P) t P) (subst Knows (sym (same-judge js m (report-on l m t P) (all-alike l m t P js (counts l m t P v)))) h))
      where js = priced v P

    forgets : (w : Verdict) → KnowsT (forget w) → Knows w
    forgets (it-is _) _ = tt
    recalls : (w : Verdict) → Knows w → KnowsT (forget w)
    recalls (it-is _) _ = tt

    route-too : (r : Route) (T : Tree A) → KnowsT (snd (Package.quick l m r T)) → KnowsT (snd (Package.quick k m r T))
    route-too plain           T h = tt
    route-too (hints-for t P) T h = subst KnowsT (Copy.same-says ks k (report-at k m t P)) (recalls (judge (just ks) (report-at k m t P))
      (draws-too t P (forgets (judge (just ks) (report-at l m t P)) (subst KnowsT (sym (Copy.same-says ks l (report-at l m t P))) h))))
      where ks = keys-of P

  module _ {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

    private
      T = tree o s γ
      small-one large-one : Told
      small-one = snd (Client.ask-quick k m o s γ)
      large-one = snd (Client.ask-quick l m o s γ)

    -- What CA19F's client knows with the larger budget, it knows with the smaller one.
    smaller-knows : (c : Status) → large-one ≡ told-is c → small-one ≡ told-is c
    smaller-knows c x = the-same (search m [] T) small-one large-one c
      (subst KnowsT (sym (cong snd (ClientRight.same-quick k m o s γ))) (route-too (route o s γ) T (subst KnowsT (trans (sym x) (cong snd (ClientRight.same-quick l m o s γ))) tt)))
      x (ClientRight.told-right k m o s γ) (ClientRight.told-right l m o s γ)

    -- The same for the shorter list, with each kind of evidence
    shorter-knows : (v : Evidence) → Knows (snd (Short.ask-quick l m v o s γ)) → Knows (snd (Short.ask-quick k m v o s γ))
    shorter-knows v = by (route o s γ)
      where
      by : (r : Route) → Knows (snd (Short.quick l m v r T)) → Knows (snd (Short.quick k m v r T))
      by plain           _ = tt
      by (hints-for t P) h = sum-too v t P h

    ----------------------------------------------------------------------
    -- 2. So a combined reply has the smaller budget's status, in either order.

    private
      either-first : (a b : Told) → ((c : Status) → b ≡ told-is c → a ≡ told-is c) → either a b ≡ a
      either-first (told-is _) b           h = refl
      either-first not-known   not-known   h = refl
      either-first not-known   (told-is c) h = sym (h c refl)
      either-second : (a b : Told) → ((c : Status) → b ≡ told-is c → a ≡ told-is c) → either b a ≡ a
      either-second a not-known   h = refl
      either-second a (told-is c) h = sym (h c refl)

    small-first : told (early o s γ k l m) ≡ told (asked o s γ k m)
    small-first = either-first small-one large-one smaller-knows

    large-first : told (early o s γ l k m) ≡ told (asked o s γ k m)
    large-first = either-second small-one large-one smaller-knows

    -- After a smaller budget that doesn't tell, a larger one is wasted.
    second-is-wasted : told (asked o s γ k m) ≡ not-known → told (asked o s γ l m) ≡ not-known
    second-is-wasted x = by large-one refl
      where
      absurd : (c : Status) → not-known ≡ told-is c → told-is c ≡ not-known
      absurd c ()
      by : (u : Told) → large-one ≡ u → large-one ≡ not-known
      by not-known   y = y
      by (told-is c) y = trans y (absurd c (trans (sym x) (smaller-knows c y)))

    -- The list is the ordinary search's, in its order, for every way to spend.
    same-lists : (a b : Reply T m) → list a ≡ list b
    same-lists a b = trans (list-right a) (sym (list-right b))

------------------------------------------------------------------------
-- 3. The work, in visited nodes, for a query at its test. A larger budget never visits more.

module _ (m t : Nat) (P : Point) where

  nodes : Nat → Nat
  nodes k = visits (report-at k m t P)

  tells-at : Nat → Told
  tells-at k = snd (Package.quick k m (hints-for t P) fail)

  -- What the second search costs, if the first one doesn't tell
  unless-told : Told → Nat → Nat
  unless-told (told-is _) c = 0
  unless-told not-known   c = c

  early-nodes both-nodes : Nat → Nat → Nat
  early-nodes k l = nodes k + unless-told (tells-at k) (nodes l)
  both-nodes k l  = nodes k + nodes l

  larger-visits-less : (k l : Nat) → k ≤ l → nodes l ≤ nodes k
  larger-visits-less k l h = fewer-visits (reports k l m h (keys-of P) t P)

  -- One search with both budgets visits no more than either.
  single-visits-less : (k l : Nat) → (nodes (k + l) ≤ nodes k) × (nodes (k + l) ≤ nodes l)
  single-visits-less k l = larger-visits-less k (k + l) (first-part k l) , larger-visits-less l (k + l) (second-part k l)

  -- The smaller budget first, and then perhaps the larger one, is no less than the smaller alone.
  small-first-is-more : (k l : Nat) → nodes k ≤ early-nodes k l
  small-first-is-more k l = first-part (nodes k) (unless-told (tells-at k) (nodes l))

  -- Stopping early is never worse than asking both.
  early-is-less : (k l : Nat) → early-nodes k l ≤ both-nodes k l
  early-is-less k l = by (tells-at k)
    where
    by : (u : Told) → (nodes k + unless-told u (nodes l)) ≤ (nodes k + nodes l)
    by (told-is _) = subst (_≤ (nodes k + nodes l)) (sym (plus-zero (nodes k))) (first-part (nodes k) (nodes l))
    by not-known   = ≤-refl (nodes k + nodes l)

------------------------------------------------------------------------
-- 4. One search with both budgets knows no more than either, and a budget of zero knows
-- every status: nothing is refuted then, so the search is the ordinary one.

module _ (m : Nat) {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

  single-knows-less : (k l : Nat) (c : Status) → told (single o s γ k l m) ≡ told-is c → (told (asked o s γ k m) ≡ told-is c) × (told (asked o s γ l m) ≡ told-is c)
  single-knows-less k l c x = smaller-knows k (k + l) m (first-part k l) o s γ c x , smaller-knows l (k + l) m (second-part k l) o s γ c x

  no-budget-knows : told (asked o s γ 0 m) ≡ told-is (status (search m [] (tree o s γ)))
  no-budget-knows = trans (cong snd (ClientRight.same-quick 0 m o s γ)) (by (route o s γ) (subst (λ t → ClientRight.Right t (search m [] (tree o s γ))) (cong snd (ClientRight.same-quick 0 m o s γ)) (ClientRight.told-right 0 m o s γ)))
    where
    T = tree o s γ
    by : (r : Route) → ClientRight.Right (snd (Package.quick 0 m r T)) (search m [] T) → snd (Package.quick 0 m r T) ≡ told-is (status (search m [] T))
    by plain           h = refl
    by (hints-for t P) h = trans told-walked (cong told-is (subst (λ u → ClientRight.Right u (search m [] T)) told-walked h))
      where
      R = report-at 0 m t P
      told-walked : status-known (size (keys-of P)) (key (keys-of P)) 0 R ≡ told-is (walked R)
      told-walked = no-skips (walked R) (skipped R) (no-budget-no-skip (size (keys-of P)) (key (keys-of P)) m (hinted (Point.sum P) t (Point.numbers P) (Point.after P) (keys-of P)))
        where
        no-skips : (w : Status) (us : List (Skip (size (keys-of P)) A)) → us ≡ [] → tells w (all-ample (size (keys-of P)) (key (keys-of P)) 0 us) ≡ told-is w
        no-skips cut       us  e    = refl
        no-skips exhausted .[] refl = refl
