{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20F: with the sum's keys alone, and with each kind of evidence, the user of a
-- package gets the reference's result. The answers need nothing of the keys. The status
-- by all draws rests on what the whole tree reads, as in CA19F. The status by the sum's
-- keys rests on CA20F.Behind: a skipped subtree never gets behind the guard.
module CA20F.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx; Var; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import CA13H.Language renaming (Var to Unknown)
open import CA15E.Assignments using (Barren)
open import CA15E.Prune hiding (finish; settle; settle-one)
open import CA15E.Sound using (Each; each-++; begin; begin-same; same-answers; Same; Closed; Justified)
open import CA15E.Settled using (enough)
open import CA18B.Syntax using (guarded)
open import CA18B.Hints renaming (plain to unhinted)
open import CA18B.Justified
open import CA19F.Program
open import CA19F.Package using (Package; package; Offer; checked; ordinary; Route; hints-for; plain; route; route-for; tree)
open import CA19F.Right using (at-the-test; numeral-right; after-covered)
open import CA20F.Support
open import CA20F.Enough
open import CA20F.Behind
open import CA20F.Judge hiding (Right)
open import CA20F.Judge using (Right) public
open import CA20F.Use

private variable
  Γ Δ : Ctx

private
  at-most-means : (a b : Nat) → at-most a b ≡ true → a ≤ b
  at-most-means zero    b       e = tt
  at-most-means (suc a) (suc b) e = at-most-means a b e
  at-most-means (suc a) zero    ()

  is-exhausted : (p : Status) → Exhausted p → exhausted ≡ p
  is-exhausted exhausted _ = refl

  each-map : {B : Set} {P Q : B → Set} (us : List B) → ((u : B) → P u → Q u) → Each P us → Each Q us
  each-map []       f _       = tt
  each-map (u ∷ us) f (p , h) = f u p , each-map us f h

------------------------------------------------------------------------
-- 1. Evidence from all keys that the tree reads. The list has nothing to do with the
-- solver's unknowns.

module _ (js : List ID) where

  -- A tree without hints, as a tree over these keys
  private
    over : {A : Set} (t : Tree A) → Hinted (size js) A
    over (ret v)        = ret v
    over (choice i l r) = choice i (over l) (over r)
    over fail           = fail

    over-erased : {A : Set} (t : Tree A) → erase (over t) ≡ t
    over-erased (ret v)        = refl
    over-erased (choice i l r) = both-sides (over-erased l) (over-erased r)
      where
      both-sides : {l l′ r r′ : Tree _} → l ≡ l′ → r ≡ r′ → choice i l r ≡ choice i l′ r′
      both-sides refl refl = refl
    over-erased fail           = refl

    over-closed : {A : Set} (t : Tree A) → Coveredᵀ js t → Closed (size js) (key js) (over t)
    over-closed (ret v)        c             = tt
    over-closed (choice i l r) (k , cl , cr) = k , over-closed l cl , over-closed r cr
    over-closed fail           c             = tt

  covered-ends : {A : Set} (m : Nat) (δ : Decisions) (t : Tree A) → Coveredᵀ js t → opens (size js) (key js) δ ≤ m → Exhausted (status (search m δ t))
  covered-ends m δ t c p = subst (λ t → Exhausted (status (search m δ t))) (over-erased t) (enough (size js) (key js) m δ (over t) (over-closed t c) p)

  module _ {A : Set} (n : Nat) (key′ : Unknown n → ID) (k : Nat) where

    private
      In : Skip n A → Set
      In u = Coveredᵀ js (erase (subtree u))

    parts  : (m : Nat) (δ : Decisions) (s : Known n) (h : Hinted n A) → Coveredᵀ js (erase h) → Each In (skipped (prune n key′ k m δ s h))
    partsC : (c : Maybe Bool) (m : Nat) (δ : Decisions) (s : Known n) (i : ID) (l r : Hinted n A) → Coveredᵀ js (erase l) → Coveredᵀ js (erase r)
           → Each In (skipped (pruneC n key′ k c m δ s i l r))
    partsE : (c : Checked n) (m : Nat) (δ : Decisions) (h : Hinted n A) → Coveredᵀ js (erase h) → Each In (skipped (enterC n key′ k c m δ h))
    parts m δ s (ret _)        c             = tt
    parts m δ s (choice i l r) (_ , cl , cr) = partsC (decided i δ) m δ s i l r cl cr
    parts m δ s fail           c             = tt
    parts m δ s (under cs h)   c             = partsE (check n k s cs) m δ h c
    partsC (just false) m       δ s i l r cl cr = parts m δ s l cl
    partsC (just true)  m       δ s i l r cl cr = parts m δ s r cr
    partsC nothing      zero    δ s i l r cl cr = tt
    partsC nothing      (suc m) δ s i l r cl cr = each-++ (skipped (enter n key′ k m _ s (told n key′ k {A} i false) l))
      (partsE (check n k s (told n key′ k {A} i false)) m _ l cl) (partsE (check n k s (told n key′ k {A} i true)) m _ r cr)
    partsE refuted     m δ h c = c , tt
    partsE (open-as s) m δ h c = parts m δ s h c

------------------------------------------------------------------------
-- 2. The hinted guard and its front

module _ {A : Set} (γ : Envᴸ Γ) (ks : List ID) (T : Tree A) where

  private
    yes : Tree ⊤
    yes = ret tt

    bare : (t : Tree A) → Bare (unhinted γ ks T t)
    bare (ret _)        = tt
    bare (choice i l r) = bare l , bare r
    bare fail           = tt

  items-front  : (o : Left) (us : List (Item Γ)) → Front (items-tree γ ks T o us) (items-tree γ ks yes o us)
  number-front : (o : Left) (a : Natᴸ) (us : List (Item Γ)) → Front (number-tree γ ks T o a us) (number-tree γ ks yes o a us)
  items-front (just zero)    [] = bare T
  items-front (just (suc _)) [] = tt
  items-front nothing        [] = tt
  items-front o (unit ∷ us) = items-front (less-one o) us
  items-front o (at x ∷ us) = refl , number-front o (valueᴸ x γ) us
  number-front o zeroᴸ           us = items-front o us
  number-front o (sucᴸ a)        us = number-front (less-one o) a us
  number-front o (choiceᴺ i l r) us = refl , number-front o l us , number-front o r us
  number-front o failᴺ           us = tt

  -- The front reads the sum's numbers and nothing else.
  items-inside  : (o : Left) (us : List (Item Γ)) → Each (InItem ks γ) us → Closed (size ks) (key ks) (items-tree γ ks yes o us)
  number-inside : (o : Left) (a : Natᴸ) (us : List (Item Γ)) → Coveredᴺ ks a → Each (InItem ks γ) us → Closed (size ks) (key ks) (number-tree γ ks yes o a us)
  items-inside (just zero)    [] h = tt
  items-inside (just (suc _)) [] h = tt
  items-inside nothing        [] h = tt
  items-inside o (unit ∷ us) (_ , h) = items-inside (less-one o) us h
  items-inside o (at x ∷ us) (c , h) = number-inside o (valueᴸ x γ) us c h
  number-inside o zeroᴸ           us c h = items-inside o us h
  number-inside o (sucᴸ a)        us c h = number-inside (less-one o) a us c h
  number-inside o (choiceᴺ i l r) us (k , cl , cr) h = k , number-inside o l us cl h , number-inside o r us cr h
  number-inside o failᴺ           us c h = tt

------------------------------------------------------------------------
-- 3. The user's result

module _ (k m : Nat) where

  -- Every skipped subtree of a guard with the sum's keys, whatever is behind the guard:
  -- the front of it has no success, and it reads those keys only.
  skipped-lost : (t : Nat) (P : Point) → Each (Lost (size (support P)) (key (support P)) k) (skipped (report-on k m t P))
  skipped-lost t P = all-lost (size ks) (key ks) k m (hinted (Point.sum P) t γ (Point.after P) ks) (items-tree γ ks (ret tt) (just t) us)
    (items-front γ ks (observePair (Point.after P)) (just t) us)
    (items-justified γ ks (ret tt) (just t) us)
    (items-inside γ ks (observePair (Point.after P)) (just t) us (support-reads P))
    where
    ks = support P
    γ = Point.numbers P
    us = items (Point.sum P)

  module Pruned (P : Program Δ) (t : Var Δ nat) (n : Nat) (s : Supply) (γ : Envᴸ Δ) (is-known : valueᴸ t γ ≡ numᴸ n) where

    private
      p  = at-test P s γ
      ks = support p
      T  = observePair (run P t s γ)
      R  = report-on k m n p
      h  = hinted (Point.sum p) n (Point.numbers p) (Point.after p) ks
      J  = justified (Point.sum p) n (Point.numbers p) (Point.after p) ks
      E : erase h ≡ T
      E = trans (erased (Point.sum p) (Point.supply p) n (Point.numbers p) (Point.after p) ks) (sym (at-the-test P t n s γ is-known))
      S = begin-same (size ks) (key ks) k m h J

    -- The whole tree reads the keys of the draws.
    covered : Coveredᵀ (keys-of p) (erase h)
    covered = subst (Coveredᵀ js) same-tree (closed-covered (hinted (Point.sum p) n (Point.numbers p) (Point.after p) js)
      (items-closed js (Point.numbers p) inside (observePair (Point.after p)) (after-covered P s γ js (all-covered p)) (just n) (items (Point.sum p))))
      where
      js = keys-of p
      inside = covered-value js (Point.numbers p) (all-covered p)
      closed-covered : {A : Set} (h : Hinted (size js) A) → Closed (size js) (key js) h → Coveredᵀ js (erase h)
      closed-covered (ret _)        c             = tt
      closed-covered (choice i l r) (k , cl , cr) = k , closed-covered l cl , closed-covered r cr
      closed-covered fail           c             = tt
      closed-covered (under _ h)    c             = closed-covered h c
      same-tree : erase (hinted (Point.sum p) n (Point.numbers p) (Point.after p) js) ≡ erase h
      same-tree = trans (erased (Point.sum p) (Point.supply p) n (Point.numbers p) (Point.after p) js)
                        (sym (erased (Point.sum p) (Point.supply p) n (Point.numbers p) (Point.after p) ks))

    sure : (v : Evidence) → Each (Sure (priced v p)) (skipped R)
    sure none      = each-map (skipped R) (λ u _ ()) (skipped-lost n p)
    sure all-draws = each-map (skipped R) (λ u c e → is-exhausted _ (covered-ends (keys-of p) (fuel u) (decisions u) (erase (subtree u)) c (at-most-means (opens (size (keys-of p)) (key (keys-of p)) (decisions u)) (fuel u) e)))
      (parts (keys-of p) (size ks) (key ks) k m [] (nothing-known (size ks)) h covered)
    sure the-sum's = each-map (skipped R) (λ u l e → is-exhausted _ (lost-ends (size ks) (key ks) k u l (at-most-means (opens (size ks) (key ks) (decisions u)) (fuel u) e))) (skipped-lost n p)

    same-list : found R ≡ answers (search m [] T)
    same-list = trans (Same.answers-same S) (cong (λ T → answers (search m [] T)) E)

    settled : (v : Evidence) → both (walked R) (settle (priced v p) (skipped R)) ≡ status (search m [] T)
    settled v = trans (cong (both (walked R)) (settle-right (priced v p) (skipped R) (sure v)))
      (trans (Same.status-same S) (cong (λ T → status (search m [] T)) E))

    same-all : (v : Evidence) → finish (priced v p) R ≡ search m [] T
    same-all v = both-parts same-list (settled v)
      where
      both-parts : {xs ys : List (Nat × Nat)} {a b : Status} → xs ≡ ys → a ≡ b → outcome xs a ≡ outcome ys b
      both-parts refl refl = refl

  ----------------------------------------------------------------------
  -- For every offer, CA19F's packages and the ordinary search

  private
    record Good (v : Evidence) (r : Route) (T : Tree (Nat × Nat)) : Set where
      constructor good
      field
        list    : fst (quick k m v r T) ≡ answers (search m [] T)
        status′ : Right (snd (quick k m v r T)) (search m [] T)
        all     : whole k m v r T ≡ search m [] T

    routed : (v : Evidence) (P : Program Δ) (t : Var Δ nat) (s : Supply) (γ : Envᴸ Δ) → Good v (route-for (numeral? (valueᴸ t γ)) (at-test P s γ)) (observePair (run P t s γ))
    routed v P t s γ = by (numeral? (valueᴸ t γ)) (numeral-right (valueᴸ t γ))
      where
      T = observePair (run P t s γ)
      by : (n : Maybe Nat) → ((j : Nat) → n ≡ just j → valueᴸ t γ ≡ numᴸ j) → Good v (route-for n (at-test P s γ)) T
      by (just n) h = let open Pruned P t n s γ (h n refl) ; p = at-test P s γ in
        good same-list (judge-right (priced v p) (report-on k m n p) (search m [] T) (settled v)) (same-all v)
      by nothing  h = good refl refl refl

    all-good : (v : Evidence) {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) → Good v (route o s γ) (tree o s γ)
    all-good v (ordinary _)                s γ = good refl refl refl
    all-good v (checked (package P t _ E)) s γ = subst (λ a → Good v (route-for (numeral? (valueᴸ t γ)) (at-test P s γ)) (observePair a)) (sym (E s γ)) (routed v P t s γ)

  module _ (v : Evidence) {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

    -- The same answers, in order and with repetitions, at the same fuel
    answers-right : fst (ask-quick k m v o s γ) ≡ answers (search m [] (tree o s γ))
    answers-right = Good.list (all-good v o s γ)

    -- A status that is told is the reference's.
    verdict-right : Right (snd (ask-quick k m v o s γ)) (search m [] (tree o s γ))
    verdict-right = Good.status′ (all-good v o s γ)

    -- The whole outcome
    outcome-right : ask k m v o s γ ≡ search m [] (tree o s γ)
    outcome-right = Good.all (all-good v o s γ)
