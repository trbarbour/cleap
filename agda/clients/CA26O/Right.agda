{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26O: the client with CA25A's list. With the evidence of all draws its replies are
-- CA19F's. With the sum's keys as evidence it knows each status that CA19F knows, and maybe
-- more. All that it tells is right, for any budget, fuel, evidence and choice of indexes.
module CA26O.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types
open import Link.Places using (Curried; apply)
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import CA13H.Language using () renaming (Var to Unknown)
open import CA15E.Prune using (Skip; Report; Told; not-known; found; walked; skipped; fuel; decisions; at-most; erase) renaming (it-is to told-is)
open import CA15E.Sound using (Each; begin-same; Same)
open import CA18B.Hints using (size; key; unknown-of; among; items-tree; hinted; items; Item; unit; at)
open import CA18B.Justified using (covered-value; items-justified; justified; erased)
open import CA19F.Program
open import CA19F.Package using (package; Offer; checked; ordinary; Route; hints-for; plain; route; route-for; tree)
import CA19F.Package as Landed
open import CA19F.Right using (numeral-right; at-the-test)
open import CA20F.Enough using (InItem; support-reads; all-covered)
open import CA20F.Judge
open import CA20F.Right using (items-front)
open import CA20F.Support using (support; read)
open import CA20F.Use using (Evidence; none; all-draws; the-sum's; priced; report-with; from-one)
open import CA22L.Cost using (Once; distinct-once; price)
open import CA22L.Level using (all-say)
open import CA22L.Judge using (has-fuel; judge-once; settle-once)
open import CA22L.Right using (items-drawn; same-judge; same-settle)
open import CA22O.Search using (kept-of)
open import CA22O.Use using (Indexes; gathering; solver; counted)
open import CA22O.Right using (same-sum-keys; same-draw-keys; same-counted; same-made)
open import CA23Q.Use using (told-late; settled-late)
open import CA23Q.Right using (same-late; same-settle-late)
open import CA25A.Right using (forget; without-reason; safe-same)
open import CA25A.Use using (led-by; safe-keys; safe-report; safe; ask-safe)
open import CA25B.Right using (_⊑_; keeps-status; same-status; sum's-better)
open import CA26O.Behind using (all-lost; lost-ends)
open import CA26O.Use

private variable
  Δ : Ctx

------------------------------------------------------------------------
-- 1. `leader` finds the first key of CA19F's list, with the index and without.

private
  there-is : {A : Set} → Maybe A → Bool
  there-is nothing  = false
  there-is (just _) = true

  -- `distinct` has the keys of the list.
  same-keys : (i : ID) (is : List ID) → there-is (unknown-of (distinct is) i) ≡ comes-in i is
  same-keys i []       = refl
  same-keys i (j ∷ is) = trans (by (unknown-of (distinct is) j) refl) (cong (sameID j i ||_) (same-keys i is))
    where
    ks = distinct is
    among-is : (b : Bool) (m : Maybe (Unknown (size ks))) → there-is (among j ks b m) ≡ (b || there-is m)
    among-is true  m        = refl
    among-is false nothing  = refl
    among-is false (just _) = refl
    by : (m : Maybe (Unknown (size ks))) → unknown-of ks j ≡ m → there-is (unknown-of (unless-there m j ks) i) ≡ (sameID j i || there-is (unknown-of ks i))
    by nothing  e = among-is (sameID j i) (unknown-of ks i)
    by (just _) e = known (sameID j i) refl
      where
      open import CA15E.Assignments using (same-key)
      known : (b : Bool) → sameID j i ≡ b → there-is (unknown-of ks i) ≡ (b || there-is (unknown-of ks i))
      known false _ = refl
      known true  p = trans (cong (λ i → there-is (unknown-of ks i)) (sym (same-key j i p))) (cong there-is e)

led-alike : (is ks : List ID) → led-by (leader-of is) ks ≡ led-by (distinct is) ks
led-alike []       ks = refl
led-alike (i ∷ is) ks = by (unknown-of (distinct is) i) (comes-in i is) (same-keys i is)
  where
  by : (m : Maybe (Unknown (size (distinct is)))) (b : Bool) → there-is m ≡ b
     → led-by (unless-again b i (leader-of is)) ks ≡ led-by (unless-there m i (distinct is)) ks
  by (just _) true  e = led-alike is ks
  by nothing  false e = refl

leader-right : (g : Bool) (P : Point) (ks : List ID) → led-by (leader g P) ks ≡ led-by (keys-of P) ks
leader-right false P ks = led-alike (keysᴱ (Point.scope P) (Point.numbers P)) ks
leader-right true  P ks = cong (λ as → led-by as ks) (same-draw-keys true P)

------------------------------------------------------------------------
-- 2. Evidence is right whatever list the solver has. For each skipped subtree: if there is
-- fuel for the counted keys, the ordinary search ends there.

module AnyList (k m t : Nat) (P : Point) (ks : List ID) where

  private
    γ  = Point.numbers P
    us = items (Point.sum P)
    h  = hinted (Point.sum P) t γ (Point.after P) ks

  R : Report (size ks) (Nat × Nat)
  R = report-with k m ks t P

  Counts : Priced → Set
  Counts nothing   = ⊤
  Counts (just js) = Once js × Each (InItem js γ) us

  counts : (v : Evidence) → Counts (priced v P)
  counts none      = tt
  counts all-draws = distinct-once (keysᴱ (Point.scope P) γ) , each-in us
    where
    each-in : (us : List (Item (Point.scope P))) → Each (InItem (keys-of P) γ) us
    each-in []          = tt
    each-in (unit ∷ us) = tt , each-in us
    each-in (at x ∷ us) = covered-value (keys-of P) γ (all-covered P) x , each-in us
  counts the-sum's = distinct-once (read γ us) , support-reads P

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

    always : {B : Set} {Q : B → Set} (us : List B) → ((u : B) → Q u) → Each Q us
    always []       f = tt
    always (u ∷ us) f = f u , always us f

    front = items-tree γ ks (ret tt) (just t) us
    fits  = items-front γ ks (observePair (Point.after P)) (just t) us
    true-hints = items-justified γ ks (ret tt) (just t) us

  sure : (js : Priced) → Counts js → Each (Sure js) (skipped R)
  sure nothing   _          = always (skipped R) λ u ()
  sure (just js) (once , c) = each-map (skipped R)
    (λ u l e → is-exhausted _ (lost-ends (size ks) (key ks) k js once u l (at-most-means (price js (decisions u)) (fuel u) e)))
    (all-lost (size ks) (key ks) k js m h front fits true-hints (items-drawn js ks γ (just t) us c))

  -- One test is enough, as in CA22L.
  alike : (js : Priced) → Counts js → Each (λ u → ends js u ≡ has-fuel js m) (skipped R)
  alike nothing   _          = always (skipped R) λ u → refl
  alike (just js) (once , c) = all-say (size ks) (key ks) k js once (at-most (size js) m) m h front fits true-hints (items-drawn js ks γ (just t) us c) refl

  private
    module S = Same (begin-same (size ks) (key ks) k m h (justified (Point.sum P) t γ (Point.after P) ks))

    settled : (v : Evidence) → both (walked R) (settle (priced v P) (skipped R)) ≡ status (search m [] (erase h))
    settled v = trans (cong (both (walked R)) (settle-right (priced v P) (skipped R) (sure (priced v P) (counts v)))) S.status-same

  answers-are : found R ≡ answers (search m [] (erase h))
  answers-are = S.answers-same

  verdict-is : (v : Evidence) → Right (judge (priced v P) R) (search m [] (erase h))
  verdict-is v = judge-right (priced v P) R (search m [] (erase h)) (settled v)

  outcome-is : (v : Evidence) → finish (priced v P) R ≡ search m [] (erase h)
  outcome-is v = both-parts answers-are (settled v)
    where
    both-parts : {xs ys : List (Nat × Nat)} {a b : Status} → xs ≡ ys → a ≡ b → outcome xs a ≡ outcome ys b
    both-parts refl refl = refl

  -- What the one test tells
  told-once : (v : Evidence) → told-late m (priced v P) (kept-of R) ≡ from-one k m (priced v P) R
  told-once v = cong (found R ,_) (trans (same-late (walked R) (skipped R) (has-fuel (priced v P) m) (why (priced v P)))
    (same-judge (priced v P) m R (alike (priced v P) (counts v))))

  settled-once : (v : Evidence) → settled-late m (priced v P) (kept-of R) ≡ finish (priced v P) R
  settled-once v = cong (λ s → outcome (found R) (both (walked R) s)) (trans (same-settle-late (skipped R) (has-fuel (priced v P) m))
    (same-settle (priced v P) m (skipped R) (alike (priced v P) (counts v))))

------------------------------------------------------------------------
-- 3. The client is CA25A's, with each kind of evidence and each choice of the indexes.

module _ (k m : Nat) where

  private
    list-is : (x : Indexes) (P : Point) → led-by (leader (gathering x) P) (support P) ≡ safe-keys P
    list-is x P = leader-right (gathering x) P (support P)

  same-quick : (x : Indexes) (v : Evidence) (r : Route) (T : Tree (Nat × Nat)) → quick-led k m x v r T ≡ safe k m v r T
  same-quick x v plain           T = refl
  same-quick x v (hints-for t P) T = trans (cong (quick-with-led k m x v t P) (same-sum-keys (gathering x) P))
    (trans (cong (λ js → told-late m js (CA22O.Use.made-on k m (solver x) (led-by (leader (gathering x) P) (support P)) t P)) (same-counted (gathering x) v P))
    (trans (cong (told-late m (priced v P)) (same-made k m (solver x) (led-by (leader (gathering x) P) (support P)) t P))
    (trans (cong (λ ks → told-late m (priced v P) (kept-of (report-with k m ks t P))) (list-is x P))
           (AnyList.told-once k m t P (safe-keys P) v))))
    where import CA22O.Use

  same-whole : (x : Indexes) (v : Evidence) (t : Nat) (P : Point) (T : Tree (Nat × Nat)) → whole-led k m x v (hints-for t P) T ≡ finish (priced v P) (safe-report k m t P)
  same-whole x v t P T = trans (cong (whole-with-led k m x v t P) (same-sum-keys (gathering x) P))
    (trans (cong (λ js → settled-late m js (CA22O.Use.made-on k m (solver x) (led-by (leader (gathering x) P) (support P)) t P)) (same-counted (gathering x) v P))
    (trans (cong (settled-late m (priced v P)) (same-made k m (solver x) (led-by (leader (gathering x) P) (support P)) t P))
    (trans (cong (λ ks → settled-late m (priced v P) (kept-of (report-with k m ks t P))) (list-is x P))
           (AnyList.settled-once k m t P (safe-keys P) v))))
    where import CA22O.Use

  module _ {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

    private
      T = tree o s γ
      reference = search m [] T

      -- The hints are on the query's own tree.
      OnTree : Route → Set
      OnTree (hints-for t P) = (ks : List ID) → erase (hinted (Point.sum P) t (Point.numbers P) (Point.after P) ks) ≡ T
      OnTree plain           = ⊤

      its-tree : (o : Offer e f) → tree o s γ ≡ T → OnTree (route o s γ)
      its-tree (ordinary _)                _ = tt
      its-tree (checked (package Q x _ E)) q = go (numeral? (valueᴸ x γ)) (numeral-right (valueᴸ x γ))
        where
        p = at-test Q s γ
        go : (n : Maybe Nat) → ((j : Nat) → n ≡ just j → valueᴸ x γ ≡ numᴸ j) → OnTree (route-for n p)
        go (just n) h ks = trans (erased (Point.sum p) (Point.supply p) n (Point.numbers p) (Point.after p) ks)
          (trans (sym (at-the-test Q x n s γ (h n refl))) (trans (cong observePair (sym (E s γ))) q))
        go nothing  h = tt

    -- 4. All that is told is right.
    module _ (x : Indexes) (v : Evidence) where

      same-ask : ask-quick-led k m x v o s γ ≡ ask-safe k m v o s γ
      same-ask = same-quick x v (route o s γ) T

      private
        safe-right : (r : Route) → OnTree r → (fst (safe k m v r T) ≡ answers reference) × Right (snd (safe k m v r T)) reference
        safe-right plain           _ = refl , refl
        safe-right (hints-for t P) q = subst (λ T → (found (safe-report k m t P) ≡ answers (search m [] T)) × Right (judge (priced v P) (safe-report k m t P)) (search m [] T))
          (q (safe-keys P)) (AnyList.answers-are k m t P (safe-keys P) , AnyList.verdict-is k m t P (safe-keys P) v)

        whole-right : (r : Route) → OnTree r → whole-led k m x v r T ≡ reference
        whole-right plain           _ = refl
        whole-right (hints-for t P) q = trans (same-whole x v t P T) (trans (AnyList.outcome-is k m t P (safe-keys P) v) (cong (search m []) (q (safe-keys P))))

        both-right = safe-right (route o s γ) (its-tree o refl)

      answers-right : fst (ask-quick-led k m x v o s γ) ≡ answers reference
      answers-right = trans (cong fst same-ask) (fst both-right)

      verdict-right : Right (snd (ask-quick-led k m x v o s γ)) reference
      verdict-right = subst (λ w → Right w reference) (sym (cong snd same-ask)) (snd both-right)

      outcome-right : ask-led k m x v o s γ ≡ reference
      outcome-right = whole-right (route o s γ) (its-tree o refl)

    ------------------------------------------------------------------
    -- 5. The exact reply: with the evidence of all draws it is CA19F's.
    exact-reply : (x : Indexes) → without-reason k m (ask-quick-led k m x all-draws o s γ) ≡ Landed.ask-quick k m o s γ
    exact-reply x = trans (cong (without-reason k m) (same-ask x all-draws)) (safe-same k m o s γ)

    -- 6. The improved reply: with the sum's keys nothing is lost.
    improved : (x y : Indexes) → snd (ask-quick-led k m x all-draws o s γ) ⊑ snd (ask-quick-led k m y the-sum's o s γ)
    improved x y = carry (cong snd (same-ask x all-draws)) (cong snd (same-ask y the-sum's)) (by (route o s γ))
      where
      carry : {v v′ w w′ : Verdict} → v ≡ v′ → w ≡ w′ → v′ ⊑ w′ → v ⊑ w
      carry refl refl h = h
      by : (r : Route) → snd (safe k m all-draws r T) ⊑ snd (safe k m the-sum's r T)
      by (hints-for t P) = sum's-better P (safe-report k m t P)
      by plain           = same-status

    -- A status that CA19F knows is known, and it is the same one.
    nothing-lost : (x : Indexes) (w : Status) → snd (Landed.ask-quick k m o s γ) ≡ told-is w → snd (ask-quick-led k m x the-sum's o s γ) ≡ it-is w
    nothing-lost x w e = keeps-status (improved x x) w (is-known _ (trans (cong snd (exact-reply x)) e))
      where
      is-known : (v : Verdict) → forget v ≡ told-is w → v ≡ it-is w
      is-known (it-is _)   e = cong (λ { (told-is s) → it-is s ; not-known → it-is w }) e
      is-known (unknown _) ()

    -- 7. A sum without keys: the status is always known, though the solver has a key.
    empty-sum : (x : Indexes) (t : Nat) (P : Point) → route o s γ ≡ hints-for t P → support P ≡ [] → Σ Status λ w → snd (ask-quick-led k m x the-sum's o s γ) ≡ it-is w
    empty-sum x t P r e = _ , trans (cong snd (same-ask x the-sum's)) (trans (cong (λ r → snd (safe k m the-sum's r T)) r) (snd known))
      where
      R = safe-report k m t P
      known : Σ Status λ w → judge (just (support P)) R ≡ it-is w
      known = walked R , trans (cong (λ js → judge (just js) R) e) (by (walked R) (skipped R))
        where
        all-pass : (us : List (Skip (size (safe-keys P)) (Nat × Nat))) → all-end (just []) us ≡ true
        all-pass []       = refl
        all-pass (_ ∷ us) = all-pass us
        by : (w : Status) (us : List (Skip (size (safe-keys P)) (Nat × Nat))) → says {size (safe-keys P)} {Nat × Nat} w (all-end (just []) us) too-little-fuel ≡ it-is w
        by cut       us = refl
        by exhausted us = cong (λ b → says {size (safe-keys P)} {Nat × Nat} exhausted b too-little-fuel) (all-pass us)
