{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27B, the theorems. If one path asks for every open key of the sum, then a search
-- that ends has fuel for all of them, and that is the price in CA20F's evidence. So with
-- the evidence of the sum's keys an unknown status is always "cut". If the sum has the keys
-- of all draws, the same holds for the evidence of all draws, and so for CA19F itself.
module CA27B.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx; Var; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import CA15E.Assignments using (Assignment; Agrees)
open import CA15E.Prune using (Report; Told; not-known; erase; walked; skipped; at-most; status-known) renaming (it-is to told-is)
open import CA15E.Sound using (Each)
open import CA18B.Hints using (unknown-of; size; key; hinted; items; Item)
open import CA18B.Justified using (Known-key; erased)
open import CA18B.Numbers using (at-most-true)
open import CA18B.Syntax using (guarded)
open import CA19F.Package using (Offer; checked; ordinary; package; Route; hints-for; plain; route; route-for; tree)
import CA19F.Package as Draws
import CA19F.Right as DrawsRight
open import CA19F.Program
open import CA20F.Judge using (Verdict; it-is; unknown; Why; too-little-fuel; Right; judge)
open import CA20F.Support using (support; read)
open import CA20F.Use using (Evidence; none; all-draws; the-sum's; priced; report-on)
import CA20F.Use as Short
import CA20F.Right as ShortRight
open import CA22L.Cost using (Once; price; price-at-first; distinct-once)
open import CA22L.Judge using (has-fuel; judge-once; says-once)
open import CA22L.Right using (same-judge; all-alike; counts)
open import CA24P.Package using (forget)
import CA24P.Right as Copy
open import CA27B.Path
open import CA27B.Numbers

private variable
  Δ : Ctx

------------------------------------------------------------------------
-- 1. The bound, for any decisions before the search

-- One path asks for every open key of the sum.
Through : Decisions → Assignment → Point → Set
Through δ e P = Each (Along-item δ e (Point.numbers P)) (items (Point.sum P))

-- The sum has the keys of all draws.
All-used : Point → Set
All-used P = (i : ID) → Known-key (keysᴱ (Point.scope P) (Point.numbers P)) i → Known-key (support P) i

private
  less-known : (ks : List ID) (i : ID) → Known-key (distinct ks) i → Known-key ks i
  less-known (j ∷ ks) i k = by (unknown-of′ j) k
    where
    unknown-of′ = unknown-of (distinct ks)
    more : Known-key (distinct ks) i → Known-key (j ∷ ks) i
    more k = let x , p = less-known ks i k in inr x , p
    by : (m : Maybe _) → Known-key (unless-there m j (distinct ks)) i → Known-key (j ∷ ks) i
    by (just _) k           = more k
    by nothing  (inl _ , p) = inl tt , p
    by nothing  (inr x , p) = more (x , p)

-- The tree of the ordinary search
guard-at : Nat → Point → Tree (Nat × Nat)
guard-at t P = guarded (Point.sum P) (Point.supply P) t (Point.numbers P) (Point.after P)

module _ (t : Nat) (P : Point) (m : Nat) (δ : Decisions) (e : Assignment) (agrees : Agrees δ e) (through : Through δ e P) where

  private
    γ = Point.numbers P
    us = items (Point.sum P)
    T = guard-at t P

    bound : (ks : List ID) → ((i : ID) → Known-key ks i → Known-key (read γ us) i) → Exhausted (status (search m δ T)) → price (distinct ks) δ ≤ m
    bound ks h x = paid (distinct ks) (distinct-once ks) e m δ T agrees
      (subst (λ T → Asks-all e δ T (distinct ks)) (erased (Point.sum P) (Point.supply P) t γ (Point.after P) [])
        λ i k n → sum-asked δ e γ [] (observePair (Point.after P)) us through (just t) i (h i (less-known ks i k)) n) x

  sum-paid : Exhausted (status (search m δ T)) → price (support P) δ ≤ m
  sum-paid = bound (read γ us) λ _ k → k

  draws-paid : All-used P → Exhausted (status (search m δ T)) → price (keys-of P) δ ≤ m
  draws-paid used = bound (keysᴱ (Point.scope P) γ) λ i k → less-known (read γ us) i (used i k)

------------------------------------------------------------------------
-- 2. What the users then know

-- The same condition for a route. Without hints there is nothing to ask.
Through-route Used-route : Route → Set
Through-route (hints-for t P) = Σ Assignment λ e → Through [] e P
Through-route plain           = ⊤
Used-route (hints-for t P) = All-used P
Used-route plain           = ⊤

private
  -- A right verdict with fuel for the price
  settled-by : {n : Nat} {A B : Set} (js : List ID) (m : Nat) (R : Report n A) (o : Outcome B) → has-fuel (just js) m ≡ true → Exhausted (status o)
             → Right (judge-once (just js) m R) o → judge-once (just js) m R ≡ it-is exhausted
  settled-by js m R (outcome _ cut)        f () h
  settled-by js m R (outcome xs exhausted) f x  h = by (walked R) (has-fuel (just js) m) f h
    where
    by : (w : Status) (b : Bool) → b ≡ true → Right (says-once w b (skipped R) too-little-fuel) (outcome xs exhausted) → says-once w b (skipped R) too-little-fuel ≡ it-is exhausted
    by cut       b     f h = cong it-is h
    by exhausted true  f h = refl
    by exhausted false () h

  -- The same for what CA19F tells
  told-by : {n : Nat} {A B : Set} (js : List ID) (m : Nat) (R : Report n A) (o : Outcome B) → has-fuel (just js) m ≡ true → Exhausted (status o)
          → DrawsRight.Right (forget (judge-once (just js) m R)) o → forget (judge-once (just js) m R) ≡ told-is exhausted
  told-by js m R (outcome _ cut)        f () h
  told-by js m R (outcome xs exhausted) f x  h = by (walked R) (has-fuel (just js) m) f h
    where
    by : (w : Status) (b : Bool) → b ≡ true → DrawsRight.Right (forget (says-once w b (skipped R) too-little-fuel)) (outcome xs exhausted) → forget (says-once w b (skipped R) too-little-fuel) ≡ told-is exhausted
    by cut       b     f h = cong told-is h
    by exhausted true  f h = refl
    by exhausted false () h

  fuel-is : (js : List ID) (m : Nat) → price js [] ≤ m → has-fuel (just js) m ≡ true
  fuel-is js m h = at-most-true (size js) m (subst (_≤ m) (price-at-first js) h)

-- What a user of an offer sees
module _ (k m : Nat) {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} where

  private
    -- At the test of a package with a known target
    record At (r : Route) (T : Tree (Nat × Nat)) : Set where
      constructor at-it
      field
        is-guard : (t : Nat) (P : Point) → r ≡ hints-for t P → T ≡ guard-at t P

    route-parts : {t t′ : Nat} {P P′ : Point} → hints-for t P ≡ hints-for t′ P′ → (t ≡ t′) × (P ≡ P′)
    route-parts {t} {P = P} e = cong (λ { (hints-for t _) → t ; plain → t }) e , cong (λ { (hints-for _ P) → P ; plain → P }) e

    where-at : (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) → At (route o s γ) (tree o s γ)
    where-at (ordinary _)                s γ = at-it λ t P ()
    where-at (checked (package P t _ E)) s γ = subst (λ a → At (route-for (numeral? (valueᴸ t γ)) (at-test P s γ)) (observePair a)) (sym (E s γ))
      (by (numeral? (valueᴸ t γ)) (DrawsRight.numeral-right (valueᴸ t γ)))
      where
      by : (n : Maybe Nat) → ((j : Nat) → n ≡ just j → valueᴸ t γ ≡ numᴸ j) → At (route-for n (at-test P s γ)) (observePair (run P t s γ))
      by nothing  h = at-it λ t P ()
      by (just n) h = at-it λ t′ P′ q → let x , y = route-parts q in
        subst (λ P′ → observePair (run P t s γ) ≡ guard-at t′ P′) y (subst (λ t′ → observePair (run P t s γ) ≡ guard-at t′ (at-test P s γ)) x (DrawsRight.at-the-test P t n s γ (h n refl)))

  module _ (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (through : Through-route (route o s γ)) where

    private
      T = tree o s γ
      Ends = Exhausted (status (search m [] T))

      ends-at : (t : Nat) (P : Point) → route o s γ ≡ hints-for t P → Ends → Exhausted (status (search m [] (guard-at t P)))
      ends-at t P r = subst (λ T → Exhausted (status (search m [] T))) (At.is-guard (where-at o s γ) t P r)

    -- With the evidence of the sum's keys the shorter list knows every search that ends.
    sum-knows : Ends → snd (Short.ask-quick k m the-sum's o s γ) ≡ it-is exhausted
    sum-knows x = by (route o s γ) refl through (ShortRight.verdict-right k m the-sum's o s γ)
      where
      by : (r : Route) → route o s γ ≡ r → Through-route r → Right (snd (Short.quick k m the-sum's r T)) (search m [] T) → snd (Short.quick k m the-sum's r T) ≡ it-is exhausted
      by plain           _ _       _ = plainly (search m [] T) x
        where
        plainly : (o : Outcome (Nat × Nat)) → Exhausted (status o) → it-is (status o) ≡ it-is exhausted
        plainly (outcome _ exhausted) _ = refl
        plainly (outcome _ cut)       ()
      by (hints-for t P) r (e , h) g = trans (sym same) (settled-by (support P) m R (search m [] T)
          (fuel-is (support P) m (sum-paid t P m [] e (λ _ _ ()) h (ends-at t P r x))) x (subst (λ w → Right w (search m [] T)) (sym same) g))
        where
        R = report-on k m t P
        same = same-judge (just (support P)) m R (all-alike k m t P (just (support P)) (counts k m t P the-sum's))

    -- If the sum has the keys of all draws, every user does.
    module _ (used : Used-route (route o s γ)) where

      draws-know : Ends → snd (Short.ask-quick k m all-draws o s γ) ≡ it-is exhausted
      draws-know x = by (route o s γ) refl through used (ShortRight.verdict-right k m all-draws o s γ)
        where
        by : (r : Route) → route o s γ ≡ r → Through-route r → Used-route r → Right (snd (Short.quick k m all-draws r T)) (search m [] T) → snd (Short.quick k m all-draws r T) ≡ it-is exhausted
        by plain           _ _       _ _ = plainly (search m [] T) x
          where
          plainly : (o : Outcome (Nat × Nat)) → Exhausted (status o) → it-is (status o) ≡ it-is exhausted
          plainly (outcome _ exhausted) _ = refl
          plainly (outcome _ cut)       ()
        by (hints-for t P) r (e , h) u g = trans (sym same) (settled-by (keys-of P) m R (search m [] T)
            (fuel-is (keys-of P) m (draws-paid t P m [] e (λ _ _ ()) h u (ends-at t P r x))) x (subst (λ w → Right w (search m [] T)) (sym same) g))
          where
          R = report-on k m t P
          same = same-judge (just (keys-of P)) m R (all-alike k m t P (just (keys-of P)) (counts k m t P all-draws))

      CA19F-knows : Ends → snd (Draws.ask-quick k m o s γ) ≡ told-is exhausted
      CA19F-knows x = by (route o s γ) refl through used (DrawsRight.told-right k m o s γ)
        where
        by : (r : Route) → route o s γ ≡ r → Through-route r → Used-route r → DrawsRight.Right (snd (Draws.quick k m r T)) (search m [] T) → snd (Draws.quick k m r T) ≡ told-is exhausted
        by plain           _ _       _ _ = plainly (search m [] T) x
          where
          plainly : (o : Outcome (Nat × Nat)) → Exhausted (status o) → told-is (status o) ≡ told-is exhausted
          plainly (outcome _ exhausted) _ = refl
          plainly (outcome _ cut)       ()
        by (hints-for t P) r (e , h) u g = trans (sym same) (told-by ks m R (search m [] T)
            (fuel-is ks m (draws-paid t P m [] e (λ _ _ ()) h u (ends-at t P r x))) x (subst (λ w → DrawsRight.Right w (search m [] T)) (sym same) g))
          where
          ks = keys-of P
          R = Draws.report-at k m t P
          same : forget (judge-once (just ks) m R) ≡ status-known (size ks) (key ks) k R
          same = trans (cong forget (same-judge (just ks) m R (Copy.alike k m t P))) (Copy.same-says ks k R)

    -- So a status that isn't known is "cut", and no second search is needed to say so.
    unknown-is-cut : (w : Why) → snd (Short.ask-quick k m the-sum's o s γ) ≡ unknown w → status (search m [] T) ≡ cut
    unknown-is-cut w u = by (status (search m [] T)) refl
      where
      by : (c : Status) → status (search m [] T) ≡ c → c ≡ cut
      by cut       _ = refl
      by exhausted e = ⊥-elim (no (trans (sym u) (sum-knows (subst Exhausted (sym e) tt))))
        where
        no : unknown w ≡ it-is exhausted → ⊥
        no ()
