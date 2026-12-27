{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25E, against CA23F, which asks once for each stopped block. The bounds from the prefixes
-- lie inside CA23F's for every covered plan. A block that CA23F gives w for has a win, and so has
-- one of its prefixes.
module CA25E.Against where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Tree ; Decisions ; decided ; Exhausted ; status ; search ; _≤_)
open import CA14C.Program using (Keys ; Bits ; Guards ; program ; map)
open import CA14C.Project using (size)
open import CA18D.Word using (need)
open import CA19B.Plan using (Plan ; block ; split ; tree ; Route)
open import CA19B.Table using (follow)
open import CA19B.Told using (solved)
open import CA20C.Ends
open import CA20C.Partition using (Covers ; CoversC)
open import CA20D.Account using (Item ; have ; wait ; held ; unsplit ; part ; settle ; left-to-pay ; told-by ; _▹_)
open import CA20D.InPlace using (runtime)
open import CA21E.Exact using (whole-power)
open import CA21E.Fates using (winning ; losing ; halting ; tally ; count)
open import CA22I.Bounds using (least ; most ; two^ ; if-true ; some ; feasible ; marked ; later ; checked-interval)
open import CA23F.Interval using (Bounds ; _to_ ; _⊕_ ; exactly ; all-rows ; per-row ; if-some ; tagged ; taggedC ; bounds-of ; sum) renaming (interval to asking ; least to low-end ; most to high-end)
open import CA23F.Numbers
open import CA23F.Sound using (Inside)
open import CA23F.Truth using (block-count)
open import CA25E.Prefixes
open import CA25E.Trees
open import CA25E.Exact

private variable
  A : Set

private
  two : {B C D : Set} (f : B → C → D) {b b′ : B} {c c′ : C} → b ≡ b′ → c ≡ c′ → f b c ≡ f b′ c′
  two f refl refl = refl

  inside-⊕ : (b b′ c c′ : Bounds) → Inside b c → Inside b′ c′ → Inside (b ⊕ b′) (c ⊕ c′)
  inside-⊕ (a to b) (a′ to b′) (c to d) (c′ to d′) (p , q) (p′ , q′) = ≤-plus c a c′ a′ p p′ , ≤-plus b d b′ d′ q q′

  map-++ : {B C : Set} (h : B → C) (xs ys : List B) → map h (xs ++ ys) ≡ map h xs ++ map h ys
  map-++ h []       ys = refl
  map-++ h (x ∷ xs) ys = cong (h x ∷_) (map-++ h xs ys)

module _ (m : Nat) (ws : Keys m) where

------------------------------------------------------------------------
-- 1. The sides of a split, and one block

  private
    sum-++ : (xs ys : List (Item A × Nat)) → sum m ws (xs ++ ys) ≡ sum m ws xs ⊕ sum m ws ys
    sum-++ []       ys = refl
    sum-++ (x ∷ xs) ys = trans (cong (bounds-of m ws x ⊕_) (sum-++ xs ys)) (two _to_ (sym (+-assoc (low-end (bounds-of m ws x)) _ _)) (sym (+-assoc (high-end (bounds-of m ws x)) _ _)))

    sum-one : (x : Item A × Nat) → sum m ws (x ∷ []) ≡ bounds-of m ws x
    sum-one x = two _to_ (+-zero _) (+-zero _)

    won-weights : (φ : Decisions → Bool) (δ : Decisions) (es : List (End A)) → least m ws δ (marked φ δ es) ≡ winning (tally m ws δ es)
    won-weights φ δ []                  = refl
    won-weights φ δ ((r , won _) ∷ es)  = plus (same-power (need m (follow δ r) ws)) (won-weights φ δ es)
    won-weights φ δ ((r , lost) ∷ es)   = won-weights φ δ es
    won-weights φ δ ((r , halted) ∷ es) = won-weights φ δ es

    not-all : (φ : Decisions → Bool) (δ : Decisions) (es : List (End A)) → total (high m ws φ) δ es ≤ winning (tally m ws δ es) + halting (tally m ws δ es)
    not-all φ δ []                  = tt
    not-all φ δ ((r , won _) ∷ es)  = subst (two^ k + total (high m ws φ) δ es ≤_) (sym (+-assoc _ (winning (tally m ws δ es)) (halting (tally m ws δ es))))
      (≤-plus (two^ k) _ (total (high m ws φ) δ es) _ (≤-same (same-power k)) (not-all φ δ es))
      where k = need m (follow δ r) ws
    not-all φ δ ((r , lost) ∷ es)   = not-all φ δ es
    not-all φ δ ((r , halted) ∷ es) = subst (if-true (φ (follow δ r)) (two^ k) + total (high m ws φ) δ es ≤_) turn
      (≤-plus (if-true (φ (follow δ r)) (two^ k)) (all-rows m ws (follow δ r)) (total (high m ws φ) δ es) (W + H) (cut-off (φ (follow δ r))) (not-all φ δ es))
      where
      k = need m (follow δ r) ws
      W = winning (tally m ws δ es)
      H = halting (tally m ws δ es)
      cut-off : (b : Bool) → if-true b (two^ k) ≤ all-rows m ws (follow δ r)
      cut-off true  = ≤-same (same-power k)
      cut-off false = tt
      turn : all-rows m ws (follow δ r) + (W + H) ≡ W + (all-rows m ws (follow δ r) + H)
      turn = trans (sym (+-assoc (all-rows m ws (follow δ r)) W H)) (trans (cong (_+ H) (+-comm (all-rows m ws (follow δ r)) W)) (+-assoc W _ H))

  module _ (f n : Nat) (δ : Decisions) (π : Route) (ks : Keys n) (gs : Guards n) (g : Bits n → A) (c : Covers m ws δ (program n ks gs g)) where

    private
      B = block n ks gs g
      t = program n ks gs g
      φ = feasible n ks gs
      w = per-row m ws n δ ks
      N = size (solved n δ ks gs) * w

    -- A finished block: both say the same number.
    paid-block : left-to-pay (need n δ ks) f ≡ nothing → interval m ws f δ B ≡ exactly N
    paid-block e = two _to_ (trans (low-is-least m ws f δ B done) sure-one) (trans (same-upper m ws f δ B) (trans (most-is-least m ws f δ B done) sure-one))
      where
      done : Exhausted (status (search f δ t))
      done = subst (λ o → Exhausted (status o)) (sym (runtime B f δ π)) (subst (λ o → Exhausted (status (told-by (settle o δ π n ks gs g)))) (sym e) tt)
      sure-one : fst (checked-interval m ws f δ B) ≡ N
      sure-one = trans (won-weights φ δ (ends f δ t)) (block-count m ws n f δ ks gs g e)

    -- Any block: at most all rows, at least one solution's weight if there is one, and 0 if there is none.
    within : Inside (interval m ws f δ B) (if-some (solved n δ ks gs) (w to all-rows m ws δ))
    within = go (solved n δ ks gs) refl
      where
      told : (φ δ ≡ true → Winnable δ t) × (Winnable δ t → φ δ ≡ true)
      told = asked-right n ks gs g δ
      high-is : upper m ws δ (walk m ws f δ B) ≡ total (high m ws φ) δ (ends f δ t)
      high-is = trans (same-upper m ws f δ B) (as-high m ws φ δ (ends f δ t))
      go : (xs : List (Bits n)) → solved n δ ks gs ≡ xs → Inside (interval m ws f δ B) (if-some xs (w to all-rows m ws δ))
      go []       e = tt , ≤-same (trans high-is (none-left m ws φ f δ t (λ ε _ → asked-right n ks gs g ε) λ x → no (trans (sym (cong some e)) (snd told x))))
        where
        no : false ≡ true → ⊥
        no ()
      go (_ ∷ xs) e = subst (w ≤_) (sym (as-low m ws φ w δ (ends f δ t))) (at-least m ws φ w f δ t (λ ε _ → asked-right n ks gs g ε) (block-wins-weigh m ws φ n δ ks gs g) (fst told (cong some e)))
        , subst (_≤ all-rows m ws δ) (sym high-is) (≤-trans (total (high m ws φ) δ (ends f δ t)) (W + H) (all-rows m ws δ) (not-all φ δ (ends f δ t)) (subst (W + H ≤_) (whole-power m ws δ t c f) (≤-plus W W H (L + H) (≤-refl W) (subst (H ≤_) (+-comm H L) (≤-more H L)))))
        where
        W = winning (count m ws f δ t)
        L = losing (count m ws f δ t)
        H = halting (count m ws f δ t)

------------------------------------------------------------------------
-- 2. Every plan

  inside-at : (f : Nat) (δ : Decisions) (π : Route) (p : Plan A) → Covers m ws δ (tree p) → Inside (interval m ws f δ p) (sum m ws (tagged m ws f δ π p))
  inside-at f δ π (block n ks gs g) c = go (left-to-pay (need n δ ks) f) refl
    where
    w = per-row m ws n δ ks
    go : (o : Maybe Nat) → left-to-pay (need n δ ks) f ≡ o → Inside (interval m ws f δ (block n ks gs g)) (sum m ws (map (_, w) (settle o δ π n ks gs g)))
    go nothing  e = subst (Inside (interval m ws f δ (block n ks gs g))) (sym (trans (sum-one (have (map g (solved n δ ks gs)) , w)) (cong (λ k → exactly (k * w)) (size-map g (solved n δ ks gs)))))
      (let q = paid-block f n δ π ks gs g c e in ≤-same (sym (cong low-end q)) , ≤-same (cong high-end q))
    go (just r) e = subst (Inside (interval m ws f δ (block n ks gs g))) (sym (sum-one (wait (held δ π (part n ks gs g r)) , w))) (within f n δ π ks gs g c)
  inside-at f δ π (split i p q) c = go (decided i δ) f c
    where
    go : (d : Maybe Bool) (f : Nat) → CoversC d m ws δ i (tree p) (tree q) → Inside (lower m ws δ (walkC m ws d f δ i p q) to upper m ws δ (walkC m ws d f δ i p q)) (sum m ws (taggedC m ws d f δ π i p q))
    go (just false) f       c           = inside-at f δ _ p c
    go (just true)  f       c           = inside-at f δ _ q c
    go nothing      zero    c           = tt , ≤-same (plus (same-power (need m δ ws)) refl)
    go nothing      (suc f) (_ , a , b) = subst (Inside Z) (sym (sum-++ (old p false) (old q true))) (subst (λ x → Inside x (sum m ws (old p false) ⊕ sum m ws (old q true)))
        (two _to_ (sym (lower-sides m ws δ i (new p false) (new q true))) (sym (trans (cong (most m ws δ) both-sides) (most-sides m ws δ i (map fst (new p false)) (map fst (new q true))))))
        (inside-⊕ (interval m ws f ((i , false) ∷ δ) p) (interval m ws f ((i , true) ∷ δ) q) (sum m ws (old p false)) (sum m ws (old q true)) (inside-at f _ _ p a) (inside-at f _ _ q b)))
      where
      Z = lower m ws δ (walkC m ws nothing (suc f) δ i p q) to upper m ws δ (walkC m ws nothing (suc f) δ i p q)
      new : Plan _ → Bool → List (Weighted _)
      new p b = walk m ws f ((i , b) ∷ δ) p
      old : Plan _ → Bool → List (Item _ × Nat)
      old p b = tagged m ws f ((i , b) ∷ δ) (π ▹ (i , b)) p
      both-sides : map fst (map (onward i false) (new p false) ++ map (onward i true) (new q true)) ≡ map (later i false) (map fst (new p false)) ++ map (later i true) (map fst (new q true))
      both-sides = trans (map-++ fst (map (onward i false) (new p false)) _) (two _++_ (onward-later m ws i false (new p false)) (onward-later m ws i true (new q true)))

  sharper : (f : Nat) (δ : Decisions) (p : Plan A) → Covers m ws δ (tree p) → Inside (interval m ws f δ p) (asking m ws f δ p)
  sharper f δ p c = inside-at f δ [] p c
