{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22D, the halted ends of CA20C's list, grouped. The ends that the waiting items stand
-- for, one item after the other, are all the halted ends, in the order of the search. An item
-- stands for 2^p of them, where p units of its block are paid.
module CA22D.Grouped where

open import Kics.Base
open import Kics.Bag using (each ; to ; ∈-++ ; sym ; trans ; cong ; subst)
open import Kics.Runtime
open import CA14C.Program
open import CA15C.Finite using (size)
open import CA18D.Word using (need)
open import CA19B.Plan
open import CA19B.Table using (follow ; power)
open import CA20C.Assign using (Named)
open import CA20C.Ends
open import CA20C.Partition using (Covers ; CoversC)
open import CA20D.Account
open import CA20D.Flat using (is-left ; map-++)
open import CA20D.InPlace using (++-assoc ; ++-nil ; each-++)
open import CA22D.Stands
open import CA22D.Priced

private variable
  A B : Set

private
  two : {A B C : Set} (f : A → B → C) {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
  two f refl refl = refl

  map-map : {C D : Set} (g : C → D) (h : B → C) (xs : List B) → map g (map h xs) ≡ map (λ x → g (h x)) xs
  map-map g h []       = refl
  map-map g h (x ∷ xs) = cong (g (h x) ∷_) (map-map g h xs)

  map-cong : {C : Set} (g h : B → C) → ((x : B) → g x ≡ h x) → (xs : List B) → map g xs ≡ map h xs
  map-cong g h e []       = refl
  map-cong g h e (x ∷ xs) = two _∷_ (e x) (map-cong g h e xs)

  size-map : {C : Set} (g : B → C) (xs : List B) → size (map g xs) ≡ size xs
  size-map g []       = refl
  size-map g (x ∷ xs) = cong suc (size-map g xs)

-- What is left to pay tells what was paid.
private
  Left : Nat → Nat → Maybe Nat → Set
  Left c f nothing  = ⊤
  Left c f (just m) = c ≡ f + suc m

  left-over : (c f : Nat) → Left c f (left-to-pay c f)
  left-over zero    f       = tt
  left-over (suc c) zero    = refl
  left-over (suc c) (suc f) = go (left-to-pay c f) (left-over c f)
    where
    go : (o : Maybe Nat) → Left c f o → Left (suc c) (suc f) o
    go nothing  _ = tt
    go (just _) e = cong suc e

  taken-off : (f m : Nat) → minus (f + m) m ≡ f
  taken-off f zero    = plus-zero f
    where
    plus-zero : (f : Nat) → f + 0 ≡ f
    plus-zero zero    = refl
    plus-zero (suc f) = cong suc (plus-zero f)
  taken-off f (suc m) = trans (cong (λ n → minus n (suc m)) (shift f m)) (taken-off f m)
    where
    shift : (f m : Nat) → f + suc m ≡ suc (f + m)
    shift zero    m = refl
    shift (suc f) m = cong suc (shift f m)

paid-back : (c f : Nat) {m : Nat} → left-to-pay c f ≡ just m → minus c (suc m) ≡ f
paid-back c f {m} e = trans (cong (λ c → minus c (suc m)) (subst (Left c f) e (left-over c f))) (taken-off f (suc m))

private
  owes : (c f : Nat) {m : Nat} → left-to-pay c f ≡ just m → owing c f ≡ true
  owes c f e = cong is-left e
  owes-not : (c f : Nat) → left-to-pay c f ≡ nothing → owing c f ≡ false
  owes-not c f e = cong is-left e

------------------------------------------------------------------------
-- The list of halted ends, item by item. `pre` is the end's route so far.

module _ {A : Set} (δ₀ : Decisions) where

  Under : Account A → List Route
  Under is = each (waiting is) (stands-for δ₀)

  private
    Drops : Decisions → Route → Route → Set
    Drops δ π pre = (r : Route) → drop-preset δ₀ (π ++ r) ≡ pre ++ drop-preset δ r

    on-preset : (δ : Decisions) (π pre : Route) (i : ID) (b : Bool) {c : Bool} → decided i δ ≡ just c → Drops δ π pre → Drops δ (π ▹ (i , b)) pre
    on-preset δ π pre i b u h r = trans (cong (drop-preset δ₀) (++-assoc π _ r)) (trans (h ((i , b) ∷ r)) (cong (λ m → pre ++ drop-presetC m δ i b r) u))

    on-open : (δ : Decisions) (π pre : Route) (i : ID) (b : Bool) → decided i δ ≡ nothing → Drops δ π pre → Drops ((i , b) ∷ δ) (π ▹ (i , b)) (pre ▹ (i , b))
    on-open δ π pre i b u h r = trans (cong (drop-preset δ₀) (++-assoc π _ r)) (trans (h ((i , b) ∷ r))
      (trans (cong (λ m → pre ++ drop-presetC m δ i b r) u) (sym (++-assoc pre _ _))))

    at-end : (δ : Decisions) (π pre : Route) → Drops δ π pre → drop-preset δ₀ π ≡ pre
    at-end δ π pre h = trans (cong (drop-preset δ₀) (sym (++-nil π))) (trans (h []) (++-nil pre))

    under-++ : (is js : Account A) → Under (is ++ js) ≡ Under is ++ Under js
    under-++ is js = trans (cong (λ hs → each hs (stands-for δ₀)) (each-++ is js waiting-in)) (each-++ (waiting is) _ (stands-for δ₀))

    behind-step : (pre : Route) (x : ID × Bool) (rs : List Route) → map (pre ++_) (map (x ∷_) rs) ≡ map ((pre ▹ x) ++_) rs
    behind-step pre x rs = trans (map-map (pre ++_) (x ∷_) rs) (map-cong _ _ (λ r → sym (++-assoc pre _ r)) rs)

  from-here : (p : Plan A) (f : Nat) (δ : Decisions) (π pre : Route) → Drops δ π pre → map (pre ++_) (halted-routes (ends f δ (tree p))) ≡ Under (account f δ π p)
  from-here (block n ks gs g) f δ π pre h = go (left-to-pay (need n δ ks) f) refl
    where
    t = tree (block n ks gs g)
    go : (m : Maybe Nat) → left-to-pay (need n δ ks) f ≡ m → map (pre ++_) (halted-routes (ends f δ t)) ≡ Under (settle m δ π n ks gs g)
    go nothing  e = cong (map (pre ++_)) (paid-ends (need n δ ks) f δ t (block-price n ks gs g δ) (owes-not (need n δ ks) f e))
    go (just m) e = trans (two (λ q k → map (q ++_) (halted-routes (ends k δ t))) (sym (at-end δ π pre h)) (sym (paid-back (need n δ ks) f e))) (sym (++-nil _))
  from-here (split i p q) f δ π pre h = go (decided i δ) refl f
    where
    go : (m : Maybe Bool) → decided i δ ≡ m → (f : Nat) → map (pre ++_) (halted-routes (endsC m f δ i (tree p) (tree q))) ≡ Under (accountC m f δ π i p q)
    go (just false) u f       = from-here p f δ _ pre (on-preset δ π pre i false u h)
    go (just true)  u f       = from-here q f δ _ pre (on-preset δ π pre i true u h)
    go nothing      u zero    = trans (cong (λ q → (q ++ []) ∷ []) (sym (at-end δ π pre h)))
      (sym (trans (++-nil _) (cong (λ m → map (drop-preset δ₀ π ++_) (halted-routes (endsC m 0 δ i (tree p) (tree q)))) u)))
    go nothing      u (suc f) = trans (cong (map (pre ++_)) (sides-halted i (ends f _ (tree p)) _)) (trans (map-++ (pre ++_) (map ((i , false) ∷_) (halted-routes (ends f _ (tree p)))) _)
      (trans (two _++_ (trans (behind-step pre (i , false) _) (from-here p f _ _ _ (on-open δ π pre i false u h))) (trans (behind-step pre (i , true) _) (from-here q f _ _ _ (on-open δ π pre i true u h))))
      (sym (under-++ (account f _ _ p) _))))

  -- From the root of the plan
  grouped : (p : Plan A) (f : Nat) → halted-routes (ends f δ₀ (tree p)) ≡ Under (account f δ₀ [] p)
  grouped p f = trans (sym (same _)) (from-here p f δ₀ [] [] (λ _ → refl))
    where
    same : (rs : List Route) → map ([] ++_) rs ≡ rs
    same []       = refl
    same (r ∷ rs) = cong (r ∷_) (same rs)

------------------------------------------------------------------------
-- What holds of each waiting item: its decisions are those of its route without the preset
-- steps, and every path of its plan halts, with 2^p ends for the p units that are paid.

  Whole : Held A → Set
  Whole h = (decisions h ≡ follow δ₀ (drop-preset δ₀ (position h)))
          × (All-halted (ends (paid-in h) (decisions h) (tree (plan-of (work h)))) × (size (ends (paid-in h) (decisions h) (tree (plan-of (work h)))) ≡ power (paid-in h)))

  private
    follow-▹ : (δ : Decisions) (r : Route) (x : ID × Bool) → follow δ (r ▹ x) ≡ x ∷ follow δ r
    follow-▹ δ []      x = refl
    follow-▹ δ (y ∷ r) x = follow-▹ (y ∷ δ) r x

    either-side : {P : Held A → Set} (is js : Account A) → ((h : Held A) → h ∈ waiting is → P h) → ((h : Held A) → h ∈ waiting js → P h) → (h : Held A) → h ∈ waiting (is ++ js) → P h
    either-side {P} is js l r h i = by (∈-++⁻ (waiting is) (subst (h ∈_) (each-++ is js waiting-in) i))
      where
      by : (h ∈ waiting is) ⊎ (h ∈ waiting js) → P h
      by (inl i) = l h i
      by (inr i) = r h i

    only : {P : Held A → Set} (k : Held A) → P k → (h : Held A) → h ∈ (k ∷ []) → P h
    only {P} k p h (inl e) = subst P e p

  whole-from : (p : Plan A) (f : Nat) (δ : Decisions) (π pre : Route) → Drops δ π pre → δ ≡ follow δ₀ pre → (h : Held A) → h ∈ waiting (account f δ π p) → Whole h
  whole-from (block n ks gs g) f δ π pre d s = go (left-to-pay (need n δ ks) f) refl
    where
    t = tree (block n ks gs g)
    go : (m : Maybe Nat) → left-to-pay (need n δ ks) f ≡ m → (h : Held A) → h ∈ waiting (settle m δ π n ks gs g) → Whole h
    go nothing  e h ()
    go (just m) e = only _ (trans s (cong (follow δ₀) (sym (at-end δ π pre d))) ,
      subst (λ k → All-halted (ends k δ t) × (size (ends k δ t) ≡ power k)) (sym (paid-back (need n δ ks) f e)) (unpaid-ends (need n δ ks) f δ t (block-price n ks gs g δ) (owes (need n δ ks) f e)))
  whole-from (split i p q) f δ π pre d s = go (decided i δ) refl f
    where
    go : (m : Maybe Bool) → decided i δ ≡ m → (f : Nat) → (h : Held A) → h ∈ waiting (accountC m f δ π i p q) → Whole h
    go (just false) u f       = whole-from p f δ _ pre (on-preset δ π pre i false u d) s
    go (just true)  u f       = whole-from q f δ _ pre (on-preset δ π pre i true u d) s
    go nothing      u zero    = only _ (trans s (cong (follow δ₀) (sym (at-end δ π pre d))) ,
      subst (λ m → All-halted (endsC m 0 δ i (tree p) (tree q)) × (size (endsC m 0 δ i (tree p) (tree q)) ≡ 1)) (sym u) ((refl , tt) , refl))
    go nothing      u (suc f) = either-side (account f _ _ p) _
      (whole-from p f _ _ (pre ▹ (i , false)) (on-open δ π pre i false u d) (trans (cong ((i , false) ∷_) s) (sym (follow-▹ δ₀ pre _))))
      (whole-from q f _ _ (pre ▹ (i , true)) (on-open δ π pre i true u d) (trans (cong ((i , true) ∷_) s) (sym (follow-▹ δ₀ pre _))))

  whole : (p : Plan A) (f : Nat) (h : Held A) → h ∈ waiting (account f δ₀ [] p) → Whole h
  whole p f = whole-from p f δ₀ [] [] (λ _ → refl) refl

  -- One item, 2^p halted ends
  how-many-ends : (h : Held A) → Whole h → size (stands-for δ₀ h) ≡ power (paid-in h)
  how-many-ends h (_ , a , s) = trans (size-map _ (prefixes h)) (trans (size-halted _ a) s)
