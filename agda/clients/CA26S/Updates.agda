{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26S: an update for more fuel is right, for all worths, targets, bounds and fuels.
-- What the client had and what is new make the answers under the new fuel, in order.
module CA26S.Updates where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (outcome; answers; _≤_; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA11H.Workload using (tied; result)
open import CA13D.Arithmetic
open import CA13D.Draws using (ended)
open import CA13D.General using (size)
open import CA24G.Change using (is-request)
open import CA24G.Price using (price)
open import CA24G.Runs using (sift; front; end) renaming (rising to rising-front; falling to falling-end)
open import CA25L.Direction using (rises; falls)
open import CA25L.Draws using (request₂)
open import CA25L.Enumerate using (line₂)
open import CA25L.Right using (line₂-lists)
open import CA25L.Special using (unit-request)
open import CA26S.Line
open import CA26S.Points
open import CA26S.Right

private
  nothing-more : {A : Set} (vs : List A) → vs ++ [] ≡ vs
  nothing-more []       = refl
  nothing-more (v ∷ vs) = cong (v ∷_) (nothing-more vs)

  -- A front or an end of a stretch is a stretch, known by its size.
  front-is : (x y k j : Nat) (P : Nat × Nat → Bool) (a n : Nat) → front P (stretch x y k j a n) ≡ stretch x y k j a (size (front P (stretch x y k j a n)))
  front-is x y k j P a zero    = refl
  front-is x y k j P a (suc n) = by (P (point x y k j a))
    where
    by : (d : Bool) → choose d (point x y k j a ∷ front P (stretch x y k j (suc a) n)) [] ≡ stretch x y k j a (size (choose d (point x y k j a ∷ front P (stretch x y k j (suc a) n)) []))
    by true  = cong (point x y k j a ∷_) (front-is x y k j P (suc a) n)
    by false = refl

  End : (x y k j a n : Nat) → List (Nat × Nat) → Set
  End x y k j a n vs = (size vs ≤ n) × (vs ≡ stretch x y k j (a + (n - size vs)) (size vs))

  end-is : (x y k j : Nat) (P : Nat × Nat → Bool) (a n : Nat) → End x y k j a n (end P (stretch x y k j a n))
  end-is x y k j P a zero    = tt , refl
  end-is x y k j P a (suc n) = by (P (point x y k j a))
    where
    whole : (s : Nat) → s ≡ suc n → stretch x y k j a (suc n) ≡ stretch x y k j (a + (suc n - s)) s
    whole s q = trans (cong (stretch x y k j a) (sym q)) (cong (λ i → stretch x y k j i s) (sym (trans (cong (a +_) (trans (cong (suc n -_) q) (nothing-left n n (≤-refl n)))) (+-zero a))))
    later : End x y k j (suc a) n (end P (stretch x y k j (suc a) n)) → End x y k j a (suc n) (end P (stretch x y k j (suc a) n))
    later (l , q) = ≤-trans s n (suc n) l (more 1 n) , trans q (cong (λ i → stretch x y k j i s) (trans (sym (+-suc a (n - s))) (cong (a +_) (up n s l))))
      where
      s = size (end P (stretch x y k j (suc a) n))
      up : (n s : Nat) → s ≤ n → suc (n - s) ≡ suc n - s
      up n       zero    l = refl
      up (suc n) (suc s) l = up n s l
    by : (d : Bool) → End x y k j a (suc n) (choose d (stretch x y k j a (suc n)) (end P (stretch x y k j (suc a) n)))
    by true  = reflexive (stretch-size x y k j a (suc n)) , whole (size (stretch x y k j a (suc n))) (stretch-size x y k j a (suc n))
    by false = later (end-is x y k j P (suc a) n)

  -- More fuel finds no fewer.
  sift-more : (P Q : Nat × Nat → Bool) → ((v : Nat × Nat) → P v ≡ true → Q v ≡ true) → (vs : List (Nat × Nat)) → size (sift P vs) ≤ size (sift Q vs)
  sift-more P Q h []       = tt
  sift-more P Q h (v ∷ vs) = by (P v) refl
    where
    by : (d : Bool) → P v ≡ d → size (choose d (v ∷ sift P vs) (sift P vs)) ≤ size (choose (Q v) (v ∷ sift Q vs) (sift Q vs))
    by true  q = subst (λ z → suc (size (sift P vs)) ≤ size (choose z (v ∷ sift Q vs) (sift Q vs))) (sym (h v q)) (sift-more P Q h vs)
    by false q = on (Q v)
      where
      on : (z : Bool) → size (sift P vs) ≤ size (choose z (v ∷ sift Q vs) (sift Q vs))
      on true  = ≤-trans (size (sift P vs)) (size (sift Q vs)) (suc (size (sift Q vs))) (sift-more P Q h vs) (more 1 (size (sift Q vs)))
      on false = sift-more P Q h vs

  pass-more : (b c old new : Nat) → old ≤ new → (v : Nat × Nat) → passes b c old v ≡ true → passes b c new v ≡ true
  pass-more b c old new l v q = test-true (price b c v) new (≤-trans (price b c v) old new (subst (Means (price b c v) old) q (tested (price b c v) old)) l)

  whole-is : (b c fuel : Nat) (f : Found) → fst (pieces b c fuel f) ++ (fst (snd (pieces b c fuel f)) ++ snd (snd (pieces b c fuel f))) ≡ listed b c fuel f
  whole-is b c fuel none              = refl
  whole-is b c fuel (found _ _ _ _ _) = refl

------------------------------------------------------------------------
-- The slope follows from the worths.

module _ (e m k j : Nat) (w : suc k * suc e ≡ suc j * suc m) where

  private
    turn : (a b : Nat) → a * b ≡ b * a
    turn a zero    = none₀ a
      where
      none₀ : (a : Nat) → a * 0 ≡ 0
      none₀ zero    = refl
      none₀ (suc a) = none₀ a
    turn a (suc b) = trans (*-suc a b) (cong (a +_) (turn a b))

    grows : (a p q : Nat) → p ≤ q → a * p ≤ a * q
    grows a p q l = subst (a * p ≤_) (turn q a) (subst (_≤ q * a) (turn p a) (*-mono a p q l))

    smaller-step : (a p q : Nat) → suc p ≤ q → suc (p * suc a) ≤ q * suc a
    smaller-step a p q l = ≤-trans (suc (p * suc a)) (suc p * suc a) (q * suc a) (+-mono 1 (suc a) (p * suc a) (p * suc a) tt (≤-refl (p * suc a))) (*-mono (suc a) (suc p) q l)

  rising-is : (d : Nat) → suc k ≡ suc j + suc d → suc e ≤ m
  rising-is d s = by (m ≤ᵇ e) (tested m e)
    where
    by : (z : Bool) → Means m e z → suc e ≤ m
    by false l = l
    by true  l = ⊥-elim (never (suc j * suc m) (≤-trans (suc (suc j * suc m)) (suc (suc j * suc e)) (suc j * suc m) (grows (suc j) (suc m) (suc e) l)
      (subst (suc (suc j * suc e) ≤_) w (smaller-step e (suc j) (suc k) (subst (suc (suc j) ≤_) (sym s) (subst (_≤ suc j + suc d) (+-comm (suc j) 1) (+-mono (suc j) (suc j) 1 (suc d) (≤-refl (suc j)) tt)))))))

  falling-is : (d : Nat) → suc j ≡ suc k + suc d → suc m ≤ e
  falling-is d s = by (e ≤ᵇ m) (tested e m)
    where
    by : (z : Bool) → Means e m z → suc m ≤ e
    by false l = l
    by true  l = ⊥-elim (never (suc k * suc e) (≤-trans (suc (suc k * suc e)) (suc (suc k * suc m)) (suc k * suc e) (grows (suc k) (suc e) (suc m) l)
      (subst (suc (suc k * suc m) ≤_) (sym w) (smaller-step m (suc k) (suc j) (subst (suc (suc k) ≤_) (sym s) (subst (_≤ suc k + suc d) (+-comm (suc k) 1) (+-mono (suc k) (suc k) 1 (suc d) (≤-refl (suc k)) tt)))))))

------------------------------------------------------------------------
-- The updates

module _ (e m t b c old new : Nat) (l : old ≤ new) where

  private
    f₀ : Found
    f₀ = prepare e m t b c

    -- The answers of one fuel, for the prepared line in its form
    module Known (x y k j n : Nat) (is : prepare e m t b c ≡ found x y k j n) where

      F : Found
      F = found x y k j n

      sifted : (fuel : Nat) → listed b c fuel F ≡ sift (passes b c fuel) (line₂ e m t b c)
      sifted fuel = trans (cong (listed b c fuel) (sym is)) (listed-right e m t b c fuel)

      all-points : line₂ e m t b c ≡ stretch x y k j 0 (suc n)
      all-points = trans (sym (points-are e m t b c)) (cong points is)

      size-is : (fuel : Nat) → counted b c fuel F ≡ size (listed b c fuel F)
      size-is fuel = trans (cong (counted b c fuel) (sym is)) (trans (counted-right e m t b c fuel) (trans (cong (λ o → size (answers o)) (answers-right e m t b c fuel)) (cong (λ g → size (listed b c fuel g)) is)))

      no-fewer : counted b c old F ≤ counted b c new F
      no-fewer = subst (_≤ counted b c new F) (sym (trans (size-is old) (cong size (sifted old)))) (subst (size (sift (passes b c old) (line₂ e m t b c)) ≤_) (sym (trans (size-is new) (cong size (sifted new))))
        (sift-more (passes b c old) (passes b c new) (pass-more b c old new l) (line₂ e m t b c)))

      front-form : suc e ≤ m → (fuel : Nat) → listed b c fuel F ≡ stretch x y k j 0 (counted b c fuel F)
      front-form h fuel = trans q (trans (front-is x y k j (passes b c fuel) 0 (suc n)) (cong (stretch x y k j 0) (sym (trans (size-is fuel) (cong size q)))))
        where
        q : listed b c fuel F ≡ front (passes b c fuel) (stretch x y k j 0 (suc n))
        q = trans (sifted fuel) (trans (rising-front (price b c) fuel (line₂ e m t b c) (rises e m t b c h (line₂ e m t b c) (line₂-lists e m t b c))) (cong (front (passes b c fuel)) all-points))

      end-form : suc m ≤ e → (fuel : Nat) → (counted b c fuel F ≤ suc n) × (listed b c fuel F ≡ stretch x y k j (suc n - counted b c fuel F) (counted b c fuel F))
      end-form h fuel = subst (λ s → (s ≤ suc n) × (listed b c fuel F ≡ stretch x y k j (suc n - s) s)) (sym (trans (size-is fuel) (cong size q)))
        (fst (end-is x y k j (passes b c fuel) 0 (suc n)) , trans q (snd (end-is x y k j (passes b c fuel) 0 (suc n))))
        where
        q : listed b c fuel F ≡ end (passes b c fuel) (stretch x y k j 0 (suc n))
        q = trans (sifted fuel) (trans (falling-end (price b c) fuel (line₂ e m t b c) (falls e m t b c h (line₂ e m t b c) (line₂-lists e m t b c))) (cong (end (passes b c fuel)) all-points))

      p q : Nat
      p = counted b c old F
      q = counted b c new F

      rising-update : suc e ≤ m → listed b c old F ++ stretch x y k j p (q - p) ≡ listed b c new F
      rising-update h = trans (cong (_++ stretch x y k j p (q - p)) (front-form h old)) (trans (sym (stretch-++ x y k j 0 p (q - p)))
        (trans (cong (stretch x y k j 0) (restores q p no-fewer)) (sym (front-form h new))))

      falling-update : suc m ≤ e → stretch x y k j (suc n - q) (q - p) ++ listed b c old F ≡ listed b c new F
      falling-update h = trans (cong (stretch x y k j (suc n - q) (q - p) ++_) (trans (snd (end-form h old)) (cong (λ a → stretch x y k j a p) (sym place))))
        (trans (sym (stretch-++ x y k j (suc n - q) (q - p) p)) (trans (cong (stretch x y k j (suc n - q)) (trans (+-comm (q - p) p) (restores q p no-fewer))) (sym (snd (end-form h new)))))
        where
        place : (suc n - q) + (q - p) ≡ suc n - p
        place = +-cancel p (trans (arrange (p ∷ (suc n - q) ∷ (q - p) ∷ []) (# 0 ⊕ (# 1 ⊕ # 2)) ((# 0 ⊕ # 2) ⊕ # 1) refl)
          (trans (cong (_+ (suc n - q)) (restores q p no-fewer)) (trans (restores (suc n) q (fst (end-form h new))) (sym (restores (suc n) p (fst (end-form h old)))))))

    -- An end that passes stays, and one that passes only now is new.
    end-update : (v : Nat × Nat) → one-if (passes b c old v) v ++ fresh (passes b c old v) (passes b c new v) v ≡ one-if (passes b c new v) v
    end-update v = by (passes b c old v) refl
      where
      by : (d : Bool) → passes b c old v ≡ d → one-if d v ++ fresh d (passes b c new v) v ≡ one-if (passes b c new v) v
      by true  r = sym (cong (λ z → one-if z v) (pass-more b c old new l v r))
      by false r = refl

    middle-update : (x y k j n : Nat) → let held = λ fuel → choose ((2 + (b + c)) ≤ᵇ (fuel + (x + y))) n 0 in
                    stretch x y k j 1 (held old) ++ stretch x y k j (suc (held old)) (held new - held old) ≡ stretch x y k j 1 (held new)
    middle-update x y k j n = trans (sym (stretch-++ x y k j 1 (held old) (held new - held old))) (cong (stretch x y k j 1) (restores (held new) (held old) (by ((2 + (b + c)) ≤ᵇ (old + (x + y))) (tested (2 + (b + c)) (old + (x + y))))))
      where
      held : Nat → Nat
      held fuel = choose ((2 + (b + c)) ≤ᵇ (fuel + (x + y))) n 0
      by : (d : Bool) → Means (2 + (b + c)) (old + (x + y)) d → choose d n 0 ≤ held new
      by false r = tt
      by true  r = reflexive (sym (cong (λ d → choose d n 0) (test-true (2 + (b + c)) (new + (x + y)) (≤-trans (2 + (b + c)) (old + (x + y)) (new + (x + y)) r (+-mono old new (x + y) (x + y) l (≤-refl (x + y)))))))

    -- For a level price nothing is used but the tests, whatever the line is.
    level-update : (d x y k j n : Nat) → slope k j ≡ level d → merge (by-slope b c old new (level d) x y k j n) (pieces b c old (found x y k j n)) ≡ listed b c new (found x y k j n)
    level-update d x y k j zero    s = trans (cong (_++ []) (end-update (point x y k j 0))) refl
    level-update d x y k j (suc n) s = two (end-update (point x y k j 0)) (two middles (end-update (point x y k j (suc n))))
      where
      two : {us us′ vs vs′ : List (Nat × Nat)} → us ≡ us′ → vs ≡ vs′ → us ++ vs ≡ us′ ++ vs′
      two {us′ = us′} {vs = vs} q r = trans (cong (_++ vs) q) (cong (us′ ++_) r)
      held : Nat → Nat
      held fuel = choose ((2 + (b + c)) ≤ᵇ (fuel + (x + y))) n 0
      at-level : (fuel : Nat) → stretch x y k j (fst (inner (slope k j) (2 + (b + c)) (fuel + (x + y)) n)) (snd (inner (slope k j) (2 + (b + c)) (fuel + (x + y)) n)) ≡ stretch x y k j 1 (held fuel)
      at-level fuel = cong (λ w → stretch x y k j (fst (inner w (2 + (b + c)) (fuel + (x + y)) n)) (snd (inner w (2 + (b + c)) (fuel + (x + y)) n))) s
      middles = trans (cong (_++ stretch x y k j (suc (held old)) (held new - held old)) (at-level old)) (trans (middle-update x y k j n) (sym (at-level new)))

  -- For all worths
  update-right : merge (update b c old new f₀) (pieces b c old f₀) ≡ listed b c new f₀
  update-right = by f₀ refl (worth e m t b c)
    where
    by : (f : Found) → prepare e m t b c ≡ f → Worth e m t b c f → merge (update b c old new f) (pieces b c old f) ≡ listed b c new f
    by none              is w = refl
    by (found x y k j n) is w = on (slope k j) refl (slope-is k j)
      where
      open Known x y k j n is using (rising-update; falling-update)
      on : (s : Which) → slope k j ≡ s → Slopes k j s → merge (by-slope b c old new s x y k j n) (pieces b c old (found x y k j n)) ≡ listed b c new (found x y k j n)
      on (rising d)  q r = rising-update (rising-is e m k j w d r)
      on (falling d) q r = falling-update (falling-is e m k j w d r)
      on (level d)   q r = level-update d x y k j n q

  -- In terms of the draws
  update-answers : merge (update b c old new f₀) (pieces b c old f₀) ≡ answers (request₂ e m t b c new)
  update-answers = trans update-right (sym (cong answers (answers-right e m t b c new)))

-- The pieces are what the draws returned before.
pieces-answers : (e m t b c fuel : Nat) → fst (pieces b c fuel (prepare e m t b c)) ++ (fst (snd (pieces b c fuel (prepare e m t b c))) ++ snd (snd (pieces b c fuel (prepare e m t b c)))) ≡ answers (request₂ e m t b c fuel)
pieces-answers e m t b c fuel = trans (whole-is b c fuel (prepare e m t b c)) (sym (cong answers (answers-right e m t b c fuel)))

------------------------------------------------------------------------
-- The generated `change`: worths 1 and 2

change-listed : (t b c fuel : Nat) → result tied t b c fuel ≡ outcome (listed b c fuel (prepare 0 1 t b c)) (ended ((b + c) ≤ᵇ fuel))
change-listed t b c fuel = trans (is-request t b c fuel) (trans (sym (unit-request 1 t b c fuel)) (answers-right 0 1 t b c fuel))

change-counted : (t b c fuel : Nat) → counted b c fuel (prepare 0 1 t b c) ≡ size (answers (result tied t b c fuel))
change-counted t b c fuel = trans (counted-right 0 1 t b c fuel) (cong (λ o → size (answers o)) (trans (unit-request 1 t b c fuel) (sym (is-request t b c fuel))))
