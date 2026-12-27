{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25L, the two borders. If the first coin is worth 1, this is CA13D's request and
-- CA24G's line. If both are worth the same, it is the sum of two numbers, for a target
-- that this worth divides, and otherwise there is nothing.
module CA25L.Special where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (sound)
open import CA13D.Arithmetic
open import CA13D.Draws using (draw; matching; request; ended)
open import CA24G.Price using (line; line-to; line-from; line-ordered; price)
open import CA24G.Runs using (sift; within; front)
open import CA25L.Draws
open import CA25L.Direction
open import CA25L.Enumerate
open import CA25L.Right

private
  one-each : (x : Nat) → x * 1 ≡ x
  one-each zero    = refl
  one-each (suc x) = cong suc (one-each x)

  draw-same : {A : Set} (f n : Nat) (K L : Nat → Nat → Outcome A) → ((u g : Nat) → K u g ≡ L u g) → draw f n K ≡ draw f n L
  draw-same f       zero    K L h = h 0 f
  draw-same zero    (suc n) K L h = refl
  draw-same (suc f) (suc n) K L h = trans (cong (λ o → join o (draw f n K)) (h (suc n) f)) (cong (join (L (suc n) f)) (draw-same f n K L h))

------------------------------------------------------------------------
-- The first coin is worth 1.

unit-request : (m t b c fuel : Nat) → request₂ 0 m t b c fuel ≡ request m t b c fuel
unit-request m t b c fuel = draw-same fuel b _ _ λ x f → draw-same f c _ _ λ y _ → cong (λ n → matching t (n + y * suc m) (x , y)) (one-each x)

unit-line : (m t b c : Nat) → line₂ 0 m t b c ≡ line m t b c
unit-line m t b c = one-list 0 m t b c _ _ (line₂-lists 0 m t b c)
  (line-ordered m t b c , (λ v i → there v (line-to m t b c v i)) , λ v s → line-from m t b c v (back v s))
  where
  there : (v : Nat × Nat) → (fst v ≤ b) × (snd v ≤ c) × (fst v + snd v * suc m ≡ t) → Solves₂ 0 m t b c v
  there (x , y) (l , k , s) = l , k , trans (cong (_+ y * suc m) (one-each x)) s
  back : (v : Nat × Nat) → Solves₂ 0 m t b c v → (fst v ≤ b) × (snd v ≤ c) × (fst v + snd v * suc m ≡ t)
  back (x , y) (l , k , s) = l , k , trans (cong (_+ y * suc m) (sym (one-each x))) s

-- CA24G's theorem for the second coin worth 2 or more, as a case of this step's
unit-front : (p t b c fuel : Nat) → answers (request (suc p) t b c fuel) ≡ front (within (price b c) fuel) (line (suc p) t b c)
unit-front p t b c fuel = trans (cong answers (sym (unit-request (suc p) t b c fuel)))
  (trans (small-first 0 (suc p) t b c tt (line₂ 0 (suc p) t b c) (line₂-lists 0 (suc p) t b c) fuel) (cong (front (within (price b c) fuel)) (unit-line (suc p) t b c)))

------------------------------------------------------------------------
-- Both are worth the same.

private
  halves : (e x y : Nat) → amount e e x y ≡ (x + y) * suc e
  halves e x y = sym (*-plus x y (suc e))

  cancel : (e m n : Nat) → m * suc e ≡ n * suc e → m ≡ n
  cancel e zero    zero    q = refl
  cancel e zero    (suc n) ()
  cancel e (suc m) zero    ()
  cancel e (suc m) (suc n) q = cong suc (cancel e m n (+-cancel (suc e) q))

equal-line : (e r b c : Nat) → line₂ e e (r * suc e) b c ≡ line₂ 0 0 r b c
equal-line e r b c = one-list 0 0 r b c _ _ (fst lists , (λ v i → there v (fst (snd lists) v i)) , λ v s → snd (snd lists) v (back v s)) (line₂-lists 0 0 r b c)
  where
  lists = line₂-lists e e (r * suc e) b c
  there : (v : Nat × Nat) → Solves₂ e e (r * suc e) b c v → Solves₂ 0 0 r b c v
  there (x , y) (l , k , s) = l , k , trans (halves 0 x y) (trans (one-each (x + y)) (cancel e (x + y) r (trans (sym (halves e x y)) s)))
  back : (v : Nat × Nat) → Solves₂ 0 0 r b c v → Solves₂ e e (r * suc e) b c v
  back (x , y) (l , k , s) = l , k , trans (halves e x y) (cong (_* suc e) (trans (sym (one-each (x + y))) (trans (sym (halves 0 x y)) s)))

-- With the same draws, fuel by fuel
equal-request : (e r b c fuel : Nat) → request₂ e e (r * suc e) b c fuel ≡ request 0 r b c fuel
equal-request e r b c fuel = trans (any-worths e e (r * suc e) b c fuel)
  (trans (cong (λ vs → outcome (sift (within (price b c) fuel) vs) (ended ((b + c) ≤ᵇ fuel))) (equal-line e r b c))
  (trans (sym (any-worths 0 0 r b c fuel)) (unit-request 0 r b c fuel)))

equal-none : (e t b c : Nat) → ((r : Nat) → r * suc e ≡ t → ⊥) → line₂ e e t b c ≡ []
equal-none e t b c h = nothing-in (line₂ e e t b c) λ { (x , y) i → h (x + y) (trans (sym (halves e x y)) (snd (snd (fst (snd (line₂-lists e e t b c)) (x , y) i)))) }
  where
  nothing-in : (vs : List (Nat × Nat)) → ((v : Nat × Nat) → v ∈ vs → ⊥) → vs ≡ []
  nothing-in []       g = refl
  nothing-in (v ∷ vs) g = ⊥-elim (g v (inl refl))
