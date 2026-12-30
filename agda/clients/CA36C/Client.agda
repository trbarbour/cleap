{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36C: the search with the preset that was found. Its outcome is that of the loops in which the
-- draw has the value taken out in every branch. If no preset says it, there is no outcome but a proof.
module CA36C.Client where

open import Agda.Builtin.Nat using (_-_; _==_)
open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import CA10F.Closed using (single)
open import CA11H.Closed using (only-if)
open import CA31A.Stock using (Answer) renaming (yes to says-yes; no to says-no)
open import CA33B.Draws using (Draw; fixed; ask; walk-rest)
open import CA35C.Asked
open import CA35C.Bounds using (Asked; in-range; Fits; settled-bound; only; after-one)
open import CA35C.Chain
open import CA36C.Kept
open import CA36C.Presets

------------------------------------------------------------------------
-- 1. What is wanted: the loops, with v taken out of the draw w

or-else : Draw → Maybe Draw → Draw
or-else d nothing  = d
or-else d (just e) = e

taken-out : Answers → Which → Nat → Which → Nat → Draw
taken-out l w v w′ m = by (same-draw w w′)
  where
  by : Dec (w ≡ w′) → Draw
  by (yes _) = or-else (left-by l w′ m) (drop v (left-by l w′ m))
  by (no _)  = left-by l w′ m

excluded : Answers → Which → Nat → (b t fuel : Nat) → Outcome (Nat × Nat)
excluded l w v b t fuel = loops t (taken-out l w v first b) (taken-out l w v second) (taken-out l w v third) fuel

-- A preset that says it gives that outcome, at every supply and fuel.
says-it : (l : Answers) (w : Which) (v b k : Nat) (a : Answer) → Expresses l w v b (k , a) → (s : Supply) (t fuel : Nat)
        → search fuel (names s b t (((w , k) , a) ∷ l)) (tree-at s b t) ≡ excluded l w v b t fuel
says-it l w v b k a h s t fuel = trans (derived (((w , k) , a) ∷ l) b t fuel s) (by w h)
  where
  out : (w : Which) (m : Nat) → Says l w v ((w , k) , a) m → left-by (((w , k) , a) ∷ l) w m ≡ or-else (left-by l w m) (drop v (left-by l w m))
  out w m e = sym (cong (or-else (left-by l w m)) e)
  by : (w : Which) → In-all (Says l w v ((w , k) , a)) l b w → expected (((w , k) , a) ∷ l) b t fuel ≡ excluded l w v b t fuel
  by first  h = cong (λ d → loops t d (left-by l second) (left-by l third) fuel) (out first b h)
  by second h = walk-offered _ fuel (left-by l first b) _ _ h λ x f e → cong (λ d → walk-rest f d λ y g → walk-rest g (left-by l third y) λ z _ → only-if t ((x + y) + z) (single (x , y))) (out second x e)
  by third  h = walk-offered _ fuel (left-by l first b) _ _ h λ x f hx → walk-offered _ f (left-by l second x) _ _ hx λ y g e →
    cong (λ d → walk-rest g d λ z _ → only-if t ((x + y) + z) (single (x , y))) (out third y e)

------------------------------------------------------------------------
-- 2. For a user

ask-without : (s : Supply) (l : Answers) (w : Which) (v b t fuel : Nat) → Maybe (Outcome (Nat × Nat))
ask-without s l w v b t fuel = by (decide l b w v)
  where
  by : Σ (Nat × Answer) (Expresses l w v b) ⊎ ((p : Nat × Answer) → Separates l w v b p) → Maybe (Outcome (Nat × Nat))
  by (inl ((k , a) , _)) = just (search fuel (names s b t (((w , k) , a) ∷ l)) (tree-at s b t))
  by (inr _)             = nothing

ask-right : (s : Supply) (l : Answers) (w : Which) (v b t fuel : Nat)
          → (ask-without s l w v b t fuel ≡ just (excluded l w v b t fuel)) ⊎ ((ask-without s l w v b t fuel ≡ nothing) × ((p : Nat × Answer) → Separates l w v b p))
ask-right s l w v b t fuel with decide l b w v
... | inl ((k , a) , h) = inl (cong just (says-it l w v b k a h s t fuel))
... | inr n             = inr (refl , n)

------------------------------------------------------------------------
-- 3. CA35C's restriction to one settled bound is inside. Where a "v isn't this" fits there, its own name
-- says it in every branch that is left, whatever the other answers are.

at-depth : (l : Answers) (w : Which) (v m : Nat) → 1 ≤ v → v ≤ m → (answer-to l w (m - v) ≡ just false → ⊥) → Says l w v ((w , (m - v)) , says-no) m
at-depth l w v m p h n = no-says _ _ v m p h (here (same-draw w w) ((m - v) ≟ (m - v)) refl refl) n λ u u< d → other u u< d (same-draw w w) ((m - suc u) ≟ (m - v))
  where
  here : (p : Dec (w ≡ w)) (q : Dec ((m - v) ≡ (m - v))) → w ≡ w → (m - v) ≡ (m - v) → if-both p q (just true) (answer-to l w (m - v)) ≡ just true
  here (yes _) (yes _) _ _ = refl
  here (yes _) (no n)  _ e = ⊥-elim (n e)
  here (no n)  _       e _ = ⊥-elim (n e)
  other : (u : Nat) → suc u ≤ m → (suc u ≡ v → ⊥) → (p : Dec (w ≡ w)) (q : Dec ((m - suc u) ≡ (m - v))) → answer-to l w (m - suc u) ≡ if-both p q (just true) (answer-to l w (m - suc u))
  other u u< d (yes _) (yes e) = ⊥-elim (d (one-depth m (suc u) v u< h e))
  other u u< d (yes _) (no _)  = refl
  other u u< d (no _)  _       = refl

private
  At : (Nat → Set) → Maybe Nat → Set
  At P (just m) = P m
  At P nothing  = ⊤

  only-one : {P : Nat → Set} {m : Nat} (d : Draw) → only d ≡ just m → P m → Offers P d
  only-one {P} (fixed v) e p = subst (At P) (sym e) p
  only-one     (ask _ _) ()

  the-one : {P : Nat → Set} {m : Nat} (l : Answers) (b : Nat) (w : Which) → settled-bound l b w ≡ just m → P m → In-all P l b w
  the-one {P} l b first e p = subst (At P) (sym e) p
  the-one l b second e    p = only-one (left-by l first b) e p
  the-one l b third  e    p = by (only (left-by l first b)) refl e
    where
    by : (r : Maybe Nat) → only (left-by l first b) ≡ r → after-one r (left-by l second) ≡ just _ → In-all _ l b third
    by nothing  _  ()
    by (just u) e₁ e₂ = only-one (left-by l first b) e₁ (only-one (left-by l second u) e₂ p)

one-bound : (l : Answers) (b : Nat) (w : Which) (v m : Nat) → Fits l b (in-range w m v says-no) → (answer-to l w (m - v) ≡ just false → ⊥)
          → Expresses l w v b ((m - v) , says-no)
one-bound l b w v m (e , p , h) n = the-one l b w e (at-depth l w v m p h n)
