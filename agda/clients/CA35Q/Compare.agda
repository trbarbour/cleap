{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35Q: an exclusion in one branch, "if x is u, y isn't v", done in two ways. The preset is the
-- name that y = v has in the branch x = u, namely "y isn't x less (u - v)", and it acts in all branches.
-- The guard acts in the one branch. Both go through the settled client.
module CA35Q.Compare where

open import Agda.Builtin.Nat using (_-_; _==_)
open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst; each)
open import Kics.Runtime hiding (exact; run)
open import CA10F.Closed using (single)
open import CA11H.Direct using (when)
open import CA15E.Assignments using (Assignment)
open import CA28O.Way using (all-on)
import CA31B.Right as Settled
open import CA31B.Settle using (settle-tried)
open import CA31A.Stock using (no)
open import CA33B.Draws using (rest)
open import CA33Q.Names using (rest-is-left)
open import CA34A.Asked using (y-below-x; mapped; names-at) renaming (Said to Answers)
open import CA34A.Bundle using (weight; x-at; y-at; z-at; tree-at)
open import CA35A.Settling using (settled; settled-right)
open import CA35B.Guarded using (except-at)
open import CA35B.Language
open import CA35B.Rows
open import CA35B.Run using (row-search; filtered; on-xy; guard-is-filter; run-right)
open import CA35Q.Caller

preset : (u v : Nat) → Answers
preset u v = (y-below-x (u - v) , no) ∷ []

module _ (k : Nat) (p : Assignment) (s : Supply) where

  by-preset by-the-guard : (u v b t c fuel : Nat) → Outcome (Nat × Nat)
  by-preset    u v b t c fuel = settled b t c fuel s k p (preset u v)
  by-the-guard u v b t c fuel = settle-tried k fuel except-offer s (numbers b t c u v) [] p

------------------------------------------------------------------------
-- 1. The guard is right for all bounds and all exclusions.

private
  skip : {A : Set} {y : A} (xs : List A) {ys : List A} → xs ⊑ ys → xs ⊑ (y ∷ ys)
  skip []       h = tt
  skip (x ∷ xs) h = inr h

  sift-part : {A : Set} (p : A → Bool) (xs ys : List A) → xs ⊑ ys → sift p xs ⊑ sift p ys
  sift-part p []       ys       h             = tt
  sift-part p (x ∷ xs) []       h             = ⊥-elim h
  sift-part p (x ∷ xs) (y ∷ ys) (inr h)       = more (p y) (sift-part p (x ∷ xs) ys h)
    where
    more : (b : Bool) {zs : List _} → zs ⊑ sift p ys → zs ⊑ (when b (y ∷ []) ++ sift p ys)
    more true  {zs} h = skip zs h
    more false      h = h
  sift-part p (x ∷ xs) (y ∷ ys) (inl (e , h)) = subst (λ y → sift p (x ∷ xs) ⊑ sift p (y ∷ ys)) e (keep (p x) (sift-part p xs ys h))
    where
    keep : (b : Bool) → sift p xs ⊑ sift p ys → (when b (x ∷ []) ++ sift p xs) ⊑ (when b (x ∷ []) ++ sift p ys)
    keep true  h = inl (refl , h)
    keep false h = h

  shown-part : (xs ys : List Row) → xs ⊑ ys → each xs (λ r → shown r ∷ []) ⊑ each ys (λ r → shown r ∷ [])
  shown-part []       ys       h             = tt
  shown-part (x ∷ xs) []       h             = ⊥-elim h
  shown-part (x ∷ xs) (y ∷ ys) (inl (e , h)) = inl (cong shown e , shown-part xs ys h)
  shown-part (x ∷ xs) (y ∷ ys) (inr h)       = inr (shown-part (x ∷ xs) ys h)

  filtered-of : (p : Row → Bool) (rs : List Row) (o : Outcome Row) → Of rs o → Of (each (sift p rs) λ r → shown r ∷ []) (filtered p o)
  filtered-of p rs (outcome xs q) (of h a) = of (shown-part _ _ (sift-part p xs rs h)) λ e → cong (λ xs → each (sift p xs) λ r → shown r ∷ []) (a e)

  and-true : (a : Bool) → (a && true) ≡ a
  and-true true  = refl
  and-true false = refl

  sift≡ : {A : Set} {p q : A → Bool} → ((x : A) → p x ≡ q x) → (xs : List A) → sift p xs ≡ sift q xs
  sift≡ h []       = refl
  sift≡ {q = q} h (x ∷ xs) = trans (cong (λ b → when b (x ∷ []) ++ sift _ xs) (h x)) (cong (when (q x) (x ∷ []) ++_) (sift≡ h xs))

  open-draw : (s : Supply) (m : Nat) → nums (rest [] s m) ≡ down m
  open-draw s m = trans (cong nums (rest-is-left m s [] (λ _ → nothing) λ _ _ _ → refl)) (nums-open m)

  all-rows : (s : Supply) (b t c fuel : Nat) → Of (rows b t c) (row-search s b t c fuel [])
  all-rows s b t c fuel = subst (λ xs → Of xs (row-search s b t c fuel [])) same
    (rows-of t (rest [] (x-at s) b) (rest [] (y-at s)) (rest [] (z-at s) c) fuel (λ x y z → single (x , y , z)) (λ x y z → (x , y , z) ∷ []) λ x y z → of (⊑-self ((x , y , z) ∷ [])) λ _ → refl)
    where
    row : Nat → Nat → Nat → List Row
    row x y z = when (t == weight x y z) ((x , y , z) ∷ [])
    same : (each (nums (rest [] (x-at s) b)) λ x → each (nums (rest [] (y-at s) x)) λ y → each (nums (rest [] (z-at s) c)) (row x y)) ≡ rows b t c
    same = trans (cong (λ xs → each xs λ x → each (nums (rest [] (y-at s) x)) λ y → each (nums (rest [] (z-at s) c)) (row x y)) (open-draw (x-at s) b))
      (each≡ (down b) λ x → trans (cong (λ xs → each xs λ y → each (nums (rest [] (z-at s) c)) (row x y)) (open-draw (y-at s) x))
        (each≡ (down x) λ y → cong (λ xs → each xs (row x y)) (open-draw (z-at s) c)))

guard-right : (k : Nat) (p : Assignment) (s : Supply) (u v b t c fuel : Nat) → Of (wanted (meant (not-both u v ∷ [])) b t c) (by-the-guard k p s u v b t c fuel)
guard-right k p s u v b t c fuel = subst (Of (wanted (meant (not-both u v ∷ [])) b t c))
  (sym (trans (Settled.tried-settled k fuel except-offer s (numbers b t c u v) [] p) (guard-is-filter s b t c u v fuel [])))
  (subst (λ xs → Of (each xs λ r → shown r ∷ []) (filtered (on-xy (holds (not-both u v))) (row-search s b t c fuel []))) (sift≡ (λ r → sym (and-true _)) (rows b t c)) (filtered-of (on-xy (holds (not-both u v))) (rows b t c) (row-search s b t c fuel []) (all-rows s b t c fuel)))

------------------------------------------------------------------------
-- 2. Up to x = 1 the preset is right too. The only branch with a question about y is x = 1.

-- Names with a proof that they are exact, through the client
private
  named-right : (k : Nat) (p : Assignment) (s : Supply) (r : Request) (b : Nat) (n : Named (meant r) b) (t c fuel : Nat) → Of (wanted (meant r) b t c) (settled b t c fuel s k p (list n))
  named-right k p s r b n t c fuel = subst (Of (wanted (meant r) b t c)) (sym (trans (settled-right b t c fuel s k p (list n)) (sym (mapped (list n) b t c fuel s))))
    (run-right {r} {b} s (by-names n) t c fuel)

preset-right-at-1 : (k : Nat) (p : Assignment) (s : Supply) (t c fuel : Nat) → Of (wanted (meant (not-both 1 1 ∷ [])) 1 t c) (by-preset k p s 1 1 1 t c fuel)
preset-right-at-1 k p s = named-right k p s (not-both 1 1 ∷ []) 1 name
  where
  exactly : Fits (meant (not-both 1 1 ∷ [])) 1 (about-x (preset 1 1) 1) (about-y (preset 1 1))
  exactly zero          zero          _ _ = refl
  exactly zero          (suc y)       _ h = ⊥-elim h
  exactly (suc zero)    zero          _ _ = refl
  exactly (suc zero)    (suc zero)    _ _ = refl
  exactly (suc zero)    (suc (suc y)) _ h = ⊥-elim h
  exactly (suc (suc x)) y             h _ = ⊥-elim h
  name : Named (meant (not-both 1 1 ∷ [])) 1
  name = named (preset 1 1) exactly λ _ → refl

-- So two complete outcomes are the same rows.
agree-at-1 : (k : Nat) (p : Assignment) (s : Supply) (t c fuel : Nat) → Exhausted (status (by-preset k p s 1 1 1 t c fuel)) → Exhausted (status (by-the-guard k p s 1 1 1 t c fuel))
           → answers (by-preset k p s 1 1 1 t c fuel) ≡ answers (by-the-guard k p s 1 1 1 t c fuel)
agree-at-1 k p s t c fuel e e′ = trans (all (preset-right-at-1 k p s t c fuel) e) (sym (all (guard-right k p s 1 1 1 t c fuel) e′))

------------------------------------------------------------------------
-- 3. The smallest divergence. x is at most 2 and z is 0. For the targets below 4 the two agree on every
-- exclusion with 1 ≤ v ≤ u ≤ 2. At 4 they don't, for u = v = 2.

private
  P G : (u v t : Nat) → Outcome (Nat × Nat)
  P u v t = by-preset 9 all-on [] u v 2 t 0 9
  G u v t = by-the-guard 9 all-on [] u v 2 t 0 9

  All-three : ((u v : Nat) → Set) → Set
  All-three Q = Q 1 1 × Q 2 1 × Q 2 2

below-4 : All-three λ u v → (P u v 0 ≡ G u v 0) × (P u v 1 ≡ G u v 1) × (P u v 2 ≡ G u v 2) × (P u v 3 ≡ G u v 3)
below-4 = (refl , refl , refl , refl) , (refl , refl , refl , refl) , (refl , refl , refl , refl)

at-4 : (P 2 2 4 ≡ outcome [] exhausted) × (G 2 2 4 ≡ outcome ((2 , 0) ∷ []) exhausted) × (P 1 1 4 ≡ G 1 1 4) × (P 2 1 4 ≡ G 2 1 4)
at-4 = refl , refl , refl , refl

-- The other one that differs is u = v = 1, at target 7. The exclusion u = 2, v = 1 has a right name.
later-ones : (P 1 1 7 ≡ outcome [] exhausted) × (G 1 1 7 ≡ outcome ((4 , 0) ∷ []) exhausted) × (P 2 1 5 ≡ G 2 1 5) × (P 2 1 7 ≡ G 2 1 7)
later-ones = refl , refl , refl , refl
