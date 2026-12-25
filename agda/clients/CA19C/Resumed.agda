{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19C, more fuel for a search that was cut. If each stopped path is replaced where
-- it stands, the result is the runtime's list for all the fuel at once. If what it finds
-- is put behind the earlier answers, the result is the same bag, and in general another
-- list.
module CA19C.Resumed where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst; each; _≅_; iso; id≅; _∘≅_; _⊎≅_; ∈-++)
open import Kics.Runtime using (search; answers)
open import CA13H.Language using (Problem)
open import CA15B.Program using (Lazy; Partial; none)
open import CA15B.Regions using (Path; answer; failure; waiting; paths; resume; each-++) renaming (onward to path-onward)
open import CA15B.Link using (Keys; Distinct; tree; agree-none)
open import CA15D.Rows using (map)
open import CA18C.Spec
open import CA18C.Regions
open import CA18C.Whole using (tagged-rows; resumed)
open import CA19C.Noted
open import CA19C.Linked

private variable
  A B C : Set

------------------------------------------------------------------------
-- In place

-- Search with fuel f, narrow, go on where the search stopped with g more, and read out:
-- the runtime's successes for f + g, narrowed and read out. By CA18C's `resumed`.
module _ (n k : Nat) (key : Keys n) (d : Distinct n key) (f g : Nat) (cs : Problem k) (t : Search n k) where

  in-place : each (each (map (narrow n k cs) (account n k f (none n) t)) (onward n k g)) (tagged-rows n k)
           ≡ narrow-then-read n k cs (answers (search (f + g) [] (tree n key (noted n (none n) t))))
  in-place = trans (cong (λ es → each es (tagged-rows n k)) (resumed n k f g cs (none n) t))
    (sym (snd (from-runtime n k key d (f + g) cs t)))

------------------------------------------------------------------------
-- Behind the others

private
  each-each : (f : A → List B) (g : B → List C) (xs : List A) → each (each xs f) g ≡ each xs (λ x → each (f x) g)
  each-each f g []       = refl
  each-each f g (x ∷ xs) = trans (each-++ (f x) (each xs f) g) (cong (each (f x) g ++_) (each-each f g xs))

  flip : {P Q : Set} → P ≅ Q → Q ≅ P
  flip e = iso (_≅_.from e) (_≅_.to e) (_≅_.to-from e) (_≅_.from-to e)

  assoc : {P Q R : Set} → (P ⊎ Q) ⊎ R ≅ P ⊎ (Q ⊎ R)
  assoc = iso (λ { (inl (inl p)) → inl p ; (inl (inr q)) → inr (inl q) ; (inr r) → inr (inr r) })
              (λ { (inl p) → inl (inl p) ; (inr (inl q)) → inl (inr q) ; (inr (inr r)) → inr r })
              (λ { (inl (inl p)) → refl ; (inl (inr q)) → refl ; (inr r) → refl })
              (λ { (inl p) → refl ; (inr (inl q)) → refl ; (inr (inr r)) → refl })

  swap : {P Q : Set} → P ⊎ Q ≅ Q ⊎ P
  swap = iso (λ { (inl p) → inr p ; (inr q) → inl q }) (λ { (inl q) → inr q ; (inr p) → inl p })
             (λ { (inl p) → refl ; (inr q) → refl }) (λ { (inl q) → refl ; (inr p) → refl })

  crossed : {P Q R S : Set} → (P ⊎ Q) ⊎ (R ⊎ S) ≅ (P ⊎ R) ⊎ (Q ⊎ S)
  crossed = assoc ∘≅ (id≅ ⊎≅ (flip assoc ∘≅ (swap ⊎≅ id≅) ∘≅ assoc)) ∘≅ flip assoc

  -- The successes of one path that goes on: its own, if it has ended, and the later ones
  one-onward : {n g : Nat} (e : Path n A) → successes (path-onward n g e) ≡ success e ++ later-of n g e
  one-onward (σ , answer a)  = refl
  one-onward (σ , failure)   = refl
  one-onward (σ , waiting u) = refl

  apart : (f g : A → List B) (xs : List A) {v : B} → v ∈ each xs (λ x → f x ++ g x) ≅ v ∈ (each xs f ++ each xs g)
  apart f g []       = id≅
  apart f g (x ∷ xs) = ∈-++ (f x ++ g x) ∘≅ (∈-++ (f x) ⊎≅ (apart f g xs ∘≅ ∈-++ (each xs f))) ∘≅ crossed
    ∘≅ flip (∈-++ (f x ++ each xs f) ∘≅ (∈-++ (f x) ⊎≅ ∈-++ (g x)))

  cong-each : (f g : A → List B) → ((x : A) → f x ≡ g x) → (xs : List A) → each xs f ≡ each xs g
  cong-each f g h []       = refl
  cong-each f g h (x ∷ xs) = trans (cong (_++ each xs f) (h x)) (cong (g x ++_) (cong-each f g h xs))

-- Path by path: what it had, and then what it finds later, before the next path
path-by-path : (n f g : Nat) (σ : Partial n) (t : Lazy n A)
            → successes (paths n (f + g) σ t) ≡ each (paths n f σ t) (λ e → success e ++ later-of n g e)
path-by-path n f g σ t = trans (cong successes (sym (resume n f g σ t))) (trans (each-each (path-onward n g) success (paths n f σ t))
  (cong-each _ _ (one-onward {n = n} {g}) (paths n f σ t)))

module _ (n : Nat) (key : Keys n) (d : Distinct n key) (f g : Nat) (t : Lazy n A) where

  -- Each success with its region, as often as in the runtime's list for all the fuel
  same-bag : {z : Success n A} → z ∈ appended n f g (none n) t ≅ z ∈ answers (search (f + g) [] (tree n key (noted n (none n) t)))
  same-bag {z} = subst (λ xs → z ∈ appended n f g (none n) t ≅ z ∈ xs) (sym (trans (cong answers (runtime-noted n key d (f + g) [] (none n) (agree-none n key) t)) (path-by-path n f g (none n) t)))
    (flip (apart success (later-of n g) (paths n f (none n) t)))
