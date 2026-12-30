{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34Q: two branches that ask about y are too many. "y isn't 1", said of every branch as for
-- an independent draw, can't be given to the search of `bundle` at all, by CA34B's names or by any
-- others. The two branches are x = 1 and x = 2: in the first the question "is y 1?" has the name
-- that "is y 2?" has in the second.
module CA34Q.Fails where

open import Agda.Builtin.Nat using (_-_)
open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import CA10F.Closed using () renaming (next to next-of-upTo)
open import CA31A.Stock using (yes; no)
open import CA33B.Draws using (Draw; rest)
open import CA33Q.Names using (Said; said; short; long; left-of; rest-is-left)
open import CA34A.Asked using (loops≡)
open import CA34A.Bundle using (tree-at; x-at; y-at; loops; searched)
open import CA34B.Agree using (name-in)
open import CA34Q.Mapped
open import CA34Q.Separate

------------------------------------------------------------------------
-- 1. One name in the description of y's draw, two questions

one-name : (s : Supply) → (name-in (site-y s 2 7 0) 1 1 ≡ just (y-at s)) × (name-in (site-y s 2 7 0) 2 2 ≡ just (y-at s))
one-name s = refl , refl

-- The answer, and what is meant by it. Without z the rows are (x + y , 0), and x + 2y + 1 is paid:
-- 2 by x, y = 1, 0, 4 by 1, 1, and 7 by 2, 2.
not-1 : List Said
not-1 = said long 1 no ∷ []

meant : (as-meant not-1 2 2 0 9 ≡ outcome ((1 , 0) ∷ []) exhausted) × (as-meant not-1 2 4 0 9 ≡ outcome [] exhausted) × (as-meant not-1 2 7 0 9 ≡ outcome ((4 , 0) ∷ []) exhausted)
meant = refl , refl , refl

-- CA34B's names do one or the other, by the bound that they are given: with 1 the row of 2, 2 is
-- lost too, and with 2 the row of 1, 1 stays.
either-bound : (search 9 (separate-names [] 2 7 0 1 not-1) (tree-at [] 2 7 0) ≡ outcome [] exhausted)
             × (search 9 (separate-names [] 2 4 0 2 not-1) (tree-at [] 2 4 0) ≡ outcome ((2 , 0) ∷ []) exhausted)
either-bound = refl , refl

------------------------------------------------------------------------
-- 2. No list of decisions does what is meant for all three targets, at any supply. The proof goes
-- through the 81 states of the four questions, as in CA34A.Shared.

private
  all-three : (Maybe Bool → Bool) → Bool
  all-three P = P nothing && (P (just false) && P (just true))

  left-true : (a b : Bool) → (a && b) ≡ true → a ≡ true
  left-true true  b e = refl
  left-true false b e = e

  right-true : (a b : Bool) → (a && b) ≡ true → b ≡ true
  right-true true  b e = e
  right-true false b e = ⊥-elim (no-way e)
    where
    no-way : false ≡ true → ⊥
    no-way ()

  is-all : (P : Maybe Bool → Bool) → all-three P ≡ true → (m : Maybe Bool) → P m ≡ true
  is-all P e nothing      = left-true (P nothing) _ e
  is-all P e (just false) = left-true (P (just false)) _ (right-true (P nothing) _ e)
  is-all P e (just true)  = right-true (P (just false)) _ (right-true (P nothing) _ e)

  -- What was decided about x = 2 and x = 1, and about y's first and second question
  two : Maybe Bool → Maybe Bool → Nat → Maybe Bool
  two m n (suc (suc _)) = m
  two m n _             = n

  y-from : Maybe Bool → Maybe Bool → Nat → Nat → Maybe Bool
  y-from m n x v = first (x - v)
    where
    first : Nat → Maybe Bool
    first zero    = m
    first (suc _) = n

  found-at : Nat → (m₁ m₂ n₁ n₂ : Maybe Bool) → List (Nat × Nat)
  found-at t m₁ m₂ n₁ n₂ = Outcome.answers (loops t (left-of (two m₁ m₂) 2) (λ x → left-of (y-from n₁ n₂ x) x) (all-open 0) 9)

  is-none is-1-0 is-4-0 : List (Nat × Nat) → Bool
  is-none []             = true
  is-none _              = false
  is-1-0 ((1 , 0) ∷ []) = true
  is-1-0 _              = false
  is-4-0 ((4 , 0) ∷ []) = true
  is-4-0 _              = false

  not-all : Bool → Bool → Bool → Bool
  not-all true true true = false
  not-all _    _    _    = true

  fails : (m₁ m₂ n₁ n₂ : Maybe Bool) → Bool
  fails m₁ m₂ n₁ n₂ = not-all (is-1-0 (found-at 2 m₁ m₂ n₁ n₂)) (is-none (found-at 4 m₁ m₂ n₁ n₂)) (is-4-0 (found-at 7 m₁ m₂ n₁ n₂))

  always-fails : (m₁ m₂ n₁ n₂ : Maybe Bool) → fails m₁ m₂ n₁ n₂ ≡ true
  always-fails m₁ m₂ n₁ n₂ =
    is-all (λ n₂ → fails m₁ m₂ n₁ n₂) (is-all (λ n₁ → all-three λ n₂ → fails m₁ m₂ n₁ n₂)
      (is-all (λ m₂ → all-three λ n₁ → all-three λ n₂ → fails m₁ m₂ n₁ n₂) (is-all (λ m₁ → all-three λ m₂ → all-three λ n₁ → all-three λ n₂ → fails m₁ m₂ n₁ n₂)
        refl m₁) m₂) n₁) n₂

two-branches-fail : (s : Supply) (δ : Decisions) → ((t : Nat) → search 9 δ (tree-at s 2 t 0) ≡ as-meant not-1 2 t 0 9) → ⊥
two-branches-fail s δ h =
  absurd (trans (sym (always-fails m₁ m₂ n₁ n₂)) (all-hold (cong is-1-0 (as-found 2)) (cong is-none (as-found 4)) (cong is-4-0 (as-found 7))))
  where
  m₁ m₂ n₁ n₂ : Maybe Bool
  m₁ = decided (x-at s) δ
  m₂ = decided (next-of-upTo (x-at s)) δ
  n₁ = decided (y-at s) δ
  n₂ = decided (next-of-upTo (y-at s)) δ

  absurd : true ≡ false → ⊥
  absurd ()
  all-hold : {a b c : Bool} → a ≡ true → b ≡ true → c ≡ true → not-all a b c ≡ false
  all-hold refl refl refl = refl

  of-x : rest δ (x-at s) 2 ≡ left-of (two m₁ m₂) 2
  of-x = rest-is-left 2 (x-at s) δ (two m₁ m₂) λ { v i (inl (refl , refl)) → refl ; v i (inr (inl (refl , refl))) → refl }

  -- x is at most 2, so only these three rests of y are looked at.
  pick : (Nat → Draw) → Nat → Draw
  pick d zero          = d 0
  pick d (suc zero)    = d 1
  pick d (suc (suc _)) = d 2

  up-to-2 : (t : Nat) (d : Nat → Draw) (a b : Maybe Bool) → loops t (left-of (two a b) 2) d (all-open 0) 9 ≡ loops t (left-of (two a b) 2) (pick d) (all-open 0) 9
  up-to-2 t d nothing      nothing      = refl
  up-to-2 t d nothing      (just false) = refl
  up-to-2 t d nothing      (just true)  = refl
  up-to-2 t d (just false) b            = refl
  up-to-2 t d (just true)  nothing      = refl
  up-to-2 t d (just true)  (just false) = refl
  up-to-2 t d (just true)  (just true)  = refl

  picked : (x : Nat) → pick (rest δ (y-at s)) x ≡ pick (λ x → left-of (y-from n₁ n₂ x) x) x
  picked zero          = refl
  picked (suc zero)    = rest-is-left 1 (y-at s) δ (y-from n₁ n₂ 1) λ { v i (inl (refl , refl)) → refl }
  picked (suc (suc _)) = rest-is-left 2 (y-at s) δ (y-from n₁ n₂ 2) λ { v i (inl (refl , refl)) → refl ; v i (inr (inl (refl , refl))) → refl }

  as-found : (t : Nat) → found-at t m₁ m₂ n₁ n₂ ≡ Outcome.answers (as-meant not-1 2 t 0 9)
  as-found t = trans (sym (cong Outcome.answers (trans (searched s 2 t 0 9 δ) (trans (loops≡ t 9 {dz = all-open 0} {dy = rest δ (y-at s)} of-x (λ _ → refl) refl)
    (trans (up-to-2 t (rest δ (y-at s)) m₁ m₂) (trans (loops≡ t 9 {dx = left-of (two m₁ m₂) 2} {dz = all-open 0} refl picked refl) (sym (up-to-2 t (λ x → left-of (y-from n₁ n₂ x) x) m₁ m₂))))))))
    (cong Outcome.answers (h t))
