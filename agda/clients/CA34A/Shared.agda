{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34A: why the questions about y are restricted. "When x is u, is y v?" looks like a
-- question of its own for each u, but two of them have the same name if v is as far below u in
-- both. The smallest pair is "x = 1, y = 1" and "x = 2, y = 2". No list of decisions, whichever
-- names it uses, can answer one and leave the other open.
module CA34A.Shared where

open import Agda.Builtin.Nat using (_-_)
open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import CA10F.Closed using (next)
open import CA10F.Exact using (≤-trans)
open import CA31A.Stock using (Answer; yes; no)
open import CA33B.Draws using (Draw; rest)
open import CA33Q.Names using (left-of; name; Named; named-small; one-question; the-name; is-named; rest-is-left)
open import CA34A.Bundle
open import CA34A.Asked

------------------------------------------------------------------------
-- 1. The questions that one would like to ask, and when two of them share a name

-- "When x is u, is y v?" The name comes from the realised bound u.
when-x-is : Supply → (u v : Nat) → Maybe ID
when-x-is s u v = name (y-at s) u v

shares : (s : Supply) (u v u′ v′ : Nat) {i : ID} → when-x-is s u v ≡ just i → when-x-is s u′ v′ ≡ just i → (u - v) ≡ (u′ - v′)
shares s u v u′ v′ {i} d e = deep-apart _ _ (y-at s) (trans (sym (named-deep u (y-at s) v (is-named u (y-at s) v i d))) (named-deep u′ (y-at s) v′ (is-named u′ (y-at s) v′ i e)))

-- Every name of the supported question serves all branches where x is more than k.
in-every-branch : (s : Supply) (k v : Nat) → when-x-is s (k + suc v) (suc v) ≡ key s 0 0 (y-below-x k)
in-every-branch s k v = the-name (k + suc v) (y-at s) (suc v) (deep-named k v (y-at s))

-- And no others: there y would be less than 1, and nobody asks about 0.
only-larger : (s : Supply) (k u v : Nat) → when-x-is s u v ≡ just (deep k (y-at s)) → (suc k ≤ u) × (v ≡ (u - k))
only-larger s k u v e = by-size u (y-at s) k v (is-named u (y-at s) v _ e)
  where
  by-size : (u : Nat) (s : Supply) (k v : Nat) → Named s u v (deep k s) → (suc k ≤ u) × (v ≡ (u - k))
  by-size (suc u) s zero    v n       = tt , one-question (suc u) s v (suc u) n (inl (refl , refl))
  by-size (suc u) s (suc k) v (inl (_ , e)) = ⊥-elim (never (deep-apart (suc k) 0 s e))
    where
    never : suc k ≡ 0 → ⊥
    never ()
  by-size (suc u) s (suc k) v (inr n) = by-size u (next s) k v n

-- So an answer is local to one branch only for the last question, in the branch of the largest x.
private
  between : (k u : Nat) → suc k ≤ u → u ≤ suc k → u ≡ suc k
  between zero    (suc zero) p q = refl
  between (suc k) (suc u)    p q = cong suc (between k u p q)

last-is-local : (s : Supply) (k u v : Nat) → u ≤ suc k → when-x-is s u v ≡ just (deep k (y-at s)) → u ≡ suc k
last-is-local s k u v p e = between k u (fst (only-larger s k u v e)) p

-- The smallest pair: a question needs u and v of 1 or more, and two branches need two u.
smallest : (s : Supply) → (when-x-is s 1 1 ≡ just (y-at s)) × (when-x-is s 2 2 ≡ just (y-at s))
smallest s = refl , refl

unasked : (s : Supply) (v : Nat) → when-x-is s 0 v ≡ nothing
unasked s v = refl

------------------------------------------------------------------------
-- 2. No list of decisions rules out y = 2 when x is 2, and nothing else. With b = 2 and c = 1:
--
--      target 7:  x, y, z = 2, 2, 0  gives (4 , 0)      and  1, 1, 1  gives (2 , 1)
--      target 3:  x, y, z = 2, 0, 0  gives (2 , 0)
--
-- One would want (2 , 1) alone for 7, and still (2 , 0) for 3.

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

  -- What was decided about the numbers 2 and 1 of a draw up to 2, and about 1 of one up to 1
  two : Maybe Bool → Maybe Bool → Nat → Maybe Bool
  two m n (suc (suc _)) = m
  two m n _             = n

  -- y's two questions, asked from x
  y-from : Maybe Bool → Maybe Bool → Nat → Nat → Maybe Bool
  y-from m n x v = first (x - v)
    where
    first : Nat → Maybe Bool
    first zero    = m
    first (suc _) = n

  found-at : Nat → (m₁ m₂ n₁ n₂ k : Maybe Bool) → Outcome (Nat × Nat)
  found-at t m₁ m₂ n₁ n₂ k = loops t (left-of (two m₁ m₂) 2) (λ x → left-of (y-from n₁ n₂ x) x) (left-of (λ _ → k) 1) 9

  only-2-1 only-2-0 : List (Nat × Nat) → Bool
  only-2-1 ((2 , 1) ∷ []) = true
  only-2-1 _              = false
  only-2-0 ((2 , 0) ∷ []) = true
  only-2-0 _              = false

  not-both : Bool → Bool → Bool
  not-both true true = false
  not-both _    _    = true

  fails : (m₁ m₂ n₁ n₂ k : Maybe Bool) → Bool
  fails m₁ m₂ n₁ n₂ k = not-both (only-2-1 (Outcome.answers (found-at 7 m₁ m₂ n₁ n₂ k))) (only-2-0 (Outcome.answers (found-at 3 m₁ m₂ n₁ n₂ k)))

  always-fails : (m₁ m₂ n₁ n₂ k : Maybe Bool) → fails m₁ m₂ n₁ n₂ k ≡ true
  always-fails m₁ m₂ n₁ n₂ k =
    is-all (λ k → fails m₁ m₂ n₁ n₂ k) (is-all (λ n₂ → all-three λ k → fails m₁ m₂ n₁ n₂ k) (is-all (λ n₁ → all-three λ n₂ → all-three λ k → fails m₁ m₂ n₁ n₂ k)
      (is-all (λ m₂ → all-three λ n₁ → all-three λ n₂ → all-three λ k → fails m₁ m₂ n₁ n₂ k) (is-all (λ m₁ → all-three λ m₂ → all-three λ n₁ → all-three λ n₂ → all-three λ k → fails m₁ m₂ n₁ n₂ k)
        refl m₁) m₂) n₁) n₂) k

no-branch-of-its-own : (s : Supply) (δ : Decisions)
  → Outcome.answers (search 9 δ (tree-at s 2 7 1)) ≡ (2 , 1) ∷ []
  → Outcome.answers (search 9 δ (tree-at s 2 3 1)) ≡ (2 , 0) ∷ [] → ⊥
no-branch-of-its-own s δ h₇ h₃ = absurd (trans (sym (always-fails m₁ m₂ n₁ n₂ k)) (both′ (cong only-2-1 (trans (sym (seen-as 7)) h₇)) (cong only-2-0 (trans (sym (seen-as 3)) h₃))))
  where
  m₁ m₂ n₁ n₂ k : Maybe Bool
  m₁ = decided (x-at s) δ
  m₂ = decided (next (x-at s)) δ
  n₁ = decided (y-at s) δ
  n₂ = decided (next (y-at s)) δ
  k  = decided (z-at s) δ

  absurd : true ≡ false → ⊥
  absurd ()
  both′ : {a b : Bool} → a ≡ true → b ≡ true → not-both a b ≡ false
  both′ refl refl = refl

  of-x : rest δ (x-at s) 2 ≡ left-of (two m₁ m₂) 2
  of-x = rest-is-left 2 (x-at s) δ (two m₁ m₂) λ { v i (inl (refl , refl)) → refl ; v i (inr (inl (refl , refl))) → refl }
  of-z : rest δ (z-at s) 1 ≡ left-of (λ _ → k) 1
  of-z = rest-is-left 1 (z-at s) δ (λ _ → k) λ { v i (inl (refl , refl)) → refl }

  -- x is at most 2, so only these three rests of y are looked at.
  pick : (Nat → Draw) → Nat → Draw
  pick d zero             = d 0
  pick d (suc zero)       = d 1
  pick d (suc (suc _))    = d 2

  up-to-2 : (t : Nat) (d : Nat → Draw) (a b : Maybe Bool) → loops t (left-of (two a b) 2) d (left-of (λ _ → k) 1) 9 ≡ loops t (left-of (two a b) 2) (pick d) (left-of (λ _ → k) 1) 9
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

  seen-as : (t : Nat) → Outcome.answers (search 9 δ (tree-at s 2 t 1)) ≡ Outcome.answers (found-at t m₁ m₂ n₁ n₂ k)
  seen-as t = cong Outcome.answers (trans (searched s 2 t 1 9 δ) (trans (loops≡ t 9 {dy = rest δ (y-at s)} of-x (λ _ → refl) of-z)
    (trans (up-to-2 t (rest δ (y-at s)) m₁ m₂) (trans (loops≡ t 9 {dx = left-of (two m₁ m₂) 2} {dz = left-of (λ _ → k) 1} refl picked refl) (sym (up-to-2 t (λ x → left-of (y-from n₁ n₂ x) x) m₁ m₂))))))
