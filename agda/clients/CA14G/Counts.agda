{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14G, what the two cost, counted in transitions and in subtrees that wait. The
-- counts are of the machines as defined; they aren't measurements of a program.
module CA14G.Counts where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA10E.Budgets using (≤-trans)
open import CA11F.Machine using (Item; item; length)
open import CA11F.Work using (cost; costC; total; +-assoc; +-mono; ≤-+)
open import CA14G.Machine using (Waiting; waits)
open import CA14G.Bands

private variable
  A : Set

private
  +-zero : (m : Nat) → m + 0 ≡ m
  +-zero zero    = refl
  +-zero (suc m) = cong suc (+-zero m)

  +-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
  +-suc zero    n = refl
  +-suc (suc m) n = cong suc (+-suc m n)

  +-comm : (m n : Nat) → m + n ≡ n + m
  +-comm zero    n = sym (+-zero n)
  +-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

  exchange : (a b c d : Nat) → (a + b) + (c + d) ≡ (a + c) + (b + d)
  exchange a b c d = trans (+-assoc a b (c + d)) (trans (cong (a +_)
    (trans (sym (+-assoc b c d)) (trans (cong (_+ d) (+-comm b c)) (+-assoc c b d)))) (sym (+-assoc a c (b + d))))

  total-++ : (j k : List (Item A)) → total (j ++ k) ≡ total j + total k
  total-++ []               k = refl
  total-++ (item n δ t ∷ j) k = trans (cong (cost n δ t +_) (total-++ j k)) (sym (+-assoc (cost n δ t) _ _))

  _⊕_ : {a b c d : Nat} → a ≡ c → b ≡ d → a + b ≡ c + d
  refl ⊕ refl = refl

------------------------------------------------------------------------
-- Keeping repeats nothing: the old round and the new one are together a search with the
-- new limit from the root. (The other machine pays that sum again in each round, see
-- `Repeated.advance-work`.)

no-repeat  : (n g : Nat) (δ : Decisions) (t : Tree A) → cost n δ t + total (sides g (defer n δ t)) ≡ cost (n + suc g) δ t
no-repeatC : (d : Maybe Bool) (n g : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → costC d n δ i l r + total (sides g (deferC d n δ i l r)) ≡ costC d (n + suc g) δ i l r
no-repeat n g δ (ret _)        = refl
no-repeat n g δ (choice i l r) = no-repeatC (decided i δ) n g δ i l r
no-repeat n g δ fail           = refl
no-repeatC (just false) n       g δ i l r = cong suc (no-repeat n g δ l)
no-repeatC (just true)  n       g δ i l r = cong suc (no-repeat n g δ r)
no-repeatC nothing      zero    g δ i l r = cong (λ m → suc (cost g _ l + m)) (+-zero (cost g _ r))
no-repeatC nothing      (suc n) g δ i l r = cong suc
  (trans (cong (cost n _ l + cost n _ r +_) (trans (cong total (sides-++ g (defer n _ l) (defer n _ r))) (total-++ (sides g (defer n _ l)) (sides g (defer n _ r)))))
    (trans (exchange (cost n _ l) (cost n _ r) _ _) (no-repeat n g _ l ⊕ no-repeat n g _ r)))

-- All rounds together, for any limits.
last-limit : Nat → List Nat → Nat
last-limit n []       = n
last-limit n (g ∷ gs) = last-limit (n + suc g) gs

module _ (δ : Decisions) (t : Tree A) where

  kept-work repeated-work : Nat → List Nat → Nat
  kept-work n []       = 0
  kept-work n (g ∷ gs) = total (sides g (defer n δ t)) + kept-work (n + suc g) gs
  repeated-work n []       = 0
  repeated-work n (g ∷ gs) = cost (n + suc g) δ t + repeated-work (n + suc g) gs

  keeping-costs : (n : Nat) (gs : List Nat) → cost n δ t + kept-work n gs ≡ cost (last-limit n gs) δ t
  keeping-costs n []       = +-zero (cost n δ t)
  keeping-costs n (g ∷ gs) = trans (sym (+-assoc (cost n δ t) _ _)) (trans (cong (_+ kept-work (n + suc g) gs) (no-repeat n g δ t)) (keeping-costs (n + suc g) gs))

  -- Beginning again costs at most as many whole searches with the last limit as there are
  -- rounds. `Controls.chain-repeats` is near it, so no better bound holds for all trees.
  cost-grows : (n g : Nat) → cost n δ t ≤ cost (n + g) δ t
  cost-grows n zero    = subst (λ m → cost n δ t ≤ cost m δ t) (sym (+-zero n)) (≤-refl (cost n δ t))
  cost-grows n (suc g) = subst (cost n δ t ≤_) (no-repeat n g δ t) (≤-+ (cost n δ t) _)

  times : Nat → Nat → Nat
  times zero    c = 0
  times (suc m) c = c + times m c

  private
    grows-to : (n : Nat) (gs : List Nat) → cost n δ t ≤ cost (last-limit n gs) δ t
    grows-to n []       = ≤-refl (cost n δ t)
    grows-to n (g ∷ gs) = ≤-trans (cost n δ t) (cost (n + suc g) δ t) _ (cost-grows n (suc g)) (grows-to (n + suc g) gs)

  repeating-costs : (n : Nat) (gs : List Nat) → cost n δ t + repeated-work n gs ≤ times (suc (length gs)) (cost (last-limit n gs) δ t)
  repeating-costs n gs = +-mono (cost n δ t) (repeated-work n gs) (cost (last-limit n gs) δ t) _ (grows-to n gs) (rest≤ n gs)
    where
    rest≤ : (n : Nat) (gs : List Nat) → repeated-work n gs ≤ times (length gs) (cost (last-limit n gs) δ t)
    rest≤ n []       = tt
    rest≤ n (g ∷ gs) = +-mono (cost (n + suc g) δ t) _ (cost (last-limit (n + suc g) gs) δ t) _ (grows-to (n + suc g) gs) (rest≤ (n + suc g) gs)

------------------------------------------------------------------------
-- How many choices can wait: no more than there are transitions so far, and no more than
-- 2^n. A complete tree has that many (`full-waits`).

power : Nat → Nat
power zero    = 1
power (suc n) = power n + power n

private
  length-++ : {B : Set} (xs ys : List B) → length (xs ++ ys) ≡ length xs + length ys
  length-++ []       ys = refl
  length-++ (_ ∷ xs) ys = cong suc (length-++ xs ys)

  one≤ : (n : Nat) → 1 ≤ power n
  one≤ zero    = tt
  one≤ (suc n) = ≤-trans 1 (power n) _ (one≤ n) (≤-+ (power n) (power n))

waiting≤cost  : (n : Nat) (δ : Decisions) (t : Tree A) → length (defer n δ t) ≤ cost n δ t
waiting≤costC : (d : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → length (deferC d n δ i l r) ≤ costC d n δ i l r
waiting≤cost n δ (ret _)        = tt
waiting≤cost n δ (choice i l r) = waiting≤costC (decided i δ) n δ i l r
waiting≤cost n δ fail           = tt
waiting≤costC (just false) n       δ i l r = ≤-suc (length (defer n δ l)) _ (waiting≤cost n δ l)
waiting≤costC (just true)  n       δ i l r = ≤-suc (length (defer n δ r)) _ (waiting≤cost n δ r)
waiting≤costC nothing      zero    δ i l r = tt
waiting≤costC nothing      (suc n) δ i l r = ≤-suc (length (defer n _ l ++ defer n _ r)) _
  (subst (_≤ cost n _ l + cost n _ r) (sym (length-++ (defer n _ l) (defer n _ r))) (+-mono (length (defer n _ l)) _ (cost n _ l) _ (waiting≤cost n _ l) (waiting≤cost n _ r)))

waiting≤power  : (n : Nat) (δ : Decisions) (t : Tree A) → length (defer n δ t) ≤ power n
waiting≤powerC : (d : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → length (deferC d n δ i l r) ≤ power n
waiting≤power n δ (ret _)        = tt
waiting≤power n δ (choice i l r) = waiting≤powerC (decided i δ) n δ i l r
waiting≤power n δ fail           = tt
waiting≤powerC (just false) n       δ i l r = waiting≤power n δ l
waiting≤powerC (just true)  n       δ i l r = waiting≤power n δ r
waiting≤powerC nothing      zero    δ i l r = tt
waiting≤powerC nothing      (suc n) δ i l r =
  subst (_≤ power n + power n) (sym (length-++ (defer n _ l) (defer n _ r))) (+-mono (length (defer n _ l)) _ (power n) _ (waiting≤power n _ l) (waiting≤power n _ r))
