{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27H: how often a tree of sessions prices a block. A request that prices a block is
-- the first one on its line that needs it: below it the block is never priced again. So a
-- block is priced at most once for each line, and on a single line once.
module CA27H.Bound where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (Decisions ; _≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic
open import CA13D.General using (size)
open import CA14C.Program using (map)
open import CA19B.Plan hiding (none)
open import CA24I.Session
open import CA25G.Marked
open import CA25G.Once
open import CA25G.Right using (occurs ; priced-once)
open import CA27H.Forks

-- A measure of lists of marks: how many there are, or how often one of them occurs
record Measure (M : Set) : Set where
  field
    amount : List M → Nat
    empty  : amount [] ≡ 0
    joined : (is js : List M) → amount (is ++ js) ≡ amount is + amount js
open Measure

all-of : {M : Set} → Measure M
all-of = record { amount = size ; empty = refl ; joined = sizes }
  where
  sizes : {M : Set} (is js : List M) → size (is ++ js) ≡ size is + size js
  sizes []       js = refl
  sizes (i ∷ is) js = cong suc (sizes is js)

this-one : Nat → Measure Nat
this-one i = record { amount = occurs i ; empty = refl ; joined = sums }
  where
  sums : (is js : List Nat) → occurs i (is ++ js) ≡ occurs i is + occurs i js
  sums []       js = refl
  sums (j ∷ is) js = put _ refl (sums is js)
    where
    put : (one : Nat) → one + 0 ≡ occurs i (j ∷ []) → occurs i (is ++ js) ≡ occurs i is + occurs i js → one + occurs i (is ++ js) ≡ (one + occurs i is) + occurs i js
    put one _ e = trans (cong (one +_) e) (sym (+-assoc one (occurs i is) (occurs i js)))

private
  nothing-more : {B : Set} (xs : List B) → xs ++ [] ≡ xs
  nothing-more []       = refl
  nothing-more (x ∷ xs) = cong (x ∷_) (nothing-more xs)

  times-one : (n : Nat) → 1 * n ≡ n
  times-one n = +-zero n

  not-more : (n : Nat) → n ≤ at-least-one n
  not-more zero    = tt
  not-more (suc n) = ≤-refl (suc n)

  one-at-least : (n k : Nat) → k ≤ at-least-one n * k
  one-at-least zero    k = reflexive (sym (times-one k))
  one-at-least (suc n) k = subst (k ≤_) (+-comm (n * k) k) (more (n * k) k)

  *-less : (n m k : Nat) → n ≤ m → n * k ≤ m * k
  *-less n m k l = *-mono k n m l

  *-right : (n a b : Nat) → n * (a + b) ≡ n * a + n * b
  *-right zero    a b = refl
  *-right (suc n) a b = trans (cong ((a + b) +_) (*-right n a b)) (arrange (a ∷ b ∷ n * a ∷ n * b ∷ []) ((# 0 ⊕ # 1) ⊕ (# 2 ⊕ # 3)) ((# 0 ⊕ # 2) ⊕ (# 1 ⊕ # 3)) refl)

  *-split : (a b k : Nat) → (a + b) * k ≡ a * k + b * k
  *-split zero    b k = refl
  *-split (suc a) b k = trans (cong (k +_) (*-split a b k)) (sym (+-assoc k (a * k) (b * k)))

module _ {M A : Set} (f : Nat) (δ : Decisions) (w : Measure M) where

  open-now : Marked {M} {A} → Nat
  open-now S = amount w (open-marks S)

  -- One request: what it prices and what stays open are what was open.
  one-request : (r : Request) (S : Marked {M} {A}) → amount w (fst (answer′ f δ r S)) + open-now (snd (snd (answer′ f δ r S))) ≡ open-now S
  one-request r S = trans (sym (joined w (fst (answer′ f δ r S)) _)) (cong (amount w) (snd (answer-follows f δ r S)))

  -- If nothing is left open, a whole tree prices nothing.
  nothing-open : (fs : Forks) (S : Marked {M} {A}) → open-now S ≡ 0 → amount w (charges f δ fs S) ≡ 0
  nothing-open none                S e = empty w
  nothing-open (ask r below rest) S e = by (answer′ f δ r S) (one-request r S)
    where
    none-of : (a b : Nat) → a + b ≡ 0 → (a ≡ 0) × (b ≡ 0)
    none-of zero b e = refl , e
    by : (o : List M × (Reply A × Marked {M} {A})) → amount w (fst o) + open-now (snd (snd o)) ≡ open-now S → amount w (charge f δ below o ++ charges f δ rest S) ≡ 0
    by (is , a , S′) q = parts (none-of (amount w is) (open-now S′) (trans q e))
      where
      parts : (amount w is ≡ 0) × (open-now S′ ≡ 0) → amount w ((is ++ charges f δ below S′) ++ charges f δ rest S) ≡ 0
      parts (e₁ , e₂) = trans (joined w (is ++ charges f δ below S′) _) (trans (cong (_+ amount w (charges f δ rest S)) (trans (joined w is _) (cong (_+ amount w (charges f δ below S′)) e₁)))
        (trans (cong (_+ amount w (charges f δ rest S)) (nothing-open below S′ e₂)) (nothing-open rest S e)))

  -- The bound: once for each line, for all that was open before the fork
  by-lines : (fs : Forks) (S : Marked {M} {A}) → amount w (charges f δ fs S) ≤ ends fs * open-now S
  by-lines none                S = subst (_≤ 0) (sym (empty w)) tt
  by-lines (ask r below rest) S = by (answer′ f δ r S) (one-request r S)
    where
    n = at-least-one (ends below)
    by : (o : List M × (Reply A × Marked {M} {A})) → amount w (fst o) + open-now (snd (snd o)) ≡ open-now S → amount w (charge f δ below o ++ charges f δ rest S) ≤ (n + ends rest) * open-now S
    by (is , a , S′) q = subst (_≤ (n + ends rest) * open-now S) (sym (joined w (is ++ charges f δ below S′) _))
      (subst (amount w (is ++ charges f δ below S′) + amount w (charges f δ rest S) ≤_) (sym (*-split n (ends rest) (open-now S)))
        (+-mono (amount w (is ++ charges f δ below S′)) (n * open-now S) _ (ends rest * open-now S) here (by-lines rest S)))
      where
      here : amount w (is ++ charges f δ below S′) ≤ n * open-now S
      here = subst (_≤ n * open-now S) (sym (joined w is _)) (subst (amount w is + amount w (charges f δ below S′) ≤_) (trans (sym (*-right n (amount w is) (open-now S′))) (cong (n *_) q))
        (+-mono (amount w is) (n * amount w is) _ (n * open-now S′) (one-at-least (ends below) (amount w is))
          (≤-trans (amount w (charges f δ below S′)) (ends below * open-now S′) (n * open-now S′) (by-lines below S′) (*-less (ends below) n (open-now S′) (not-more (ends below))))))

  -- Requests beside each other add up, so the same ones k times cost k times as much.
  beside-adds : (fs gs : Forks) (S : Marked {M} {A}) → amount w (charges f δ (beside fs gs) S) ≡ amount w (charges f δ fs S) + amount w (charges f δ gs S)
  beside-adds none                gs S = cong (_+ amount w (charges f δ gs S)) (sym (empty w))
  beside-adds (ask r below rest) gs S = trans (joined w here _) (trans (cong (amount w here +_) (beside-adds rest gs S))
    (trans (sym (+-assoc (amount w here) _ _)) (cong (_+ amount w (charges f δ gs S)) (sym (joined w here _)))))
    where
    here = charge f δ below (answer′ f δ r S)

  fan-exact : (k : Nat) (fs : Forks) (S : Marked {M} {A}) → amount w (charges f δ (fan k fs none) S) ≡ k * amount w (charges f δ fs S)
  fan-exact zero    fs S = empty w
  fan-exact (suc k) fs S = trans (beside-adds fs (fan k fs none) S) (cong (amount w (charges f δ fs S) +_) (fan-exact k fs S))

------------------------------------------------------------------------
-- On a line the tree's account is step CA25G's.

module _ {M A : Set} (f : Nat) (δ : Decisions) where

  line-same : (rs : List Request) (S : Marked {M} {A}) → charges f δ (line rs) S ≡ all-notes (run f δ rs S)
  line-same []       S = refl
  line-same (r ∷ rs) S = by (answer′ f δ r S)
    where
    by : (o : List M × (Reply A × Marked {M} {A})) → charge f δ (line rs) o ++ [] ≡ all-notes (then f δ rs o)
    by (is , a , S′) = trans (nothing-more _) (cong (is ++_) (line-same rs S′))

  line-ends : (r : Request) (rs : List Request) → ends (line (r ∷ rs)) ≡ 1
  line-ends r []        = refl
  line-ends r (r′ ∷ rs) = trans (+-zero _) (cong at-least-one (line-ends r′ rs))

  -- What a request prices is priced nowhere below it.
  first-only : (r : Request) (below : Forks) (S : Marked {M} {A}) (w : Measure M) → amount w (open-marks S) ≤ 1
             → 1 ≤ amount w (fst (answer′ f δ r S)) → amount w (charges f δ below (snd (snd (answer′ f δ r S)))) ≡ 0
  first-only r below S w l k = by (answer′ f δ r S) (one-request f δ w r S) k
    where
    by : (o : List M × (Reply A × Marked {M} {A})) → amount w (fst o) + amount w (open-marks (snd (snd o))) ≡ amount w (open-marks S) → 1 ≤ amount w (fst o) → amount w (charges f δ below (snd (snd o))) ≡ 0
    by (is , a , S′) q k = nothing-open f δ w below S′ (none-left (amount w is) _ k (subst (_≤ 1) (sym q) l))
      where
      none-left : (a b : Nat) → 1 ≤ a → a + b ≤ 1 → b ≡ 0
      none-left (suc zero)    zero    k l = refl
      none-left (suc (suc a)) b       k ()
      none-left (suc zero)    (suc b) k ()

  -- After the status is known to be `exhausted` nothing is open, and every tree is free.
  Warm : Marked {M} {A} → Set
  Warm S = open-marks S ≡ []

  warm-free : (fs : Forks) (S : Marked {M} {A}) → Warm S → size (charges f δ fs S) ≡ 0
  warm-free fs S e = nothing-open f δ all-of fs S (cong size e)

  -- The cost of warming is charged too: it is what the one request prices.
  warm-first : (r : Request) (fs : Forks) (S : Marked {M} {A}) → Warm (snd (snd (answer′ f δ r S)))
             → size (charges f δ (ask r fs none) S) ≡ size (open-marks S)
  warm-first r fs S = by (answer′ f δ r S) (one-request f δ all-of r S)
    where
    by : (o : List M × (Reply A × Marked {M} {A})) → size (fst o) + size (open-marks (snd (snd o))) ≡ size (open-marks S) → Warm (snd (snd o)) → size (charge f δ fs o ++ []) ≡ size (open-marks S)
    by (is , a , S′) q e = trans (cong size (nothing-more (is ++ charges f δ fs S′))) (trans (joined all-of is _) (trans (cong (size is +_) (trans (warm-free fs S′ e) (sym (cong size e)))) q))

------------------------------------------------------------------------
-- For a plan just opened: each block at most once for each line

private
  one-if : Nat → Nat → Nat
  one-if i j = occurs i (j ∷ [])

  -- The marks from a on: none below a, and each once
  not-below : {B : Set} (i a : Nat) (βs : List B) → suc i ≤ a → occurs i (map fst (number-from a βs)) ≡ 0
  not-below i a []       l = refl
  not-below i a (β ∷ βs) l = trans (joined (this-one i) (a ∷ []) (map fst (number-from (suc a) βs))) (trans (cong (_+ occurs i (map fst (number-from (suc a) βs))) (other i a l)) (not-below i (suc a) βs (≤-trans (suc i) a (suc a) l (more 1 a))))
    where
    other : (i a : Nat) → suc i ≤ a → one-if i a ≡ 0
    other zero    (suc a) l = refl
    other (suc i) (suc a) l = other i a l

  each-once : {B : Set} (i a : Nat) (βs : List B) → occurs i (map fst (number-from a βs)) ≤ 1
  each-once i a []       = tt
  each-once i a (β ∷ βs) = subst (_≤ 1) (sym (joined (this-one i) (a ∷ []) (map fst (number-from (suc a) βs)))) (by (compare i a))
    where
    same : (a : Nat) → one-if a a ≡ 1
    same zero    = refl
    same (suc a) = same a
    compare : (i a : Nat) → (i ≡ a) ⊎ (one-if i a ≡ 0)
    compare zero    zero    = inl refl
    compare zero    (suc a) = inr refl
    compare (suc i) zero    = inr refl
    compare (suc i) (suc a) = up (compare i a)
      where
      up : (i ≡ a) ⊎ (one-if i a ≡ 0) → (suc i ≡ suc a) ⊎ (one-if i a ≡ 0)
      up (inl e) = inl (cong suc e)
      up (inr e) = inr e
    after = map fst (number-from (suc a) βs)
    by : (i ≡ a) ⊎ (one-if i a ≡ 0) → one-if i a + occurs i after ≤ 1
    by (inl e) = reflexive (trans (cong (one-if i a +_) (not-below i (suc a) βs (reflexive (cong suc e)))) (trans (+-zero (one-if i a)) (trans (cong (λ j → one-if j a) e) (same a))))
    by (inr e) = subst (λ n → n + occurs i after ≤ 1) (sym e) (each-once i (suc a) βs)

  up-to-one : (n k : Nat) → k ≤ 1 → n * k ≤ n
  up-to-one n k l = ≤-trans (n * k) (n * 1) n (subst (_≤ n * 1) (sym (turn n k)) (subst (k * n ≤_) (sym (trans (turn n 1) refl)) (*-mono n k 1 l))) (reflexive (trans (turn n 1) (+-zero n)))
    where
    turn : (a b : Nat) → a * b ≡ b * a
    turn zero    zero    = refl
    turn zero    (suc b) = turn zero b
    turn (suc a) b       = trans (cong (b +_) (turn a b)) (sym (*-suc′ b a))
      where
      *-suc′ : (b a : Nat) → b * suc a ≡ b + b * a
      *-suc′ = *-suc

module _ {A : Set} (f : Nat) (δ : Decisions) (p : Plan A) where

  block-by-lines : (fs : Forks) (i : Nat) → occurs i (charges f δ fs (open-marked p)) ≤ ends fs
  block-by-lines fs i = ≤-trans (occurs i (charges f δ fs (open-marked p))) (ends fs * occurs i (open-marks (open-marked p))) (ends fs) (by-lines f δ (this-one i) fs (open-marked p))
    (up-to-one (ends fs) _ (each-once i 0 (branches p)))

  -- On one line: once
  line-once : (rs : List Request) (i : Nat) → occurs i (charges f δ (line rs) (open-marked p)) ≤ 1
  line-once rs i = subst (λ is → occurs i is ≤ 1) (sym (line-same f δ rs (open-marked p))) (priced-once f δ p rs i)

  -- Below the request that prices it a block is never priced again.
  never-below : (r : Request) (below : Forks) (i : Nat) → 1 ≤ occurs i (fst (answer′ f δ r (open-marked p)))
              → occurs i (charges f δ below (snd (snd (answer′ f δ r (open-marked p))))) ≡ 0
  never-below r below i = first-only f δ r below (open-marked p) (this-one i) (each-once i 0 (branches p))

------------------------------------------------------------------------
-- The marks change no reply.

module _ {M A : Set} (f : Nat) (δ : Decisions) where

  replies-same : (fs : Forks) (S : Marked {M} {A}) → marked-replies f δ fs S ≡ tree-replies f δ fs (forget S)
  replies-same none               S = refl
  replies-same (ask r below rest) S = trans (cong (_++ marked-replies f δ rest S) (by (answer′ f δ r S) (answer f δ r (forget S)) (fst (answer-follows f δ r S))))
    (cong (tree-reply f δ below (answer f δ r (forget S)) ++_) (replies-same rest S))
    where
    by : (o : List M × (Reply A × Marked {M} {A})) (p : Reply A × Session {A}) → (fst (snd o) ≡ fst p) × (forget (snd (snd o)) ≡ snd p) → marked-reply f δ below o ≡ tree-reply f δ below p
    by (is , a , S′) (a′ , T) (e , e′) = trans (cong (_∷ marked-replies f δ below S′) e) (cong (a′ ∷_) (trans (replies-same below S′) (cong (tree-replies f δ below) e′)))
