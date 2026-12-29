{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33A: what the guide's declaration `joined` means, for ALL numbers t, b and c, and what
-- its search shows of that. Three statements that are easy to mix up:
--
--   source meaning   `joined-yields`   the declaration yields (x , y) exactly if x short pieces
--                                      and y long ones fill the run. No fuel, no list, no order.
--   the tree         `tree≅`           the same pairs, as ways through the tree that is searched
--   observation      `shown≅`          with some fuel: those of them whose questions fit in
--
-- The equation x + 4 * y = t is a result here. It comes from CA32A, which follows the search,
-- and goes back to the declaration through `Linked`.
module CA33A.Meaning where

open import Agda.Builtin.Nat using (_*_; _-_)
open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Link.Statement using (flip≅)
open import Meaning.Demand using (_yields_; nat; _⊗_)
open import Search.Certificate
open import CA31A.Stock using (joinedᴸ; ask; ask-joined)
open import CA31A.Same using (guide; joined-same)
open import CA32A.Loops using (filled-in; verdict; questions; _fits_)
open import CA32A.Exact using (Fills; In-time; every-fuel; finished; returned≅; at-most-once)
open import CA10F.Exact using (≤-prop)
open import CA33A.Linked

-- "The declaration `joined`, called with t, b and c, yields (x , y)"
Yields : (t b c x y : Nat) → Set
Yields t b c x y = _yields_ {nat ⊗ nat} (source-of t b c) (x , y)

------------------------------------------------------------------------
-- 1. The guide's search is CA32A's, whatever the budget of the solver.

module _ (t b c fuel : Nat) where

  guide-list : ask joinedᴸ t b c fuel ≡ outcome (filled-in (4 *_) t b c fuel) (verdict ((b + c) fits fuel))
  guide-list = trans (sym (joined-same 0 t b c fuel)) (every-fuel 0 t b c fuel)

  shown-by-numbers : (x y : Nat) → (x , y) ∈ answers (ask joinedᴸ t b c fuel) ≅ Fills t b c x y × In-time b c fuel x y
  shown-by-numbers x y = subst (λ o → (x , y) ∈ answers o ≅ Fills t b c x y × In-time b c fuel x y) (joined-same 0 t b c fuel) (returned≅ 0 t b c fuel x y)

------------------------------------------------------------------------
-- 2. The source meaning

private
  few : (m v : Nat) → questions m v ≤ m
  few m zero    = ≤-refl m
  few m (suc v) = less m v
    where
    less : (m v : Nat) → m - v ≤ m
    less m       zero    = ≤-refl m
    less zero    (suc v) = tt
    less (suc m) (suc v) = ≤-suc (m - v) m (less m v)

  plus : (k m l n : Nat) → k ≤ m → l ≤ n → (k + l) ≤ (m + n)
  plus zero    zero    l n p q = q
  plus zero    (suc m) l n p q = ≤-suc l (m + n) (plus zero m l n tt q)
  plus (suc k) (suc m) l n p q = plus k m l n p q

  -- With all the fuel that the draws can use, every pair is in time.
  in-the-end : (b c x y : Nat) → In-time b c (b + c) x y
  in-the-end b c x y = plus (questions b x) b (questions c y) c (few b x) (few c y)

  single-valued : {A B : Set} → A ≅ B → ((p q : B) → p ≡ q) → (d e : A) → d ≡ e
  single-valued i one d e = trans (sym (from-to i d)) (trans (cong (from i) (one (to i d) (to i e))) (from-to i e))

module _ (t b c x y : Nat) where

  private
    enough : Nat
    enough = b + c

    ended : Exhausted (status (ask joinedᴸ t b c enough))
    ended = subst (λ o → Exhausted (status o)) (trans (sym (finished 0 t b c enough (≤-refl enough))) (joined-same 0 t b c enough)) tt

    without-limit : Fills t b c x y × In-time b c enough x y ≅ Fills t b c x y
    without-limit = iso fst (λ p → p , in-the-end b c x y)
      (λ { (p , i) → cong (p ,_) (≤-prop (questions b x + questions c y) enough (in-the-end b c x y) i) }) (λ _ → refl)

  -- For every t, b and c: the declaration yields the pairs that fill the run, each in one way.
  joined-yields : Yields t b c x y ≅ Fills t b c x y
  joined-yields = (flip≅ (complete (certified t b c enough) ended) ∘≅ shown-by-numbers t b c enough x y) ∘≅ without-limit

  once : (d e : Yields t b c x y) → d ≡ e
  once = single-valued joined-yields one-proof
    where
    one-proof : (p q : Fills t b c x y) → p ≡ q
    one-proof (p , q , e) (p′ , q′ , e′) with ≤-prop x b p p′ | ≤-prop y c q q′ | unique _≟_ e e′
    ... | refl | refl | refl = refl

  -- The ways through the whole tree. No fuel here either.
  tree≅ : Derivation [] (guide joinedᴸ t b c) (x , y) ≅ Fills t b c x y
  tree≅ = flip≅ (translation-of t b c (x , y)) ∘≅ joined-yields

------------------------------------------------------------------------
-- 3. What a search shows of the source meaning, for every fuel

module _ (t b c fuel x y : Nat) where

  -- It shows a pair exactly if the declaration yields it and its questions fit into the fuel.
  shown≅ : (x , y) ∈ answers (ask joinedᴸ t b c fuel) ≅ Yields t b c x y × In-time b c fuel x y
  shown≅ = shown-by-numbers t b c fuel x y ∘≅ ×≅ (flip≅ (joined-yields t b c x y)) id≅

  -- The same for CA31A's certified call, with any budget k of the solver
  certified-shows≅ : (k : Nat) → (x , y) ∈ answers (ask-joined k t b c fuel) ≅ Yields t b c x y × In-time b c fuel x y
  certified-shows≅ k = subst (λ o → (x , y) ∈ answers o ≅ Yields t b c x y × In-time b c fuel x y) (sym (joined-same k t b c fuel)) shown≅

  -- By the link alone, without CA32A: what is shown is yielded, and an ended search shows all.
  by-the-link : ((x , y) ∈ answers (ask joinedᴸ t b c fuel) → Yields t b c x y)
              × (Exhausted (status (ask joinedᴸ t b c fuel)) → (x , y) ∈ answers (ask joinedᴸ t b c fuel) ≅ Yields t b c x y)
  by-the-link = source (certified t b c fuel) , λ e → complete (certified t b c fuel) e
