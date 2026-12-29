{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33Q: the guide's declaration `joined`, searched after answers in the source's words.
-- With the answers translated into names, the outcome is the same at EVERY supply, and it's
-- what CA33B's loops give for what the answers leave of the two draws.
module CA33Q.Mapped where

open import Agda.Builtin.Nat using (_*_; _==_)
open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies using (Below; sides; below-left; below-right)
open import Kics.Types using (observePair)
open import CA10F.Closed using (Open)
open import CA31A.Stock using (joined-after)
open import CA31A.Same using (guide; joined-after-same)
open import CA32A.Exact using (joined-times)
open import CA32A.Loops using (verdict; _fits_; each≡)
open import CA11H.Direct using (when)
open import CA32A.Problems using (joined-price)
open import CA32B.Prices using (Price; the-draw; add; problem)
open import CA33A.Linked using (program)
open import CA33B.Draws using (Draw; rest; paths)
open import CA33B.Loops using (pairs-in; longest; by-loops)
open import CA33B.Search using (searched; result-of)
open import CA33Q.Names

------------------------------------------------------------------------
-- 1. Where the generated program puts its two draws, at any supply s. This is what the
-- translation of CA33A leaves visible: each draw is a call with a place of its own.

short-at long-at : Supply → Supply
short-at s = left (left (left s))
long-at s  = left (left (right (left s)))

draws-apart : (s : Supply) (i : ID) → Below (short-at s) i → Below (long-at s) i → ⊥
draws-apart s = sides (false ∷ []) (false ∷ false ∷ []) (left s)

tree-at : (s : Supply) (t b c : Nat) → Tree (Nat × Nat)
tree-at s t b c = observePair (program t b c s)

-- The translation of answers, for this program at the supply s
names-at : (s : Supply) (b c : Nat) → List Said → Decisions
names-at s b c = in-names (short-at s) (long-at s) (draws-apart s) b c

short-left long-left : List Said → Nat → Draw
short-left l = left-of (answer-to l short)
long-left l  = left-of (answer-to l long)

------------------------------------------------------------------------
-- 2. The program at s as a problem of CA32B. Agda compares the places of its calls.

private
  module _ (s : Supply) where
    p from-test in-price inner : Supply
    p = left s
    from-test = left (right (right (right p)))
    in-price  = left (right (right from-test))
    inner = left (right (right in-price))

    price : Price
    price = add (left (left (right (right in-price)))) (add (left (left (right inner))) the-draw (add (left (left (right (right (left (right inner)))))) the-draw the-draw)) the-draw

    same-tree : (t b c : Nat) → tree-at s t b c ≡ problem (short-at s) (long-at s) t b c (left (right (right p))) (left (left (right (right (right p))))) (left (left (right (right from-test)))) price
    same-tree t b c = refl

  same-pairs : {f g : Nat → Nat} → ((y : Nat) → f y ≡ g y) → (t : Nat) (dx dy : Draw) (fuel : Nat) → pairs-in f t dx dy fuel ≡ pairs-in g t dx dy fuel
  same-pairs h t dx dy fuel = each≡ (paths dx) λ { (x , p) → each≡ (paths dy) λ { (y , q) → cong (λ z → when ((p + q) fits fuel) (when (t == (x + z)) (one (x , y)))) (h y) } }

-- What a search with these answers returns. There is no supply in it.
expected : List Said → (t b c fuel : Nat) → Outcome (Nat × Nat)
expected l t b c fuel = outcome (pairs-in (4 *_) t (short-left l b) (long-left l c) fuel) (verdict (longest (short-left l b) (long-left l c) fits fuel))

module _ (l : List Said) (t b c fuel : Nat) where

  private
    rests : (s : Supply) → (rest (names-at s b c l) (short-at s) b ≡ short-left l b) × (rest (names-at s b c l) (long-at s) c ≡ long-left l c)
    rests s = rest-is-left b (short-at s) _ _ (found (short-at s) (long-at s) (draws-apart s) b c l short)
            , rest-is-left c (long-at s) _ _ (found (short-at s) (long-at s) (draws-apart s) b c l long)

    with-rests : {dx dx′ dy dy′ : Draw} → dx ≡ dx′ → dy ≡ dy′ → result-of joined-price t dx dy fuel ≡ result-of joined-price t dx′ dy′ fuel
    with-rests refl refl = refl

  -- The theorem
  mapped : (s : Supply) → search fuel (names-at s b c l) (tree-at s t b c) ≡ expected l t b c fuel
  mapped s =
    trans (cong (search fuel (names-at s b c l)) (same-tree s t b c))
    (trans (searched (short-at s) (long-at s) (draws-apart s) t b c (left (right (right (left s)))) (left (left (right (right (right (left s)))))) (left (left (right (right (from-test s))))) (price s) fuel (names-at s b c l))
    (trans (with-rests (fst (rests s)) (snd (rests s)))
    (trans (by-loops joined-price t (short-left l b) (long-left l c) fuel)
    (cong (λ xs → outcome xs (verdict (longest (short-left l b) (long-left l c) fits fuel))) (same-pairs joined-times t (short-left l b) (long-left l c) fuel)))))

  -- So answers in the source's words may be moved from one supply to another.
  any-two-supplies : (s s′ : Supply) → search fuel (names-at s b c l) (tree-at s t b c) ≡ search fuel (names-at s′ b c l) (tree-at s′ t b c)
  any-two-supplies s s′ = trans (mapped s) (sym (mapped s′))

  -- The guide's own call is at [], also through CA31A's certified offer.
  certified-mapped : (k : Nat) → joined-after k t b c fuel (names-at [] b c l) ≡ expected l t b c fuel
  certified-mapped k = trans (joined-after-same k t b c fuel (names-at [] b c l)) (mapped [])

  -- Whatever names a list has: where none of them is asked for, it's as if nothing had been said.
  unasked-here : (δ : Decisions) (s : Supply) → Open s δ → search fuel δ (tree-at s t b c) ≡ expected [] t b c fuel
  unasked-here δ s o =
    trans (cong (search fuel δ) (same-tree s t b c))
    (trans (searched (short-at s) (long-at s) (draws-apart s) t b c (left (right (right (left s)))) (left (left (right (right (right (left s)))))) (left (left (right (right (from-test s))))) (price s) fuel δ)
    (trans (with-rests (rest-is-left b (short-at s) δ (answer-to [] short) λ v i n → o i (up-short (named-below b (short-at s) v n)))
                       (rest-is-left c (long-at s) δ (answer-to [] long) λ v i n → o i (up-long (named-below c (long-at s) v n))))
    (trans (by-loops joined-price t (short-left [] b) (long-left [] c) fuel)
    (cong (λ xs → outcome xs (verdict (longest (short-left [] b) (long-left [] c) fits fuel))) (same-pairs joined-times t (short-left [] b) (long-left [] c) fuel)))))
    where
    up-short : {i : ID} → Below (short-at s) i → Below s i
    up-short q = below-left s (below-left (left s) (below-left (left (left s)) q))
    up-long : {i : ID} → Below (long-at s) i → Below s i
    up-long q = below-left s (below-right (left s) (below-left (right (left s)) (below-left (left (right (left s))) q)))
