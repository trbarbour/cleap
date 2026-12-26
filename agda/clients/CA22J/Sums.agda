{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22J, two generated queries. In `sums` two numbers up to `n` are drawn on their own, and a
-- third one strictly below their sum. The third draw reads the keys of both again, and it fails
-- where both are 0. Everything introduced by `unquoteDecl` is GENERATED, on a private extension of the registry.
module CA22J.Sums where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Source
open import Kics.Runtime
open import Kics.Examples
open import Kics.Supplies using (Below ; siblings ; within ; _occurs-in_)
open import Link.Certify
open import Link.Read using (observe)
open import Meaning.Demand using (nat ; _⊗_)
open import Search.Programs using (numᴸ)
open import CA20L.Loose using (All-in ; in-numeral ; in-upTo ; in-tree)
open import CA20L.Product using (Separate) renaming (pair to pairs-of)
open import CA13A.Stream using (Stream ; decode)
open import CA22J.Continue
open import CA22J.Flow

under : Nat → Nat
under zero    = failure
under (suc n) = upTo n

sums : Nat → Pair
sums n = bind x ⇐ upTo n inn (bind y ⇐ fresh (upTo n) inn (bind s ⇐ x + y inn pair s (under s)))

-- The third draw is a coin that reads nothing of the other two.
tossed : Nat → Pair
tossed n = bind x ⇐ upTo n inn (bind y ⇐ fresh (upTo n) inn pair (x + y) coin)

unquoteDecl underᴸ underᴱ R-under = certify links (quote under) underᴸ underᴱ R-under
unquoteDecl sumsᴸ sumsᴱ R-sums = certify R-under (quote sums) sumsᴸ sumsᴱ R-sums
unquoteDecl tossedᴸ tossedᴱ R-tossed = certify R-sums (quote tossed) tossedᴸ tossedᴱ R-tossed

sums-tree : Nat → Tree (Nat × Nat)
sums-tree n = observe (nat ⊗ nat) (sumsᴸ [] (numᴸ n))

------------------------------------------------------------------------
-- The generated tree is that of the two draws and a continuation, for every bound.

first-draw second-draw sum : Nat → Natᴸ
first-draw  n = upToᴸ (left (left [])) (numᴸ n)
second-draw n = upToᴸ (left (left (right []))) (numᴸ n)
sum         n = _+ᴸ_ (left (left (right (right [])))) (first-draw n) (second-draw n)

first-tree second-tree : Nat → Tree Nat
first-tree  n = observeNat (first-draw n)
second-tree n = observeNat (second-draw n)

-- The third draw's tree is the same at every pair, so it is made once. The decisions of the place
-- say how the sum's own choices went.
third-tree : Nat → Tree Nat
third-tree n = observeNat (underᴸ (left (left (right (right (right (right [])))))) (sum n))

below-sum : Tree Nat → Nat × Nat → Tree (Nat × Nat)
below-sum r (a , b) = r >>=ᵀ λ c → ret (a + b , c)

third : Nat → Nat × Nat → Tree (Nat × Nat)
third n = below-sum (third-tree n)

private
  choices : {A : Set} {i : ID} {l l′ r r′ : Tree A} → l ≡ l′ → r ≡ r′ → choice i l r ≡ choice i l′ r′
  choices refl refl = refl

  mapped-then : {A B C : Set} (f : A → B) (g : B → Tree C) (t : Tree A) → ((t >>=ᵀ λ a → ret (f a)) >>=ᵀ g) ≡ (t >>=ᵀ λ a → g (f a))
  mapped-then f g (ret a)        = refl
  mapped-then f g (choice i l r) = choices (mapped-then f g l) (mapped-then f g r)
  mapped-then f g fail           = refl

  -- A generated sum is searched as its two terms are, one after the other.
  sum-then : {A : Set} (s : Supply) (x y : Natᴸ) (g : Nat → Tree A) → (observeNat (_+ᴸ_ s x y) >>=ᵀ g) ≡ (observeNat x >>=ᵀ λ a → observeNat y >>=ᵀ λ b → g (a + b))
  sum-then s zeroᴸ           y g = refl
  sum-then s (sucᴸ x)        y g = trans (mapped-then suc g (observeNat (_+ᴸ_ (left (left s)) x y)))
    (trans (sum-then (left (left s)) x y (λ a → g (suc a))) (sym (mapped-then suc (λ a → observeNat y >>=ᵀ λ b → g (a + b)) (observeNat x))))
  sum-then s (choiceᴺ i l r) y g = choices (sum-then s l y g) (sum-then s r y g)
  sum-then s failᴺ           y g = refl

split-sums : (n : Nat) → sums-tree n ≡ (pairs-of (first-tree n) (second-tree n) >>=ᵀ third n)
split-sums n = trans (sum-then (left (left (right (right [])))) (first-draw n) (second-draw n) (λ a → third-tree n >>=ᵀ λ c → ret (a , c)))
  (sym (pair-then (first-tree n) (second-tree n) (third n)))

-- `tossed` has the same two draws. Its third one is a coin with a key of its own.
tossed-tree : Nat → Tree (Nat × Nat)
tossed-tree n = observe (nat ⊗ nat) (tossedᴸ [] (numᴸ n))

toss : Nat × Nat → Tree (Nat × Nat)
toss (a , b) = observeNat (coinᴸ (left (left (right (right (right [])))))) >>=ᵀ λ c → ret (a + b , c)

split-tossed : (n : Nat) → tossed-tree n ≡ (pairs-of (first-tree n) (second-tree n) >>=ᵀ toss)
split-tossed n = trans (sum-then (left (left (right (right [])))) (first-draw n) (second-draw n) (λ a → observeNat (coinᴸ (left (left (right (right (right [])))))) >>=ᵀ λ c → ret (a , c)))
  (sym (pair-then (first-tree n) (second-tree n) toss))

-- The two draws have supplies on two sides of one place.
separate-sums : (n : Nat) → Separate (first-tree n) (second-tree n)
separate-sums n i o o′ = siblings []
  (in-tree (Below (left [])) (first-draw n) (in-upTo (Below (left [])) (left (left [])) (numᴸ n) (within (false ∷ []) (left [])) (in-numeral (Below (left [])) n)) i o)
  (in-tree (Below (right [])) (second-draw n) (in-upTo (Below (right [])) (left (left (right []))) (numᴸ n) (within (false ∷ false ∷ []) (right [])) (in-numeral (Below (right [])) n)) i o′)

------------------------------------------------------------------------
-- The query by the product: for every bound, all fuel and all decisions of a caller

sums-product : Nat → Nat → Decisions → Outcome (Nat × Nat)
sums-product p n δ = shareᴸ (third-tree p) λ r → continued (searching (below-sum r)) n δ (first-tree p) (second-tree p)

sums-right : (p n : Nat) (δ : Decisions) → sums-product p n δ ≡ search n δ (sums-tree p)
sums-right p n δ = trans (continued-right (searching (third p)) (third p) (λ _ _ _ _ → refl) (first-tree p) (second-tree p) (separate-sums p) n δ) (cong (search n δ) (sym (split-sums p)))

tossed-product : Nat → Nat → Decisions → Outcome (Nat × Nat)
tossed-product p n δ = continued (searching toss) n δ (first-tree p) (second-tree p)

tossed-right : (p n : Nat) (δ : Decisions) → tossed-product p n δ ≡ search n δ (tossed-tree p)
tossed-right p n δ = trans (continued-right (searching toss) toss (λ _ _ _ _ → refl) (first-tree p) (second-tree p) (separate-sums p) n δ) (cong (search n δ) (sym (split-tossed p)))

-- Both as streams
sums-flow tossed-flow : Nat → Nat → Decisions → Stream (Nat × Nat)
sums-flow   p n δ = shareᴸ (third-tree p) λ r → flowing (below-sum r) n δ (first-tree p) (second-tree p)
tossed-flow p n δ = flowing toss n δ (first-tree p) (second-tree p)

sums-flow-right : (p n : Nat) (δ : Decisions) → decode (sums-flow p n δ) ≡ search n δ (sums-tree p)
sums-flow-right p n δ = trans (flowing-right (third p) (first-tree p) (second-tree p) (separate-sums p) n δ) (cong (search n δ) (sym (split-sums p)))

tossed-flow-right : (p n : Nat) (δ : Decisions) → decode (tossed-flow p n δ) ≡ search n δ (tossed-tree p)
tossed-flow-right p n δ = trans (flowing-right toss (first-tree p) (second-tree p) (separate-sums p) n δ) (cong (search n δ) (sym (split-tossed p)))
