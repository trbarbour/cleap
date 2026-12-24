{-# OPTIONS --safe --cubical-compatible #-}

-- What the lookups of the generated query cost in the model: for every number and
-- every fuel, so on cuts too.
module CA10C.Formula where

open import Kics.Base
open import Kics.Bag
open import Kics.Examples
open import Kics.Runtime
open import Kics.Types
open import Kics.Lift using (length)
open import Search.Programs using (up-to; tree; numᴸ)
open import Agda.Builtin.Nat using (_*_)
open import CA10C.Count
open import CA10C.Chains
open import CA10C.Fresh using (length-prefix; module Prefix)
open import CA10C.Polynomials

------------------------------------------------------------------------
-- The tree of the generated `upToᴸ` is the chain of the words `prefix`. That each
-- step puts `01` in front isn't assumed: `refl` compares it with the generated equation.

numeral : (n : Nat) → observeNat (numᴸ n) ≡ ret n
numeral zero    = refl
numeral (suc n) rewrite numeral n = refl

nested-length : (p : Steps) (d : Nat) (i : ID) (n : Nat) → length (nested p d i n) ≡ n
nested-length p d i zero    = refl
nested-length p d i (suc n) =
  cong suc (trans (cong length (nested-step (p d) p (suc d) i n)) (nested-length p (suc d) (fst (p d) ∷ snd (p d) ∷ i) n))

generated-chain : (d : Nat) (s : Supply) (n : Nat) → observeNat (upToᴸ s (numᴸ n)) ≡ chain (nested always d s n)
generated-chain d s zero    = refl
generated-chain d s (suc n)
  rewrite numeral n | generated-chain (suc d) (left (right s)) n | nested-length always (suc d) (left (right s)) n = refl

nested-prefix : (d n : Nat) → nested always d (prefix d) n ≡ along prefix d n
nested-prefix d zero    = refl
nested-prefix d (suc n) = cong (prefix d ∷_) (nested-prefix (suc d) n)

query-chain : (n : Nat) → tree (up-to n) ≡ chain (along prefix 0 n)
query-chain n = trans (generated-chain 0 (left []) n) (cong chain (nested-prefix 0 n))

-- So the whole outcome is the enumeration that runs as a control.
query-outcome : (f n : Nat) → search f [] (tree (up-to n)) ≡ countdown f n
query-outcome f n = trans (cong (search f []) (query-chain n)) (Prefix.outcome-of f n)

------------------------------------------------------------------------
-- One comparison, and one lookup

-- An earlier word is passed over whole, and the comparison ends at its end.
comparison : (j d : Nat) → suc j ≤ d → sameIDᶜ (prefix d) (prefix j) ≡ (cost 0 (odd j) 1 , false)
comparison zero    (suc d) _ = refl
comparison (suc j) (suc d) p rewrite comparison j d p = refl

-- The store at depth `d`, on the path that has gone right each time.
past : Nat → Decisions
past zero    = []
past (suc d) = (prefix d , true) ∷ past d

square : Nat → Nat
square zero    = 0
square (suc d) = odd d + square d

lower : (e d : Nat) → suc e ≤ d → e ≤ d
lower zero    d       _ = tt
lower (suc e) (suc d) p = lower e d p

lookup : (e d : Nat) → e ≤ d → decidedᶜ (prefix d) (past e) ≡ (cost e (square e) e , nothing)
lookup zero    d _ = refl
lookup (suc e) d p
  rewrite comparison e d p | lookup e d (lower e d p) = refl

------------------------------------------------------------------------
-- The whole search. There is one lookup at each depth that is reached, and on a cut
-- the last one is that of the choice for which there is no fuel.

lookups : Nat → Nat → Nat
lookups zero    f       = 0
lookups (suc n) zero    = 1
lookups (suc n) (suc f) = suc (lookups n f)

onward : Nat → Nat → Cost
onward d zero    = free
onward d (suc m) = cost d (square d) d ⊕ onward (suc d) m

⊕-free : (c : Cost) → c ⊕ free ≡ c
⊕-free (cost a b c) rewrite +-zero a | +-zero b | +-zero c = refl

cost-from : (n f d : Nat) → fst (searchᶜ f (past d) (chain (along prefix d n))) ≡ onward d (lookups n f)
cost-from zero    f       d = refl
cost-from (suc n) zero    d rewrite lookup d d (≤-refl d) = refl
cost-from (suc n) (suc f) d rewrite lookup d d (≤-refl d) =
  cong (cost d (square d) d ⊕_) (cost-from n f (suc d))

-- The sums over the depths below `m`.
total : Nat → Cost
total zero    = free
total (suc m) = total m ⊕ cost m (square m) m

⊕-assoc : (c d e : Cost) → (c ⊕ d) ⊕ e ≡ c ⊕ (d ⊕ e)
⊕-assoc (cost a b c) (cost a' b' c') (cost a'' b'' c'')
  rewrite +-assoc a a' a'' | +-assoc b b' b'' | +-assoc c c' c'' = refl

total-from : (d m : Nat) → total d ⊕ onward d m ≡ total (d + m)
total-from d zero    rewrite +-zero d = ⊕-free (total d)
total-from d (suc m) rewrite +-suc d m =
  trans (sym (⊕-assoc (total d) (cost d (square d) d) (onward (suc d) m))) (total-from (suc d) m)

query-cost : (n f : Nat) → fst (searchᶜ f [] (tree (up-to n))) ≡ total (lookups n f)
query-cost n f = trans (cong (λ t → fst (searchᶜ f [] t)) (query-chain n)) (trans (cost-from n f 0) (total-from 0 (lookups n f)))

-- With enough fuel there are as many lookups as choices.
all-lookups : (n f : Nat) → n ≤ f → lookups n f ≡ n
all-lookups zero    f       _ = refl
all-lookups (suc n) (suc f) p = cong suc (all-lookups n f p)

-- On a cut there is one more than the fuel.
cut-lookups : (n f : Nat) → suc f ≤ n → lookups n f ≡ suc f
cut-lookups (suc n) zero    _ = refl
cut-lookups (suc n) (suc f) p = cong suc (cut-lookups n f p)

------------------------------------------------------------------------
-- The closed formulae of doc/REVIEW-AGDA-THROUGH-451.md, for `suc x` lookups and
-- multiplied out, since `Nat` has no division: 2B = n(n-1), 6M = n(n-1)(2n-1) and
-- 3C = n³-n with n = x + 1.

private
  step : (a b c : Nat) {t : Nat} → a * b ≡ t → a * (b + c) ≡ t + a * c
  step a b c e = trans (*-distribˡ a b c) (cong (_+ (a * c)) e)

odd-is : (d : Nat) → odd d ≡ suc (2 * d)
odd-is zero    = refl
odd-is (suc d) = trans (cong (λ o → suc (suc o)) (odd-is d)) (same-polynomial (# 3 ⊞ # 2 ⊠ k) (# 1 ⊞ # 2 ⊠ (# 1 ⊞ k)) refl d)

square-is : (d : Nat) → square d ≡ d * d
square-is zero    = refl
square-is (suc d) = trans (trans (cong (_+ square d) (odd-is d)) (cong (suc (2 * d) +_) (square-is d)))
  (same-polynomial (# 1 ⊞ # 2 ⊠ k ⊞ k ⊠ k) ((# 1 ⊞ k) ⊠ (# 1 ⊞ k)) refl d)

ends-are-bindings : (m : Nat) → ends (total m) ≡ bindings (total m)
ends-are-bindings zero    = refl
ends-are-bindings (suc m) = cong (_+ m) (ends-are-bindings m)

bindings-closed : (x : Nat) → 2 * bindings (total (suc x)) ≡ suc x * x
bindings-closed zero    = refl
bindings-closed (suc x) = trans (step 2 (bindings (total (suc x))) (suc x) (bindings-closed x))
  (same-polynomial ((# 1 ⊞ k) ⊠ k ⊞ # 2 ⊠ (# 1 ⊞ k)) ((# 2 ⊞ k) ⊠ (# 1 ⊞ k)) refl x)

bits-closed : (x : Nat) → 6 * bits (total (suc x)) ≡ suc x * x * suc (2 * x)
bits-closed zero    = refl
bits-closed (suc x) = trans (step 6 (bits (total (suc x))) (square (suc x)) (bits-closed x))
  (trans (cong (λ s → suc x * x * suc (2 * x) + 6 * s) (square-is (suc x)))
    (same-polynomial ((# 1 ⊞ k) ⊠ k ⊠ (# 1 ⊞ # 2 ⊠ k) ⊞ # 6 ⊠ ((# 1 ⊞ k) ⊠ (# 1 ⊞ k)))
                     ((# 2 ⊞ k) ⊠ (# 1 ⊞ k) ⊠ (# 1 ⊞ # 2 ⊠ (# 1 ⊞ k))) refl x))

calls-closed : (x : Nat) → 3 * calls (total (suc x)) + suc x ≡ suc x * suc x * suc x
calls-closed zero    = refl
calls-closed (suc x) =
  trans (cong (_+ suc (suc x)) (trans (cong (3 *_) (+-swap (bits t) (square (suc x)) (ends t) (suc x)))
                                      (*-distribˡ 3 (calls t) (square (suc x) + suc x))))
  (trans (cong (λ s → (3 * calls t + 3 * (s + suc x)) + suc (suc x)) (square-is (suc x)))
  (trans (rearrange (3 * calls t) (3 * (suc x * suc x + suc x)) (suc x))
  (trans (cong (_+ suc (3 * (suc x * suc x + suc x))) (calls-closed x))
    (same-polynomial ((# 1 ⊞ k) ⊠ (# 1 ⊞ k) ⊠ (# 1 ⊞ k) ⊞ (# 1 ⊞ # 3 ⊠ ((# 1 ⊞ k) ⊠ (# 1 ⊞ k) ⊞ (# 1 ⊞ k))))
                     ((# 2 ⊞ k) ⊠ (# 2 ⊞ k) ⊠ (# 2 ⊞ k)) refl x))))
  where
  t = total (suc x)
  rearrange : (a b c : Nat) → (a + b) + suc c ≡ (a + c) + suc b
  rearrange a b c = trans (+-suc (a + b) c) (trans (cong suc (trans (+-assoc a b c) (trans (cong (a +_) (+-comm b c)) (sym (+-assoc a c b)))))
                          (sym (+-suc (a + c) b)))

-- The two cases together: a finished search, and a cut.
finished-cost : (n f : Nat) → n ≤ f → fst (searchᶜ f [] (tree (up-to n))) ≡ total n
finished-cost n f p = trans (query-cost n f) (cong total (all-lookups n f p))

cut-cost : (n f : Nat) → suc f ≤ n → fst (searchᶜ f [] (tree (up-to n))) ≡ total (suc f)
cut-cost n f p = trans (query-cost n f) (cong total (cut-lookups n f p))
