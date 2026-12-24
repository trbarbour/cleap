{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10E, the same of source derivations. The translation is ONE, and the same
-- at every fuel: `translations-matter` shows why.
module CA10E.Source where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import Kics.Types using (Natᴸ; zeroᴸ; sucᴸ; observeNat)
open import Kics.Examples using (upToᴸ)
open import Link.Statement using (flip≅)
open import Meaning.Demand using (Ty; nat; _⊗_; Exp; ∅; Val; _yields_)
open import Search.Certificate
open import Search.Programs
open import Search.Sources
open import Search.UpTo
open import CA10E.Budgets
open import CA10E.Fuel

module Through {τ : Ty} {e : Exp ∅ τ} (t : Tree (Val τ)) (s : Translation {τ} e t) where

  sourced : Provider (_yields_ {τ} e)
  sourced = renamed (searched [] t) (λ v → flip≅ (s v))

  -- Its reader is the one of CA8's certificate.
  _ : (n : Nat) {v : Val τ} (x : v ∈ answers (search n [] t)) → read sourced n x ≡ source (certificate {e = e} t s n) x
  _ = λ n x → refl

  sourced-ordered : Ordered sourced
  sourced-ordered = renamed-ordered (searched [] t) (λ v → flip≅ (s v)) (searched-ordered [] t)

  open Extension sourced (ordered→nested sourced sourced-ordered) public

------------------------------------------------------------------------
-- The generated family, `upTo` at any number and the pair that is yielded twice

module Family (q : Query) = Through {e = source-of q} (tree q) (translation-of q)

family-extend : (q : Query) (n m : Nat) → n ≤ m → {v : Val (type q)} → v ∈ answers (result q n) → v ∈ answers (result q m)
family-extend q = Family.extend q

-- Said with CA8's certificates and no new notion.
family-reads : (q : Query) (n m : Nat) (p : n ≤ m) {v : Val (type q)} (x : v ∈ answers (result q n))
             → source (certified q m) (family-extend q n m p x) ≡ source (certified q n) x
family-reads q = Family.extend-reads q

family-stable : (q : Query) (n m : Nat) → n ≤ m → Exhausted (status (result q n)) → result q n ≡ result q m
family-stable q = stable [] (tree q)

------------------------------------------------------------------------
-- For `upTo k` the height is `k`, and it is the least fuel

private
  numeral : (k : Nat) → observeNat (numᴸ k) ≡ ret k
  numeral zero    = refl
  numeral (suc k) = cong (_>>=ᵀ λ x → ret (suc x)) (numeral k)

up-to-height : (k : Nat) (s : Supply) → height (observeNat (upToᴸ s (numᴸ k))) ≡ k
up-to-height zero    s = refl
up-to-height (suc k) s = trans (cong (λ t → suc (max (height t) rest)) (numeral (suc k))) (cong suc (up-to-height k _))
  where rest = height (observeNat (upToᴸ (left (right s)) (numᴸ k)))

-- Each choice of `upTo` has a longer identity than those above it, so none is decided when it is met.
private
  len : {A : Set} → List A → Nat
  len []       = zero
  len (_ ∷ xs) = suc (len xs)

  Shorter : Nat → Decisions → Set
  Shorter k []            = ⊤
  Shorter k ((j , _) ∷ δ) = (suc (len j) ≤ k) × Shorter k δ

  differs : (i j : ID) → suc (len j) ≤ len i → sameID i j ≡ false
  differs (false ∷ i) []          p = refl
  differs (true  ∷ i) []          p = refl
  differs (false ∷ i) (false ∷ j) p = differs i j p
  differs (false ∷ i) (true  ∷ j) p = refl
  differs (true  ∷ i) (false ∷ j) p = refl
  differs (true  ∷ i) (true  ∷ j) p = differs i j p

  undecided : (i : ID) (δ : Decisions) → Shorter (len i) δ → decided i δ ≡ nothing
  undecided i []            _       = refl
  undecided i ((j , b) ∷ δ) (p , s) with sameID i j | differs i j p
  ... | true  | ()
  ... | false | _ = undecided i δ s

  longer : (k m : Nat) → k ≤ m → (δ : Decisions) → Shorter k δ → Shorter m δ
  longer k m p []            _       = tt
  longer k m p ((j , _) ∷ δ) (q , s) = ≤-trans (suc (len j)) k m q p , longer k m p δ s

  up-to-needs : (k : Nat) (s : Supply) (δ : Decisions) → Shorter (len s) δ → need δ (observeNat (upToᴸ s (numᴸ k))) ≡ k
  up-to-needs zero    s δ f = refl
  up-to-needs (suc k) s δ f = trans (cong (λ d → needC d δ s here-tree rest) (undecided s δ f))
    (trans (cong (λ t → suc (max (need ((s , false) ∷ δ) t) (need ((s , true) ∷ δ) rest))) (numeral (suc k)))
      (cong suc (up-to-needs k (left (right s)) ((s , true) ∷ δ) (next , longer (len s) (suc (suc (len s))) wider δ f))))
    where
    here-tree = observeNat (sucᴸ (numᴸ k))
    rest = observeNat (upToᴸ (left (right s)) (numᴸ k))
    next = ≤-suc (len s) (len s) (≤-refl (len s))
    wider = ≤-suc (len s) (suc (len s)) next

up-to-least : (k : Nat) → need [] (tree (up-to k)) ≡ k
up-to-least k = up-to-needs k (left []) [] tt

-- So `upTo k` is exhausted exactly from fuel `k` on.
up-to-enough : (k n : Nat) → k ≤ n → Exhausted (status (result (up-to k) n))
up-to-enough k n p = enough n [] (tree (up-to k)) (subst (_≤ n) (sym (up-to-least k)) p)

up-to-needed : (k n : Nat) → Exhausted (status (result (up-to k) n)) → k ≤ n
up-to-needed k n e = subst (_≤ n) (up-to-least k) (needed n [] (tree (up-to k)) e)

up-to-stable : (k n : Nat) → k ≤ n → result (up-to k) n ≡ result (up-to k) k
up-to-stable k n p = sym (family-stable (up-to k) k n p (up-to-enough k k (≤-refl k)))

------------------------------------------------------------------------
-- One translation for all fuels. The two zeros of `twoWayPair` may be named either
-- way round, and CA8's certificate accepts both. With one name at fuel 1 and the
-- other at 2, the same position stands for two source occurrences.

swapped-translation : Translation {nat ⊗ nat} (source-of two-zeros) (tree two-zeros)
swapped-translation v = translation-of two-zeros v ∘≅ iso turn turn back back
  where
  turn : Derivation [] (tree two-zeros) v → Derivation [] (tree two-zeros) v
  turn (inl e) = inr e
  turn (inr e) = inl e
  back : (d : Derivation [] (tree two-zeros) v) → turn (turn d) ≡ d
  back (inl e) = refl
  back (inr e) = refl

translations-matter : source {e = source-of two-zeros} (certificate {e = source-of two-zeros} (tree two-zeros) swapped-translation 2) {v = 0 , 0} (inl refl)
                    ≡ source {e = source-of two-zeros} (certificate {e = source-of two-zeros} (tree two-zeros) (translation-of two-zeros) 1) (inl refl) → ⊥
translations-matter e = case (trans (sym (to-from s (inl refl))) (trans (cong (to s) (sym e)) (to-from s (inr refl))))
  where
  s = translation-of two-zeros (0 , 0)
  case : {A B : Set} {x : A} {y : B} → _≡_ {A = A ⊎ B} (inl x) (inr y) → ⊥
  case ()
