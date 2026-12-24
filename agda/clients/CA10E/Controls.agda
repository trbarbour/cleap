{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10E, what doesn't hold, on closed trees with results written by hand, and
-- a provider without each premise of `Budgets`.
module CA10E.Controls where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA10E.Budgets
open import CA10E.Fuel

a b c : ID
a = []
b = left []
c = right []

------------------------------------------------------------------------
-- The old list isn't the beginning of the new one

_StartsWith_ : List Nat → List Nat → Set
ys StartsWith xs = Σ (List Nat) λ zs → xs ++ zs ≡ ys

-- Two fresh choices. The left subtree has two answers, and costs one more.
late-left : Tree Nat
late-left = choice a (choice b (ret 0) (ret 1)) (ret 2)

late-0 : search 0 [] late-left ≡ outcome [] cut
late-0 = refl
late-1 : search 1 [] late-left ≡ outcome (2 ∷ []) cut
late-1 = refl
late-2 : search 2 [] late-left ≡ outcome (0 ∷ 1 ∷ 2 ∷ []) exhausted
late-2 = refl

not-a-prefix : answers (search 2 [] late-left) StartsWith answers (search 1 [] late-left) → ⊥
not-a-prefix (zs , e) = subst (λ { (2 ∷ _) → ⊤ ; _ → ⊥ }) e tt

-- The position of 2 goes from 0 to 2.
moves : More.extend [] late-left 1 2 tt {v = 2} (inl refl) ≡ inr (inr (inl refl))
moves = refl

------------------------------------------------------------------------
-- Equal answers with different derivations. The list does begin as before, and the
-- position still moves: a map chosen by the values would take another derivation.

sevens : Tree Nat
sevens = choice a (choice b (ret 7) (ret 7)) (ret 7)

sevens-1 : search 1 [] sevens ≡ outcome (7 ∷ []) cut
sevens-1 = refl
sevens-2 : search 2 [] sevens ≡ outcome (7 ∷ 7 ∷ 7 ∷ []) exhausted
sevens-2 = refl

begins-alike : answers (search 2 [] sevens) StartsWith answers (search 1 [] sevens)
begins-alike = 7 ∷ 7 ∷ [] , refl

seven-moves : More.extend [] sevens 1 2 tt {v = 7} (inl refl) ≡ inr (inr (inl refl))
seven-moves = refl

different-sides : {A B : Set} {x : A} {y : B} → _≡_ {A = A ⊎ B} (inl x) (inr y) → ⊥
different-sides ()

first-is-another : sound {v = 7} 2 [] sevens (inl refl) ≡ sound {v = 7} 1 [] sevens (inl refl) → ⊥
first-is-another = different-sides

-- With the old position kept in place, the law of `Keeps` fails.
stay-breaks : Keeps (searched [] sevens) 1 2 (λ { (inl e) → inl e }) → ⊥
stay-breaks k = first-is-another (k {v = 7} (inl refl))

------------------------------------------------------------------------
-- Decided choices

-- Decided before the search: followed at fuel zero, and the same at any fuel.
branch : Tree Nat
branch = choice a (ret 4) (ret 5)

followed : (n : Nat) → search n ((a , false) ∷ []) branch ≡ outcome (4 ∷ []) exhausted
followed n = refl

stays : (n m : Nat) (p : n ≤ m) → More.extend ((a , false) ∷ []) branch n m p {v = 4} (inl refl) ≡ inl refl
stays n m p = refl

decided-need : (need ((a , false) ∷ []) branch ≡ 0) × (height branch ≡ 1)
decided-need = refl , refl

-- Met again on one path: the height counts both, and one is enough.
again : Tree Nat
again = choice a (choice a (ret 0) (ret 1)) (choice a (ret 2) (ret 3))

again-1 : search 1 [] again ≡ outcome (0 ∷ 3 ∷ []) exhausted
again-1 = refl

again-need : (need [] again ≡ 1) × (height again ≡ 2)
again-need = refl , refl

------------------------------------------------------------------------
-- Sound, distinct and exact on exhaustion, at each budget; and yet

private
  sevens₂ : Tree Nat
  sevens₂ = choice a (ret 7) (ret 7)

  seven-eight : Tree Nat
  seven-eight = choice a (ret 7) (ret 8)

  only : {v : Nat} → v ∈ (7 ∷ []) → 7 ≡ v
  only (inl e) = e

  only-distinct : {v : Nat} (x y : v ∈ (7 ∷ [])) → only x ≡ only y → x ≡ y
  only-distinct (inl p) (inl q) e = cong inl e
  only-distinct (inl _) (inr ()) e
  only-distinct (inr ()) y e

  side-injective : {A B : Set} {x y : A} → _≡_ {A = A ⊎ B} (inl x) (inl y) → x ≡ y
  side-injective {x = x} e = cong (λ { (inl z) → z ; (inr _) → x }) e

  side-injectiveʳ : {A B : Set} {x y : B} → _≡_ {A = A ⊎ B} (inr x) (inr y) → x ≡ y
  side-injectiveʳ {x = x} e = cong (λ { (inl _) → x ; (inr z) → z }) e

-- 1. Nothing is ever finished. This provider reports nothing, whatever the tree.
silent : {A : Set} (t : Tree A) → Provider (Derivation [] t)
silent t = record { at = λ _ → outcome [] cut ; read = λ _ () ; distinct = λ _ () ; complete = λ _ () }

silent-never : {A : Set} (t : Tree A) → Finishes (silent t) → ⊥
silent-never t (_ , ())

-- And this one reports an answer, keeps it, in order, and never finishes. So the
-- premises about two budgets don't give the last one.
stuck : Provider (Derivation [] seven-eight)
stuck = record
  { at       = λ _ → outcome (7 ∷ []) cut
  ; read     = λ _ x → inl (only x)
  ; distinct = λ _ x y e → only-distinct x y (side-injective e)
  ; complete = λ _ ()
  }

stuck-ordered : Ordered stuck
stuck-ordered _ _ _ = take done , λ { (inl _) → refl }

stuck-persistent : Persistent stuck
stuck-persistent _ _ _ ()

stuck-never : Finishes stuck → ⊥
stuck-never (_ , ())

stuck-misses : Derivation [] seven-eight 8 × (8 ∈ answers (at stuck 0) → ⊥)
stuck-misses = inr refl , λ { (inl ()) ; (inr ()) }

-- 2. The lists grow, as values and in number, the search finishes and stays so, and
-- the occurrence that was found at 0 is lost at 1, where the other one is found.
switching : Provider (Derivation [] sevens₂)
switching = record { at = at′ ; read = read′ ; distinct = distinct′ ; complete = complete′ }
  where
  at′ : Nat → Outcome Nat
  at′ zero          = outcome (7 ∷ []) cut
  at′ (suc zero)    = outcome (7 ∷ []) cut
  at′ (suc (suc _)) = search 1 [] sevens₂
  read′ : (n : Nat) {v : Nat} → v ∈ answers (at′ n) → Derivation [] sevens₂ v
  read′ zero          x = inl (only x)
  read′ (suc zero)    x = inr (only x)
  read′ (suc (suc _)) x = sound 1 [] sevens₂ x
  distinct′ : (n : Nat) {v : Nat} (x y : v ∈ answers (at′ n)) → read′ n x ≡ read′ n y → x ≡ y
  distinct′ zero          x y e = only-distinct x y (side-injective e)
  distinct′ (suc zero)    x y e = only-distinct x y (side-injectiveʳ e)
  distinct′ (suc (suc _)) x y e = sound-injective 1 [] sevens₂ x y e
  complete′ : (n : Nat) → Exhausted (status (at′ n)) → {v : Nat} (d : Derivation [] sevens₂ v) → Σ (v ∈ answers (at′ n)) λ x → read′ n x ≡ d
  complete′ (suc (suc _)) e d = complete (searched [] sevens₂) 1 e d

switching-values : (n m : Nat) → n ≤ m → Sub (answers (at switching n)) (answers (at switching m))
switching-values zero          zero          p = take done
switching-values zero          (suc zero)    p = take done
switching-values zero          (suc (suc m)) p = take (drop done)
switching-values (suc zero)    (suc zero)    p = take done
switching-values (suc zero)    (suc (suc m)) p = take (drop done)
switching-values (suc (suc n)) (suc (suc m)) p = take (take done)

switching-persistent : Persistent switching
switching-persistent (suc (suc n)) (suc (suc m)) p e = tt

switching-finishes : Finishes switching
switching-finishes = 2 , tt

switching-loses : Nested switching → ⊥
switching-loses nested with nested 0 1 tt {v = 7} (inl refl)
... | _ , e = different-sides (sym e)

-- 3. Nested, finished and persistent, and the ordered answers still change: only the bag is settled.
turning : Provider (Derivation [] seven-eight)
turning = record { at = at′ ; read = read′ ; distinct = distinct′ ; complete = complete′ }
  where
  at′ : Nat → Outcome Nat
  at′ zero    = outcome (7 ∷ 8 ∷ []) exhausted
  at′ (suc _) = outcome (8 ∷ 7 ∷ []) exhausted
  read′ : (n : Nat) {v : Nat} → v ∈ answers (at′ n) → Derivation [] seven-eight v
  read′ zero    (inl e)       = inl e
  read′ zero    (inr (inl e)) = inr e
  read′ (suc _) (inl e)       = inr e
  read′ (suc _) (inr (inl e)) = inl e
  distinct′ : (n : Nat) {v : Nat} (x y : v ∈ answers (at′ n)) → read′ n x ≡ read′ n y → x ≡ y
  distinct′ zero    (inl p)       (inl q)       e = cong inl (side-injective e)
  distinct′ zero    (inr (inl p)) (inr (inl q)) e = cong (λ r → inr (inl r)) (side-injectiveʳ e)
  distinct′ zero    (inl p)       (inr (inl q)) e = ⊥-elim (different-sides e)
  distinct′ zero    (inr (inl p)) (inl q)       e = ⊥-elim (different-sides (sym e))
  distinct′ zero    (inl _)       (inr (inr ())) e
  distinct′ zero    (inr (inl _)) (inr (inr ())) e
  distinct′ zero    (inr (inr ())) y e
  distinct′ (suc _) (inl _)       (inr (inr ())) e
  distinct′ (suc _) (inr (inl _)) (inr (inr ())) e
  distinct′ (suc _) (inr (inr ())) y e
  distinct′ (suc _) (inl p)       (inl q)       e = cong inl (side-injectiveʳ e)
  distinct′ (suc _) (inr (inl p)) (inr (inl q)) e = cong (λ r → inr (inl r)) (side-injective e)
  distinct′ (suc _) (inl p)       (inr (inl q)) e = ⊥-elim (different-sides (sym e))
  distinct′ (suc _) (inr (inl p)) (inl q)       e = ⊥-elim (different-sides e)
  complete′ : (n : Nat) → Exhausted (status (at′ n)) → {v : Nat} (d : Derivation [] seven-eight v) → Σ (v ∈ answers (at′ n)) λ x → read′ n x ≡ d
  complete′ zero    _ (inl e) = inl e , refl
  complete′ zero    _ (inr e) = inr (inl e) , refl
  complete′ (suc _) _ (inl e) = inr (inl e) , refl
  complete′ (suc _) _ (inr e) = inl e , refl

turning-nested : Nested turning
turning-nested n m _ x = let y , r = complete turning m (done-at m) (read turning n x) in y , r
  where
  done-at : (m : Nat) → Exhausted (status (at turning m))
  done-at zero    = tt
  done-at (suc _) = tt

turning-persistent : Persistent turning
turning-persistent _ zero    _ _ = tt
turning-persistent _ (suc _) _ _ = tt

turning-changes : answers (at turning 0) ≡ answers (at turning 1) → ⊥
turning-changes e = subst (λ { (7 ∷ _) → ⊤ ; _ → ⊥ }) e tt

turning-not-ordered : Ordered turning → ⊥
turning-not-ordered o = turning-changes (same-answers turning o 0 1 tt tt)

-- 4. All answers kept in order, and the status forgets that they are all.
forgetting : Provider (Derivation [] (ret 7))
forgetting = record
  { at       = λ { zero → outcome (7 ∷ []) exhausted ; (suc _) → outcome (7 ∷ []) cut }
  ; read     = λ { zero x → only x ; (suc _) x → only x }
  ; distinct = λ { zero x y e → only-distinct x y e ; (suc _) x y e → only-distinct x y e }
  ; complete = λ { zero _ d → inl d , refl ; (suc _) () d }
  }

forgetting-ordered : Ordered forgetting
forgetting-ordered zero    zero    p = take done , λ { (inl _) → refl }
forgetting-ordered zero    (suc _) p = take done , λ { (inl _) → refl }
forgetting-ordered (suc _) (suc _) p = take done , λ { (inl _) → refl }

forgetting-not-persistent : Persistent forgetting → ⊥
forgetting-not-persistent s = s 0 1 tt tt
