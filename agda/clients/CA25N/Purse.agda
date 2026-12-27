{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25N, what CA23K's test leaves of its two budgets, and what it has used of them. The
-- second is counted up, one for each node read and one for each two keys compared, in a copy of
-- the test. The copy finds the same, and used and left are together what was given.
module CA25N.Purse where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime
open import CA23K.Inspect

private variable
  A B : Set

record Purse : Set where
  constructor purse
  field
    looks compares : Nat
open Purse public

unused : Finding → Purse
unused (apart b c)     = purse b c
unused (common _ b c)  = purse b c
unused (no-looks c)    = purse 0 c
unused (no-compares b) = purse b 0

------------------------------------------------------------------------
-- Adding up

infixl 6 _⊕_
_⊕_ : Purse → Purse → Purse
purse b c ⊕ purse b′ c′ = purse (b + b′) (c + c′)

nothing-spent : Purse
nothing-spent = purse 0 0

+-assoc : (x y z : Nat) → (x + y) + z ≡ x + (y + z)
+-assoc zero    y z = refl
+-assoc (suc x) y z = cong suc (+-assoc x y z)

+-suc : (x y : Nat) → x + suc y ≡ suc (x + y)
+-suc zero    y = refl
+-suc (suc x) y = cong suc (+-suc x y)

+-zero : (x : Nat) → x + 0 ≡ x
+-zero zero    = refl
+-zero (suc x) = cong suc (+-zero x)

+-comm : (x y : Nat) → x + y ≡ y + x
+-comm zero    y = sym (+-zero y)
+-comm (suc x) y = trans (cong suc (+-comm x y)) (sym (+-suc y x))

both-equal : {b b′ c c′ : Nat} → b ≡ b′ → c ≡ c′ → purse b c ≡ purse b′ c′
both-equal refl refl = refl

⊕-assoc : (p q r : Purse) → (p ⊕ q) ⊕ r ≡ p ⊕ (q ⊕ r)
⊕-assoc p q r = both-equal (+-assoc (looks p) (looks q) (looks r)) (+-assoc (compares p) (compares q) (compares r))

⊕-comm : (p q : Purse) → p ⊕ q ≡ q ⊕ p
⊕-comm p q = both-equal (+-comm (looks p) (looks q)) (+-comm (compares p) (compares q))

------------------------------------------------------------------------
-- The test that counts. `l` and `m` are the looks and the comparisons so far.

Told : Set
Told = Finding × Purse

collectᵀ : (b c l m : Nat) → Tree A → List ID → (Nat → Nat → List ID → Told) → Told
collectᵀ zero    c l m t                ks k = no-looks c , purse l m
collectᵀ (suc b) c l m (ret _)          ks k = k b (suc l) ks
collectᵀ (suc b) c l m (choice i t₀ t₁) ks k = collectᵀ b c (suc l) m t₀ (i ∷ ks) λ b′ l′ ks′ → collectᵀ b′ c l′ m t₁ ks′ k
collectᵀ (suc b) c l m fail             ks k = k b (suc l) ks

seekᵀ  : (c m : Nat) → ID → List ID → (b l : Nat) → (Nat → Nat → Told) → Told
seekBᵀ : Bool → (c m : Nat) → ID → List ID → (b l : Nat) → (Nat → Nat → Told) → Told
seekᵀ c       m i []       b l k = k c m
seekᵀ zero    m i (j ∷ js) b l k = no-compares b , purse l m
seekᵀ (suc c) m i (j ∷ js) b l k = seekBᵀ (sameID i j) c (suc m) i js b l k
seekBᵀ true  c m i js b l k = common i b c , purse l m
seekBᵀ false c m i js b l k = seekᵀ c m i js b l k

scanᵀ : (b c l m : Nat) → List ID → Tree B → (Nat → Nat → Nat → Nat → Told) → Told
scanᵀ zero    c l m ks u                k = no-looks c , purse l m
scanᵀ (suc b) c l m ks (ret _)          k = k b c (suc l) m
scanᵀ (suc b) c l m ks (choice i u₀ u₁) k = seekᵀ c m i ks b (suc l) λ c′ m′ → scanᵀ b c′ (suc l) m′ ks u₀ λ b″ c″ l″ m″ → scanᵀ b″ c″ l″ m″ ks u₁ k
scanᵀ (suc b) c l m ks fail             k = k b c (suc l) m

inspectᵀ : (looks compares : Nat) → Tree A → Tree B → Told
inspectᵀ b c t u = collectᵀ b c 0 0 t [] λ b′ l ks → scanᵀ b′ c l 0 ks u λ b″ c″ l″ m″ → apart b″ c″ , purse l″ m″

used : (looks compares : Nat) → Tree A → Tree B → Purse
used b c t u = snd (inspectᵀ b c t u)

------------------------------------------------------------------------
-- The same finding

private
  collect-same : (b c l m : Nat) (t : Tree A) (ks : List ID) (kᵀ : Nat → Nat → List ID → Told) (k : Nat → List ID → Finding)
               → ((b l : Nat) (js : List ID) → fst (kᵀ b l js) ≡ k b js) → fst (collectᵀ b c l m t ks kᵀ) ≡ collect b c t ks k
  collect-same zero    c l m t                ks kᵀ k e = refl
  collect-same (suc b) c l m (ret _)          ks kᵀ k e = e b (suc l) ks
  collect-same (suc b) c l m (choice i t₀ t₁) ks kᵀ k e = collect-same b c (suc l) m t₀ (i ∷ ks) _ _ λ b′ l′ js → collect-same b′ c l′ m t₁ js kᵀ k e
  collect-same (suc b) c l m fail             ks kᵀ k e = e b (suc l) ks

  seek-same : (c m : Nat) (i : ID) (js : List ID) (b l : Nat) (kᵀ : Nat → Nat → Told) (k : Nat → Finding)
            → ((c m : Nat) → fst (kᵀ c m) ≡ k c) → fst (seekᵀ c m i js b l kᵀ) ≡ seek c i js (common i b) no-compares k b
  seek-same c       m i []       b l kᵀ k e = e c m
  seek-same zero    m i (j ∷ js) b l kᵀ k e = refl
  seek-same (suc c) m i (j ∷ js) b l kᵀ k e = go (sameID i j)
    where
    go : (d : Bool) → fst (seekBᵀ d c (suc m) i js b l kᵀ) ≡ seekB d c i js (common i b) no-compares k b
    go true  = refl
    go false = seek-same c (suc m) i js b l kᵀ k e

  scan-same : (b c l m : Nat) (ks : List ID) (u : Tree B) (kᵀ : Nat → Nat → Nat → Nat → Told) (k : Nat → Nat → Finding)
            → ((b c l m : Nat) → fst (kᵀ b c l m) ≡ k b c) → fst (scanᵀ b c l m ks u kᵀ) ≡ scan b c ks u k
  scan-same zero    c l m ks u                kᵀ k e = refl
  scan-same (suc b) c l m ks (ret _)          kᵀ k e = e b c (suc l) m
  scan-same (suc b) c l m ks (choice i u₀ u₁) kᵀ k e = seek-same c m i ks b (suc l) _ _ λ c′ m′ →
    scan-same b c′ (suc l) m′ ks u₀ _ _ λ b″ c″ l″ m″ → scan-same b″ c″ l″ m″ ks u₁ kᵀ k e
  scan-same (suc b) c l m ks fail             kᵀ k e = e b c (suc l) m

counted-same : (b c : Nat) (t : Tree A) (u : Tree B) → fst (inspectᵀ b c t u) ≡ inspect b c t u
counted-same b c t u = collect-same b c 0 0 t [] _ _ λ b′ l ks → scan-same b′ c l 0 ks u _ apart λ _ _ _ _ → refl

------------------------------------------------------------------------
-- Used and left are what was given. `B` and `C` stay the same on the way.

private
  Balanced : (B C : Nat) → Told → Set
  Balanced B C (v , purse l m) = (l + looks (unused v) ≡ B) × (m + compares (unused v) ≡ C)

  one-on : {l b B : Nat} → l + suc b ≡ B → suc l + b ≡ B
  one-on {l} {b} e = trans (sym (+-suc l b)) e

  collect-kept : {B C : Nat} (b c l m : Nat) (t : Tree A) (ks : List ID) (k : Nat → Nat → List ID → Told) → l + b ≡ B → m + c ≡ C
               → ((b l : Nat) (js : List ID) → l + b ≡ B → Balanced B C (k b l js)) → Balanced B C (collectᵀ b c l m t ks k)
  collect-kept zero    c l m t                ks k p q h = p , q
  collect-kept (suc b) c l m (ret _)          ks k p q h = h b (suc l) ks (one-on p)
  collect-kept (suc b) c l m (choice i t₀ t₁) ks k p q h = collect-kept b c (suc l) m t₀ (i ∷ ks) _ (one-on p) q λ b′ l′ js p′ → collect-kept b′ c l′ m t₁ js k p′ q h
  collect-kept (suc b) c l m fail             ks k p q h = h b (suc l) ks (one-on p)

  seek-kept : {B C : Nat} (c m : Nat) (i : ID) (js : List ID) (b l : Nat) (k : Nat → Nat → Told) → l + b ≡ B → m + c ≡ C
            → ((c m : Nat) → m + c ≡ C → Balanced B C (k c m)) → Balanced B C (seekᵀ c m i js b l k)
  seek-kept c       m i []       b l k p q h = h c m q
  seek-kept zero    m i (j ∷ js) b l k p q h = p , q
  seek-kept (suc c) m i (j ∷ js) b l k p q h with sameID i j
  ... | true  = p , one-on q
  ... | false = seek-kept c (suc m) i js b l k p (one-on q) h

  scan-kept : {B′ C : Nat} (b c l m : Nat) (ks : List ID) (u : Tree B) (k : Nat → Nat → Nat → Nat → Told) → l + b ≡ B′ → m + c ≡ C
            → ((b c l m : Nat) → l + b ≡ B′ → m + c ≡ C → Balanced B′ C (k b c l m)) → Balanced B′ C (scanᵀ b c l m ks u k)
  scan-kept zero    c l m ks u                k p q h = p , q
  scan-kept (suc b) c l m ks (ret _)          k p q h = h b c (suc l) m (one-on p) q
  scan-kept (suc b) c l m ks (choice i u₀ u₁) k p q h = seek-kept c m i ks b (suc l) _ (one-on p) q λ c′ m′ q′ →
    scan-kept b c′ (suc l) m′ ks u₀ _ (one-on p) q′ λ b″ c″ l″ m″ p″ q″ → scan-kept b″ c″ l″ m″ ks u₁ k p″ q″ h
  scan-kept (suc b) c l m ks fail             k p q h = h b c (suc l) m (one-on p) q

  kept : (b c : Nat) (t : Tree A) (u : Tree B) → Balanced b c (inspectᵀ b c t u)
  kept b c t u = collect-kept b c 0 0 t [] _ refl refl λ b′ l ks p → scan-kept b′ c l 0 ks u _ p refl λ _ _ _ _ p″ q″ → p″ , q″

used-and-left : (b c : Nat) (t : Tree A) (u : Tree B) → used b c t u ⊕ unused (inspect b c t u) ≡ purse b c
used-and-left b c t u = trans (cong (λ v → used b c t u ⊕ unused v) (sym (counted-same b c t u))) (both-equal (fst (kept b c t u)) (snd (kept b c t u)))
