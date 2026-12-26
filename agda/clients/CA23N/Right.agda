{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23N, the symmetry of the generated query. Exchanging the two draws acts on the
-- request (t , b , c) by exchanging the bounds, on a returned pair by exchanging its two
-- numbers, and on positions by counting from the other end. Everything holds for every
-- target, both bounds and every fuel.
module CA23N.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst; to; from)
open import Kics.Runtime
open import Meaning.Demand using (_yields_; nat; _⊗_)
open import Search.Certificate using (source; complete)
open import CA10F.Closed using (walk; single)
open import CA11H.Closed using (only-if)
open import CA13D.Arithmetic
open import CA13D.Draws using (sign; ended)
open import CA18B.Syntax using (Guard)
open import CA19H.Rule using (rule)
open import CA20M.Right using (status-right)
open import CA23N.Query
open import CA23N.Closed
open import CA23N.Line
open import CA23N.Order

------------------------------------------------------------------------
-- The status

-- The guard asks for both numbers, so CA20M's rule holds.
status-is : (t b c m : Nat) → status (result t b c m) ≡ rule b c m
status-is = status-right (Guard.sum guard-adding) refl

same-status : (t b c m : Nat) → status (result t c b m) ≡ status (result t b c m)
same-status t b c m = trans (status-is t c b m) (trans (cong (λ n → ended (n ≤ᵇ m)) (+-comm c b)) (sym (status-is t b c m)))

------------------------------------------------------------------------
-- The complete ordered list, and the outcome

turned-over with-pairs : Outcome (Nat × Nat) → Outcome (Nat × Nat)
turned-over (outcome vs s) = outcome (exchanged vs) s
with-pairs  (outcome vs s) = outcome (mapped swap vs) s

list-exchanged : (t b c m : Nat) → answers (result t c b m) ≡ exchanged (answers (result t b c m))
list-exchanged t b c m = trans (cong answers (closed t c b m)) (trans (expected-exchanged t b c m) (cong (λ o → exchanged (answers o)) (sym (closed t b c m))))

equivariant : (t b c m : Nat) → result t c b m ≡ turned-over (result t b c m)
equivariant t b c m = whole (result t c b m) (result t b c m) (list-exchanged t b c m) (same-status t b c m)
  where
  whole : (o q : Outcome (Nat × Nat)) → answers o ≡ exchanged (answers q) → status o ≡ status q → o ≡ turned-over q
  whole (outcome _ _) (outcome _ _) refl refl = refl

-- If the program draws the other number first, nothing has to be done to the positions.
private
  one-by-one : (o q : Outcome (Nat × Nat)) → with-pairs (join o q) ≡ join (with-pairs o) (with-pairs q)
  one-by-one (outcome vs exhausted) (outcome ws s) = cong (λ us → outcome us s) (mapped-++ swap vs ws)
  one-by-one (outcome vs cut)       (outcome ws s) = cong (λ us → outcome us cut) (mapped-++ swap vs ws)

  through : (f m : Nat) (K L : Nat → Nat → Outcome (Nat × Nat)) → ((x g : Nat) → K x g ≡ with-pairs (L x g)) → walk f m K ≡ with-pairs (walk f m L)
  through f       zero    K L h = h zero f
  through zero    (suc m) K L h = refl
  through (suc f) (suc m) K L h = trans (cong₂ join (h (suc m) f) (through f m K L h)) (sym (one-by-one (L (suc m) f) (walk f m L)))
    where
    cong₂ : {A B C : Set} (f : A → B → C) {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
    cong₂ f refl refl = refl

  in-test : (t n : Nat) (v : Nat × Nat) → only-if t n (single (swap v)) ≡ with-pairs (only-if t n (single v))
  in-test zero    zero    v = refl
  in-test zero    (suc n) v = refl
  in-test (suc t) zero    v = refl
  in-test (suc t) (suc n) v = in-test t n v

other-draw-first : (t b c m : Nat) → turned-result t c b m ≡ with-pairs (result t b c m)
other-draw-first t b c m = trans (turned-closed t c b m)
  (trans (through m b _ _ λ x f → through f c _ _ λ y _ → in-test t (x + y) (x , y)) (cong with-pairs (sym (closed t b c m))))

------------------------------------------------------------------------
-- What stands in the list

private
  on-the-line : (b c m n y : Nat) {v : Nat × Nat} → v ∈ line (cell b c m) n y → (fst v ≤ b) × (snd v ≤ c) × (fst v + snd v ≡ n + y)
  on-the-line b c m n y {v} = by n y
    where
    Good : Nat → Set
    Good s = (fst v ≤ b) × (snd v ≤ c) × (fst v + snd v ≡ s)
    one : (x y : Nat) (p q r : Bool) → Means x b p → Means y c q → v ∈ kept-if (also p (also q r)) (x , y) → Good (x + y)
    one x y true true true l k (inl refl) = l , k , refl
    by : (n y : Nat) → v ∈ line (cell b c m) n y → Good (n + y)
    by zero    y i = one 0 y (0 ≤ᵇ b) (y ≤ᵇ c) (paid-for b c m 0 y) (tested 0 b) (tested y c) i
    by (suc n) y i = pick (∈-++⁻ (cell b c m (suc n) y) i)
      where
      pick : (v ∈ cell b c m (suc n) y) ⊎ (v ∈ line (cell b c m) n (suc y)) → Good (suc n + y)
      pick (inl j) = one (suc n) y (suc n ≤ᵇ b) (y ≤ᵇ c) (paid-for b c m (suc n) y) (tested (suc n) b) (tested y c) j
      pick (inr j) = subst Good (+-suc n y) (by n (suc y) j)

  reached : (g : Cell) (k x y : Nat) {v : Nat × Nat} → v ∈ g x (k + y) → v ∈ line g (k + x) y
  reached g zero    zero    y i = i
  reached g zero    (suc x) y i = ∈-++ˡ (g (suc x) y) i
  reached g (suc k) x       y {v} i = ∈-++ʳ (g (suc (k + x)) y) (reached g k x (suc y) (subst (λ n → v ∈ g x n) (sym (+-suc k y)) i))

  there-if : {v : Nat × Nat} (p q r : Bool) → p ≡ true → q ≡ true → r ≡ true → v ∈ kept-if (also p (also q r)) v
  there-if _ _ _ refl refl refl = inl refl

  at-most : (n : Nat) → sign n ≤ n
  at-most zero    = tt
  at-most (suc n) = tt

-- Every pair in the list makes the target, at any fuel.
adds-up : (t b c m : Nat) {v : Nat × Nat} → v ∈ answers (result t b c m) → (fst v ≤ b) × (snd v ≤ c) × (fst v + snd v ≡ t)
adds-up t b c m {v} i = by (on-the-line b c m t 0 (subst (v ∈_) (trans (cong answers (closed t b c m)) (in-order t b c m)) i))
  where
  by : (fst v ≤ b) × (snd v ≤ c) × (fst v + snd v ≡ t + 0) → (fst v ≤ b) × (snd v ≤ c) × (fst v + snd v ≡ t)
  by (l , k , e) = l , k , trans e (+-zero t)

-- With enough fuel every such pair is there.
all-there : (b c m x y : Nat) → (b + c) ≤ m → x ≤ b → y ≤ c → (x , y) ∈ answers (result (x + y) b c m)
all-there b c m x y e l k = subst ((x , y) ∈_) (sym (trans (cong answers (closed (x + y) b c m)) (in-order (x + y) b c m)))
  (subst (λ n → (x , y) ∈ line (cell b c m) n 0) (+-comm y x) (reached (cell b c m) y x 0 (subst (λ n → (x , y) ∈ cell b c m x n) (sym (+-zero y))
    (there-if (x ≤ᵇ b) (y ≤ᵇ c) (paid-for b c m x y) (test-true x b l) (test-true y c k) (test-true ((b + c) + (sign x + sign y)) (m + (x + y))
      (+-mono (b + c) m (sign x + sign y) (x + y) e (+-mono (sign x) x (sign y) y (at-most x) (at-most y))))))))

private
  mapped-in : {v : Nat × Nat} (vs : List (Nat × Nat)) → v ∈ vs → swap v ∈ mapped swap vs
  mapped-in (_ ∷ vs) (inl refl) = inl refl
  mapped-in (_ ∷ vs) (inr i)    = inr (mapped-in vs i)

  backwards-in : {v : Nat × Nat} (vs : List (Nat × Nat)) → v ∈ vs → v ∈ backwards vs
  backwards-in (w ∷ vs) (inl e) = ∈-++ʳ (backwards vs) (inl e)
  backwards-in (w ∷ vs) (inr i) = ∈-++ˡ (backwards vs) (backwards-in vs i)

-- Membership, without the order
member-exchanged : (t b c m x y : Nat) → (x , y) ∈ answers (result t b c m) → (y , x) ∈ answers (result t c b m)
member-exchanged t b c m x y i = subst ((y , x) ∈_) (sym (list-exchanged t b c m)) (backwards-in _ (mapped-in (answers (result t b c m)) i))

------------------------------------------------------------------------
-- The source. Its answer relation has no order, so there the symmetry is of pairs and
-- bounds alone. The other direction is the same statement with x, y and b, c exchanged.

source-exchanged : (t b c x y : Nat) → _yields_ {nat ⊗ nat} (source-of t b c) (x , y) → _yields_ {nat ⊗ nat} (source-of t c b) (y , x)
source-exchanged t b c x y d = source (certified t c b (b + c)) (member-exchanged t b c (b + c) x y (from (complete (certified t b c (b + c)) finished) d))
  where
  finished : Exhausted (status (result t b c (b + c)))
  finished = subst Exhausted (sym (status-is t b c (b + c))) (subst Exhausted (cong ended (sym (test-true (b + c) (b + c) (≤-refl (b + c))))) tt)
