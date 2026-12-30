{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36E: the candidates that the test finds in its groups have the whole sum over all fours, for any numbers that are
-- 0 where the test leaves four out. It goes as in CA34H.Right, but the condition speaks of four in the order of the list only.
module CA36E.Sums where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA13D.Arithmetic using (choose ; +-zero ; +-assoc)
open import CA13H.Language using (Var)
open import CA29D.Forest using (Family)
open import CA30R.Ledger using (Ledger)
open import CA30R.Spend using (triple)
open import CA34H.Cliques using (apart ; near ; groups)
open import CA34H.Right using (sum-over ; pair-sum ; triple-sum)
open import CA35D.Right using (Picked)
open import CA35D.Triples using (with-first)
open import CA36E.Quads

private variable
  A B : Set
  n : Nat

quad-sum : List A → (A → A → A → A → Nat) → Nat
quad-sum []       f = 0
quad-sum (i ∷ ms) f = quad-sum ms f + triple-sum ms (λ m k j → f m k j i)

total₄ : (Four n → Nat) → List (Four n) → Nat
total₄ F []       = 0
total₄ F (f ∷ fs) = total₄ F fs + F f

private
  both : {a b c e : Nat} → a ≡ b → c ≡ e → a + c ≡ b + e
  both refl refl = refl

  total-++ : (F : Four n → Nat) (fs gs : List (Four n)) → total₄ F (fs ++ gs) ≡ total₄ F gs + total₄ F fs
  total-++ F []       gs = sym (+-zero (total₄ F gs))
  total-++ F (f ∷ fs) gs = trans (cong (_+ F f) (total-++ F fs gs)) (+-assoc (total₄ F gs) (total₄ F fs) (F f))

  choice : (P : B → Set) (b : Bool) {x y : B} → (b ≡ true → P x) → (b ≡ false → P y) → P (choose b x y)
  choice P true  f g = f refl
  choice P false f g = g refl

  add-none : (a : Nat) {b : Nat} → b ≡ 0 → a ≡ a + b
  add-none a refl = sym (+-zero a)

  -- Sums of zeros
  none₁ : (ms : List A) (f : A → Nat) → ((m : A) → Picked (m ∷ []) ms → f m ≡ 0) → sum-over ms f ≡ 0
  none₁ []       f h = refl
  none₁ (m ∷ ms) f h = both (none₁ ms f (λ k p → h k (inr p))) (h m (inl (refl , tt)))

  none₂ : (ms : List A) (f : A → A → Nat) → ((j k : A) → Picked (j ∷ k ∷ []) ms → f k j ≡ 0) → pair-sum ms f ≡ 0
  none₂ []       f h = refl
  none₂ (j ∷ ms) f h = both (none₂ ms f (λ i k p → h i k (inr p))) (none₁ ms (λ k → f k j) (λ k p → h j k (inl (refl , p))))

module _ (t : Ledger n) where

  picked-near : (i : Var n) (is ms : List (Var n)) → Picked is (near t i ms) → Picked is ms
  picked-near i []       ms       p = tt
  picked-near i (j ∷ is) []       ()
  picked-near i (j ∷ is) (m ∷ ms)   = by (apart t m i)
    where
    by : (b : Bool) → Picked (j ∷ is) (choose b (near t i ms) (m ∷ near t i ms)) → Picked (j ∷ is) (m ∷ ms)
    by true  q             = inr (picked-near i (j ∷ is) ms q)
    by false (inl (e , q)) = inl (e , picked-near i is ms q)
    by false (inr q)       = inr (picked-near i (j ∷ is) ms q)

  private
    near₁ : (i : Var n) (ms : List (Var n)) (f : Var n → Nat) → ((m : Var n) → Picked (m ∷ []) ms → apart t m i ≡ true → f m ≡ 0) → sum-over (near t i ms) f ≡ sum-over ms f
    near₁ i []       f h = refl
    near₁ i (m ∷ ms) f h = choice (λ ks → sum-over ks f ≡ sum-over ms f + f m) (apart t m i)
      (λ z → trans rest (add-none (sum-over ms f) (h m (inl (refl , tt)) z))) (λ _ → cong (_+ f m) rest)
      where rest = near₁ i ms f (λ k p → h k (inr p))

    near₂ : (i : Var n) (ms : List (Var n)) (f : Var n → Var n → Nat) → ((j k : Var n) → Picked (j ∷ k ∷ []) ms → (apart t j i ≡ true) ⊎ (apart t k i ≡ true) → f k j ≡ 0) → pair-sum (near t i ms) f ≡ pair-sum ms f
    near₂ i []       f h = refl
    near₂ i (j ∷ ms) f h = choice (λ ks → pair-sum ks f ≡ pair-sum ms f + sum-over ms (λ k → f k j)) (apart t j i)
      (λ z → trans rest (add-none (pair-sum ms f) (none₁ ms (λ k → f k j) (λ k p → h j k (inl (refl , p)) (inl z)))))
      (λ _ → both rest (near₁ i ms (λ k → f k j) (λ k p z → h j k (inl (refl , p)) (inr z))))
      where rest = near₂ i ms f (λ l k p → h l k (inr p))

    near₃ : (i : Var n) (ms : List (Var n)) (f : Var n → Var n → Var n → Nat) → ((j k m : Var n) → Picked (j ∷ k ∷ m ∷ []) ms → (apart t j i ≡ true) ⊎ ((apart t k i ≡ true) ⊎ (apart t m i ≡ true)) → f m k j ≡ 0) →
            triple-sum (near t i ms) f ≡ triple-sum ms f
    near₃ i []       f h = refl
    near₃ i (j ∷ ms) f h = choice (λ ks → triple-sum ks f ≡ triple-sum ms f + pair-sum ms (λ m k → f m k j)) (apart t j i)
      (λ z → trans rest (add-none (triple-sum ms f) (none₂ ms (λ m k → f m k j) (λ k m p → h j k m (inl (refl , p)) (inl z)))))
      (λ _ → both rest (near₂ i ms (λ m k → f m k j) (λ { k m p (inl z) → h j k m (inl (refl , p)) (inr (inl z)) ; k m p (inr z) → h j k m (inl (refl , p)) (inr (inr z)) })))
      where rest = near₃ i ms f (λ l k m p → h l k m (inr p))

  module _ (ns : Family Nat n) where

    private
      -- The candidates with the newest members i and j, and with i alone
      with-two : (j i : Var n) → Groups 2 (Var n) → List (Four n)
      with-two j i = below λ k ms → choose (some-in ns t (triple k j i)) (those (with-first ns t k j i) (λ m → four m k j i) ms) []

      with-one : (i : Var n) → Groups 3 (Var n) → List (Four n)
      with-one i = below λ j → with-two j i

    -- Why the test leaves four out
    data Out (m k j i : Var n) : Set where
      ji : apart t j i ≡ true → Out m k j i
      ki : apart t k i ≡ true → Out m k j i
      mi : apart t m i ≡ true → Out m k j i
      kj : apart t k j ≡ true → Out m k j i
      mj : apart t m j ≡ true → Out m k j i
      mk : apart t m k ≡ true → Out m k j i
      older  : some-in ns t (triple k j i) ≡ false → Out m k j i
      others-are : with-first ns t k j i m ≡ false → Out m k j i

    module _ (F : Four n → Nat) where

      private
        last : (k j i : Var n) (ms : List (Var n)) → ((m : Var n) → Picked (m ∷ []) ms → with-first ns t k j i m ≡ false → F (four m k j i) ≡ 0) →
               total₄ F (those (with-first ns t k j i) (λ m → four m k j i) (groups t 1 ms)) ≡ sum-over ms (λ m → F (four m k j i))
        last k j i []       h = refl
        last k j i (m ∷ ms) h = choice (λ fs → total₄ F fs ≡ sum-over ms (λ m → F (four m k j i)) + F (four m k j i)) (with-first ns t k j i m)
          (λ _ → cong (_+ F (four m k j i)) rest) (λ z → trans rest (add-none _ (h m (inl (refl , tt)) z)))
          where rest = last k j i ms (λ m p → h m (inr p))

        two : (j i : Var n) (ks : List (Var n)) → ((k m : Var n) → Picked (k ∷ m ∷ []) ks → Out m k j i → F (four m k j i) ≡ 0) →
              total₄ F (with-two j i (groups t 2 ks)) ≡ pair-sum ks (λ m k → F (four m k j i))
        two j i []       h = refl
        two j i (k ∷ ks) h = trans (total-++ F here (with-two j i (groups t 2 ks))) (both (two j i ks (λ k m p → h k m (inr p))) (trans now (near₁ k ks (λ m → F (four m k j i)) λ m p z → h k m (inl (refl , p)) (mk z))))
          where
          here = choose (some-in ns t (triple k j i)) (those (with-first ns t k j i) (λ m → four m k j i) (groups t 1 (near t k ks))) []
          first : (m : Var n) → Picked (m ∷ []) (near t k ks) → Out m k j i → F (four m k j i) ≡ 0
          first m p = h k m (inl (refl , picked-near k (m ∷ []) ks p))
          now : total₄ F here ≡ sum-over (near t k ks) (λ m → F (four m k j i))
          now = choice (λ fs → total₄ F fs ≡ sum-over (near t k ks) (λ m → F (four m k j i))) (some-in ns t (triple k j i))
            (λ _ → last k j i (near t k ks) (λ m p z → first m p (others-are z)))
            (λ z → sym (none₁ (near t k ks) (λ m → F (four m k j i)) (λ m p → first m p (older z))))

        three : (i : Var n) (js : List (Var n)) → ((j k m : Var n) → Picked (j ∷ k ∷ m ∷ []) js → Out m k j i → F (four m k j i) ≡ 0) →
                total₄ F (with-one i (groups t 3 js)) ≡ triple-sum js (λ m k j → F (four m k j i))
        three i []       h = refl
        three i (j ∷ js) h = trans (total-++ F (with-two j i (groups t 2 (near t j js))) (with-one i (groups t 3 js))) (both (three i js (λ j k m p → h j k m (inr p)))
          (trans (two j i (near t j js) (λ k m p → h j k m (inl (refl , picked-near j (k ∷ m ∷ []) js p))))
            (near₂ j js (λ m k → F (four m k j i)) (λ { k m p (inl z) → h j k m (inl (refl , p)) (kj z) ; k m p (inr z) → h j k m (inl (refl , p)) (mj z) }))))

      four-total : (ms : List (Var n)) → ((i j k m : Var n) → Picked (i ∷ j ∷ k ∷ m ∷ []) ms → Out m k j i → F (four m k j i) ≡ 0) →
                   total₄ F (uncovered-in ns t (groups t 4 ms)) ≡ quad-sum ms (λ m k j i → F (four m k j i))
      four-total []       h = refl
      four-total (i ∷ ms) h = trans (total-++ F (with-one i (groups t 3 (near t i ms))) (uncovered-in ns t (groups t 4 ms))) (both (four-total ms (λ i j k m p → h i j k m (inr p)))
        (trans (three i (near t i ms) (λ j k m p → h i j k m (inl (refl , picked-near i (j ∷ k ∷ m ∷ []) ms p))))
          (near₃ i ms (λ m k j → F (four m k j i)) λ { j k m p (inl z) → h i j k m (inl (refl , p)) (ji z) ; j k m p (inr (inl z)) → h i j k m (inl (refl , p)) (ki z) ; j k m p (inr (inr z)) → h i j k m (inl (refl , p)) (mi z) })))
