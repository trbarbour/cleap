{-# OPTIONS --safe --cubical-compatible #-}

-- Changing the base of a dependent sum along a correspondence, proved by hand. It is
-- a module of its own, since Univalence compares it with two other routes.
module Link.Along where

open import Kics.Base
open import Kics.Bag

-- A correspondence may replace the first component of a pair.
module _ {A B : Set} (c : A ≅ B) (P : A → Set) where
  private
    -- `from-to c`, changed so that it is coherent with `to-from c`.
    η : (a : A) → from c (to c a) ≡ a
    η a = trans (sym (from-to c (from c (to c a)))) (trans (cong (from c) (to-from c (to c a))) (from-to c a))

    natural : {f : A → A} (h : (a : A) → f a ≡ a) {x y : A} (e : x ≡ y) → trans (cong f e) (h y) ≡ trans (h x) e
    natural h {x} refl = sym (right-unit (h x))
      where
      right-unit : {x y : A} (e : x ≡ y) → trans e refl ≡ e
      right-unit refl = refl

    cancel : {x y z : A} (p : x ≡ y) (q : y ≡ z) → trans (sym p) (trans p q) ≡ q
    cancel refl q = refl

    unnatural : {f : B → B} (h : (b : B) → f b ≡ b) (b : B) → h (f b) ≡ cong f (h b)
    unnatural {f} h b = trans (sym (step (h b) (h (f b)))) (trans (cong (λ e → trans e (sym (h b))) (sym (nat′ (h b)))) (step (h b) (cong f (h b))))
      where
      nat′ : {x y : B} (e : x ≡ y) → trans (cong f e) (h y) ≡ trans (h x) e
      nat′ {x} refl = sym (runit (h x))
        where
        runit : {x y : B} (e : x ≡ y) → trans e refl ≡ e
        runit refl = refl
      step : {x y z : B} (q : y ≡ z) (p : x ≡ y) → trans (trans p q) (sym q) ≡ p
      step refl refl = refl

    cong-∘ : {x y : B} (e : x ≡ y) → cong (from c) (cong (λ b → to c (from c b)) e) ≡ cong (λ a → from c (to c a)) (cong (from c) e)
    cong-∘ refl = refl

    coherent : (b : B) → η (from c b) ≡ cong (from c) (to-from c b)
    coherent b = trans
      (cong (λ e → trans (sym (from-to c (from c (to c (from c b))))) (trans e (from-to c (from c b))))
        (trans (cong (cong (from c)) (unnatural (to-from c) b)) (cong-∘ (to-from c b))))
      (trans (cong (trans (sym (from-to c (from c (to c (from c b)))))) (natural (from-to c) (cong (from c) (to-from c b))))
        (cancel (from-to c (from c (to c (from c b)))) (cong (from c) (to-from c b))))

    over : {a a′ : A} (e : a ≡ a′) (p : P a′) → _≡_ {A = Σ A P} (a , subst P (sym e) p) (a′ , p)
    over refl p = refl

    under : {b b′ : B} (e : b ≡ b′) (p : P (from c b′)) → _≡_ {A = Σ B λ b → P (from c b)} (b , subst P (sym (cong (from c) e)) p) (b′ , p)
    under refl p = refl

  along : Σ B (λ b → P (from c b)) ≅ Σ A P
  along = iso (λ { (b , p) → from c b , p }) (λ { (a , p) → to c a , subst P (sym (η a)) p })
    (λ { (b , p) → trans (cong (λ e → to c (from c b) , subst P (sym e) p) (coherent b)) (under (to-from c b) p) })
    (λ { (a , p) → over (η a) p })
