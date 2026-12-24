{-# OPTIONS --safe --cubical-compatible #-}

-- The main comparison (step CA9C, section 2): the derivations of a joint computation
-- are, one to one, the compatible pairs of derivations of its two sides. It holds for
-- any two search trees, with choices shared or not, from any earlier decisions.
module CA9C.Pairs where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Link.Follow
open import Meaning.Approximation using (Prop; pair≡)
open import CA9C.Partial

-- `T` answers `z` under exactly those decisions, all given at once, under which `t`
-- answers `v` and `u` answers `w`. This is the argument of CA4B with fixed decisions,
-- and here a joint computation is just a product. It says nothing about the order in
-- which `T` asks.
record Joint {A B C : Set} (t : Tree A) (v : A) (u : Tree B) (w : B) (T : Tree C) (z : C) : Set where
  constructor joint
  field
    halves  : (ω : Decisions) → follow ω T ≡ just z → (follow ω t ≡ just v) × (follow ω u ≡ just w)
    whole-of : (ω : Decisions) → follow ω t ≡ just v → follow ω u ≡ just w → follow ω T ≡ just z
open Joint public

-- Compatible pairs. The witness of compatibility is unique, so it is not counted.
Pairs : {A B : Set} → Decisions → Tree A → A → Tree B → B → Set
Pairs δ t v u w = Σ (Derivation δ t v) λ d → Σ (Derivation δ u w) λ e → Compatible (final δ t d) (final δ u e)

module _ {A B C : Set} (uᴬ : {x y : A} → Prop (x ≡ y)) (uᴮ : {x y : B} → Prop (x ≡ y)) (uᶜ : {x y : C} → Prop (x ≡ y))
  {t : Tree A} {v : A} {u : Tree B} {w : B} {T : Tree C} {z : C} (j : Joint t v u w T z) (δ : Decisions) where

  private
    F : Derivation δ t v → Decisions
    F = final δ t
    G : Derivation δ u w → Decisions
    G = final δ u
    H : Derivation δ T z → Decisions
    H = final δ T

    -- What a pair has decided: nothing but what one of its sides has.
    union : Pairs δ t v u w → Decisions
    union (d , e , _) = merge (F d) (G e)

    joined : (x : Pairs δ t v u w) → Least (F (fst x)) (G (fst (snd x))) (union x)
    joined (d , e , c) = merge-least (F d) (G e) (agrees (F d) (G e) c)

    forth : (p : Derivation δ T z) → Σ (Pairs δ t v u w) λ x → Into (F (fst x)) (H p) × Into (G (fst (snd x))) (H p)
    forth p =
      let a , b = halves j (H p) (followed δ (H p) T p (into-refl (H p)))
          d , f = led δ (H p) t (final-keeps δ T p) a
          e , g = led δ (H p) u (final-keeps δ T p) b
      in (d , e , is-compatible (F d) (G e) (common (F d) (G e) (H p) f g)) , f , g

    back : (x : Pairs δ t v u w) → Σ (Derivation δ T z) λ p → Into (H p) (union x)
    back x@(d , e , _) = led δ (union x) T
      (into-trans δ (F d) (union x) (final-keeps δ t d) (left-in (joined x)))
      (whole-of j (union x) (followed δ (union x) t d (left-in (joined x))) (followed δ (union x) u e (right-in (joined x))))

    round-T : (p : Derivation δ T z) → fst (back (fst (forth p))) ≡ p
    round-T p = let x , f , g = forth p ; q , h = back x in
      led-once uᶜ δ (H p) T q p (into-trans (H q) (union x) (H p) h (below (joined x) (H p) f g)) (into-refl (H p))

    pairs≡ : {x y : Pairs δ t v u w} → fst x ≡ fst y → fst (snd x) ≡ fst (snd y) → x ≡ y
    pairs≡ {d , e , c} {.d , .e , c′} refl refl = cong (λ c → d , e , c) (compatible-prop (F d) (G e) c c′)

    round-x : (x : Pairs δ t v u w) → fst (forth (fst (back x))) ≡ x
    round-x x@(d , e , _) = let p , h = back x ; (d′ , e′ , _) , f , g = forth p in pairs≡
      (led-once uᴬ δ (union x) t d′ d (into-trans (F d′) (H p) (union x) f h) (left-in (joined x)))
      (led-once uᴮ δ (union x) u e′ e (into-trans (G e′) (H p) (union x) g h) (right-in (joined x)))

  pairs≅ : Derivation δ T z ≅ Pairs δ t v u w
  pairs≅ = iso (λ p → fst (forth p)) (λ x → fst (back x)) round-T round-x

  -- The branches that the joint derivation took are those that its sides took.
  pairs-end : (p : Derivation δ T z) → let d , e , _ = to pairs≅ p in final δ T p ≈ merge (final δ t d) (final δ u e)
  pairs-end p = let x , f , g = forth p in into-both (H p) (union x)
    (subst (λ q → Into (H q) (union x)) (round-T p) (snd (back x))) (below (joined x) (H p) f g)

-- A derivation is found again from any decisions that keep its own. So nothing here
-- depends on how the choices that it left open might be completed.
any-completion : {A : Set} (uᴬ : {x y : A} → Prop (x ≡ y)) (δ ω : Decisions) (t : Tree A) {v : A} (d : Derivation δ t v)
               → (f : Into (final δ t d) ω)
               → fst (led δ ω t (into-trans δ (final δ t d) ω (final-keeps δ t d) f) (followed δ ω t d f)) ≡ d
any-completion uᴬ δ ω t d f = let c , g = led δ ω t _ _ in led-once uᴬ δ ω t c d g f

------------------------------------------------------------------------
-- Ways to compute jointly

module _ {A B : Set} (t : Tree A) (u : Tree B) where

  -- First `t`, then `u`; and the other way round, with the same answers.
  both-of both-of′ : Tree (A × B)
  both-of  = t >>=ᵀ λ a → u >>=ᵀ λ b → ret (a , b)
  both-of′ = u >>=ᵀ λ b → t >>=ᵀ λ a → ret (a , b)

  joint-both : (v : A) (w : B) → Joint t v u w both-of (v , w)
  joint-both v w = joint split λ ω a b → trans (follow-then ω t _ a) (follow-then ω u _ b)
    where
    split : (ω : Decisions) → follow ω both-of ≡ just (v , w) → (follow ω t ≡ just v) × (follow ω u ≡ just w)
    split ω e with follow-first ω t _ e
    ... | x , f , e′ with follow-first ω u _ e′
    ... | y , g , h = trans f (cong just (cong fst (just-injective h))) , trans g (cong just (cong snd (just-injective h)))

  joint-both′ : (v : A) (w : B) → Joint t v u w both-of′ (v , w)
  joint-both′ v w = joint split λ ω a b → trans (follow-then ω u _ b) (follow-then ω t _ a)
    where
    split : (ω : Decisions) → follow ω both-of′ ≡ just (v , w) → (follow ω t ≡ just v) × (follow ω u ≡ just w)
    split ω e with follow-first ω u _ e
    ... | y , g , e′ with follow-first ω t _ e′
    ... | x , f , h = trans f (cong just (cong fst (just-injective h))) , trans g (cong just (cong snd (just-injective h)))

pair-prop : {A B : Set} → ({x y : A} → Prop (x ≡ y)) → ({x y : B} → Prop (x ≡ y)) → {x y : A × B} → Prop (x ≡ y)
pair-prop uᴬ uᴮ {x} {y} p q = trans (sym (eta p)) (trans (two (uᴬ (cong fst p) (cong fst q)) (uᴮ (cong snd p) (cong snd q))) (eta q))
  where
  eta : {A B : Set} {x y : A × B} (e : x ≡ y) → pair≡ (cong fst e) (cong snd e) ≡ e
  eta refl = refl
  two : {e e′ : fst x ≡ fst y} {f f′ : snd x ≡ snd y} → e ≡ e′ → f ≡ f′ → pair≡ e f ≡ pair≡ e′ f′
  two refl refl = refl

-- Two trees that are joint for the same sides correspond, and end in the same state.
module _ {A B C C′ : Set} (uᴬ : {x y : A} → Prop (x ≡ y)) (uᴮ : {x y : B} → Prop (x ≡ y))
  (uᶜ : {x y : C} → Prop (x ≡ y)) (uᴱ : {x y : C′} → Prop (x ≡ y))
  {t : Tree A} {v : A} {u : Tree B} {w : B} {T : Tree C} {z : C} {T′ : Tree C′} {z′ : C′}
  (j : Joint t v u w T z) (j′ : Joint t v u w T′ z′) (δ : Decisions) where

  joint-order : Corresponds δ T z T′ z′
  joint-order = (there ∘≅ back here) , λ p i →
    let x = to there p ; q = from here x in
    trans (pairs-end uᴬ uᴮ uᶜ j δ p i) (sym (trans (pairs-end uᴬ uᴮ uᴱ j′ δ q i)
      (cong (λ y → decided i (merge (final δ t (fst y)) (final δ u (fst (snd y))))) (to-from here x))))
    where
    there : Derivation δ T z ≅ Pairs δ t v u w
    there = pairs≅ uᴬ uᴮ uᶜ j δ
    here : Derivation δ T′ z′ ≅ Pairs δ t v u w
    here = pairs≅ uᴬ uᴮ uᴱ j′ δ
    back : {X Y : Set} → X ≅ Y → Y ≅ X
    back f = iso (from f) (to f) (to-from f) (from-to f)
