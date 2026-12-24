{-# OPTIONS --safe --cubical-compatible #-}

-- A second route to the comparison (step CA10G, section 2), through CA9C's theorem on
-- joint computations. That theorem compares two FIXED sides, and `k` offers one side
-- for each intermediate value. So the value is put into the answer: with the answer
-- `(a , z)` the sides are fixed. Then the tag is forgotten, and no occurrence is lost.
-- The routes agree. This one needs equations of values to have one proof.
module CA10G.Tagged where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Link.Follow
open import Meaning.Approximation using (Prop; pair≡)
open import CA9C.Partial
open import CA9C.Pairs using (Pairs; Joint; joint; pairs≅; pairs-end; pair-prop; both-of)
open import CA10G.Sequence

------------------------------------------------------------------------
-- Tags

tag : {A B : Set} → A → Tree B → Tree (A × B)
tag a u = u >>=ᵀ λ b → ret (a , b)

keeping : {A B : Set} → Tree A → (A → Tree B) → Tree (A × B)
keeping t k = t >>=ᵀ λ a → tag a (k a)

tag≅  : {A B : Set} (δ : Decisions) (a : A) (u : Tree B) {v : A} {w : B} → Derivation δ (tag a u) (v , w) ≅ (a ≡ v) × Derivation δ u w
tag≅C : {A B : Set} (m : Maybe Bool) (δ : Decisions) (i : ID) (a : A) (l r : Tree B) {v : A} {w : B}
      → DerivationC m δ i (tag a l) (tag a r) (v , w) ≅ (a ≡ v) × DerivationC m δ i l r w
tag≅ δ a (ret b)        = iso (λ e → cong fst e , cong snd e) (λ { (e , f) → pair≡ e f }) eta (λ { (refl , refl) → refl })
  where
  eta : {A B : Set} {x y : A × B} (e : x ≡ y) → pair≡ (cong fst e) (cong snd e) ≡ e
  eta refl = refl
tag≅ δ a fail           = iso (λ ()) (λ { (_ , ()) }) (λ ()) (λ { (_ , ()) })
tag≅ δ a (choice i l r) = tag≅C (decided i δ) δ i a l r
tag≅C (just false) δ i a l r = tag≅ δ a l
tag≅C (just true)  δ i a l r = tag≅ δ a r
tag≅C nothing      δ i a l r = (tag≅ _ a l ⊎≅ tag≅ _ a r) ∘≅ iso
  (λ { (inl (e , d)) → e , inl d ; (inr (e , d)) → e , inr d }) (λ { (e , inl d) → inl (e , d) ; (e , inr d) → inr (e , d) })
  (λ { (inl _) → refl ; (inr _) → refl }) (λ { (_ , inl _) → refl ; (_ , inr _) → refl })

tag-final  : {A B : Set} (δ : Decisions) (a : A) (u : Tree B) {v : A} {w : B} (p : Derivation δ (tag a u) (v , w)) → final δ (tag a u) p ≡ final δ u (snd (to (tag≅ δ a u) p))
tag-finalC : {A B : Set} (m : Maybe Bool) (δ : Decisions) (i : ID) (a : A) (l r : Tree B) {v : A} {w : B} (p : DerivationC m δ i (tag a l) (tag a r) (v , w))
           → finalC m δ i (tag a l) (tag a r) p ≡ finalC m δ i l r (snd (to (tag≅C m δ i a l r) p))
tag-final δ a (ret b)        p = refl
tag-final δ a fail           ()
tag-final δ a (choice i l r) p = tag-finalC (decided i δ) δ i a l r p
tag-finalC (just false) δ i a l r p       = tag-final δ a l p
tag-finalC (just true)  δ i a l r p       = tag-final δ a r p
tag-finalC nothing      δ i a l r (inl p) = tag-final _ a l p
tag-finalC nothing      δ i a l r (inr p) = tag-final _ a r p

-- An answer `z` of the sequence is an answer `(a , z)` of the sequence that keeps
-- `a`, for exactly one `a`.
forget≅ : {A B : Set} (δ : Decisions) (t : Tree A) (k : A → Tree B) {z : B}
        → Σ A (λ a → Derivation δ (keeping t k) (a , z)) ≅ Derivation δ (t >>=ᵀ k) z
forget≅ {A} δ t k {z} = Σ≅ (λ a → then≅ δ t (λ x → tag x (k x)) ∘≅ Σ≅ λ x → Σ≅ λ d → tag≅ (final δ t d) x (k x)) ∘≅ iso
    (λ { (_ , x , d , _ , q) → x , d , q }) (λ { (x , d , q) → x , x , d , refl , q })
    (λ { (_ , x , d , refl , q) → refl }) (λ _ → refl) ∘≅ back (then≅ δ t k)
  where
  back : {X Y : Set} → X ≅ Y → Y ≅ X
  back f = iso (from f) (to f) (to-from f) (from-to f)

-- And it has decided the same.
forget-final : {A B : Set} (δ : Decisions) (t : Tree A) (k : A → Tree B) {z : B} (x : Σ A λ a → Derivation δ (keeping t k) (a , z))
             → final δ (keeping t k) (snd x) ≡ final δ (t >>=ᵀ k) (to (forget≅ δ t k) x)
forget-final {A} δ t k {z} (a , p) = trans (then-final δ t _ p) (go (to (then≅ δ t _) p))
  where
  untag : Threaded δ t (λ x → tag x (k x)) (a , z) → Threaded δ t k z
  untag (x , d , q) = x , d , snd (to (tag≅ (final δ t d) x (k x)) q)
  go : (y : Threaded δ t (λ x → tag x (k x)) (a , z))
     → final (final δ t (fst (snd y))) (tag (fst y) (k (fst y))) (snd (snd y)) ≡ final δ (t >>=ᵀ k) (from (then≅ δ t k) (untag y))
  go (x , d , q) = trans (tag-final (final δ t d) x (k x) q) (sym (trans (then-final δ t k (from (then≅ δ t k) y))
      (cong (λ y → final (final δ t (fst (snd y))) (k (fst y)) (snd (snd y))) (to-from (then≅ δ t k) y))))
    where
    y : Threaded δ t k z
    y = x , d , snd (to (tag≅ (final δ t d) x (k x)) q)

------------------------------------------------------------------------
-- The fixed sides

module _ {A B : Set} (t : Tree A) (k : A → Tree B) where

  joint-keeping : (a : A) (z : B) → Joint t a (k a) z (keeping t k) (a , z)
  joint-keeping a z = joint split λ ω e f → trans (follow-then ω t _ e) (follow-then ω (k a) _ f)
    where
    split : (ω : Decisions) → follow ω (keeping t k) ≡ just (a , z) → (follow ω t ≡ just a) × (follow ω (k a) ≡ just z)
    split ω e with follow-first ω t _ e
    ... | x , f , e′ with follow-first ω (k x) _ e′
    ... | y , g , h = trans f (cong just same) , trans (subst (λ x → follow ω (k x) ≡ just y) same g) (cong just (cong snd (just-injective h)))
      where
      same : x ≡ a
      same = cong fst (just-injective h)

-- One set of decisions keeps at most one occurrence, whatever its value.
occurs-once  : {A : Set} (δ ω : Decisions) (t : Tree A) (x y : Σ A (Derivation δ t)) → Into (final δ t (snd x)) ω → Into (final δ t (snd y)) ω → x ≡ y
occurs-onceC : {A : Set} (m : Maybe Bool) (δ ω : Decisions) (i : ID) (l r : Tree A) (x y : Σ A (DerivationC m δ i l r))
             → Into (finalC m δ i l r (snd x)) ω → Into (finalC m δ i l r (snd y)) ω → x ≡ y
occurs-once δ ω (ret w)        (_ , refl) (_ , refl) f g = refl
occurs-once δ ω (choice i l r) x y f g = occurs-onceC (decided i δ) δ ω i l r x y f g
occurs-onceC (just false) δ ω i l r x y f g = occurs-once δ ω l x y f g
occurs-onceC (just true)  δ ω i l r x y f g = occurs-once δ ω r x y f g
occurs-onceC nothing δ ω i l r (a , inl d) (b , inl e) f g = cong (λ { (a , d) → a , inl d }) (occurs-once _ ω l (a , d) (b , e) f g)
occurs-onceC nothing δ ω i l r (a , inr d) (b , inr e) f g = cong (λ { (a , d) → a , inr d }) (occurs-once _ ω r (a , d) (b , e) f g)
occurs-onceC nothing δ ω i l r (a , inl d) (b , inr e) f g = no-turn {ω = ω} i
  (f i false (final-keeps _ l d i false (decided-here i false δ))) (g i true (final-keeps _ r e i true (decided-here i true δ)))
occurs-onceC nothing δ ω i l r (a , inr d) (b , inl e) f g = no-turn {ω = ω} i
  (g i false (final-keeps _ l e i false (decided-here i false δ))) (f i true (final-keeps _ r d i true (decided-here i true δ)))

module _ {A B : Set} (uᴬ : {x y : A} → Prop (x ≡ y)) (uᴮ : {x y : B} → Prop (x ≡ y)) (δ : Decisions) (t : Tree A) (k : A → Tree B) {z : B} where

  by-tags : Σ A (λ a → Derivation δ (keeping t k) (a , z)) ≅ Dependent δ t k z
  by-tags = Σ≅ λ a → pairs≅ uᴬ uᴮ (pair-prop uᴬ uᴮ) (joint-keeping t k a z) δ

  -- An intermediate value with a pair is determined by any decisions that keep both.
  parts-once : (ω : Decisions) (x y : Dependent δ t k z)
             → Into (final δ t (fst (snd x))) ω → Into (final δ (k (fst x)) (fst (snd (snd x)))) ω
             → Into (final δ t (fst (snd y))) ω → Into (final δ (k (fst y)) (fst (snd (snd y)))) ω → x ≡ y
  parts-once ω (a , d , e , c) (b , d′ , e′ , c′) f g f′ g′ = go (occurs-once δ ω t (a , d) (b , d′) f f′) e e′ c c′ g g′
    where
    go : {x y : Σ A (Derivation δ t)} → x ≡ y → (e : Derivation δ (k (fst x)) z) (e′ : Derivation δ (k (fst y)) z)
       → (c : Compatible (final δ t (snd x)) (final δ (k (fst x)) e)) (c′ : Compatible (final δ t (snd y)) (final δ (k (fst y)) e′))
       → Into (final δ (k (fst x)) e) ω → Into (final δ (k (fst y)) e′) ω → _≡_ {A = Dependent δ t k z} (fst x , snd x , e , c) (fst y , snd y , e′ , c′)
    go {x} refl e e′ c c′ g g′ = same (led-once uᴮ δ ω (k (fst x)) e e′ g g′) c c′
      where
      same : {e e′ : Derivation δ (k (fst x)) z} → e ≡ e′ → (c : Compatible (final δ t (snd x)) (final δ (k (fst x)) e)) (c′ : Compatible (final δ t (snd x)) (final δ (k (fst x)) e′))
           → _≡_ {A = Dependent δ t k z} (fst x , snd x , e , c) (fst x , snd x , e′ , c′)
      same {e} refl c c′ = cong (λ c → fst x , snd x , e , c) (compatible-prop (final δ t (snd x)) (final δ (k (fst x)) e) c c′)

  -- Both routes give the same value and the same pair.
  routes-agree : (p : Derivation δ (t >>=ᵀ k) z) → to (dependent≅ δ t k) p ≡ to by-tags (from (forget≅ δ t k) p)
  routes-agree p = parts-once (final δ (t >>=ᵀ k) p) x y (left-in l) (right-in l) (within (F y) (left-in r)) (within (G y) (right-in r))
    where
    p′ : Σ A λ a → Derivation δ (keeping t k) (a , z)
    p′ = from (forget≅ δ t k) p
    x y : Dependent δ t k z
    x = to (dependent≅ δ t k) p
    y = to by-tags p′
    F G : Dependent δ t k z → Decisions
    F x = final δ t (fst (snd x))
    G x = final δ (k (fst x)) (fst (snd (snd x)))
    l : Least (F x) (G x) (final δ (t >>=ᵀ k) p)
    l = dependent-least δ t k p
    r : Least (F y) (G y) (merge (F y) (G y))
    r = merge-least (F y) (G y) (agrees (F y) (G y) (snd (snd (snd y))))
    same-end : final δ (keeping t k) (snd p′) ≡ final δ (t >>=ᵀ k) p
    same-end = trans (forget-final δ t k p′) (cong (final δ (t >>=ᵀ k)) (to-from (forget≅ δ t k) p))
    within : (ε : Decisions) → Into ε (merge (F y) (G y)) → Into ε (final δ (t >>=ᵀ k) p)
    within ε f i b e = trans (cong (decided i) (sym same-end))
      (trans (pairs-end uᴬ uᴮ (pair-prop uᴬ uᴮ) (joint-keeping t k (fst p′) z) δ (snd p′) i) (f i b e))

------------------------------------------------------------------------
-- For the sequence that keeps `a`, the first route gives the comparison at fixed
-- values too. CA9C's pair of two trees is the case of a constant `k`, so its theorem
-- holds for actual pairs without its premises.

keeping≅ : {A B : Set} (δ : Decisions) (t : Tree A) (k : A → Tree B) {a : A} {z : B} → Derivation δ (keeping t k) (a , z) ≅ Pairs δ t a (k a) z
keeping≅ δ t k {a} = then≅ δ t _ ∘≅ Σ≅ (λ x → Σ≅ λ d → tag≅ (final δ t d) x (k x)) ∘≅ iso
    (λ { (_ , d , refl , q) → d , q }) (λ { (d , q) → a , d , refl , q }) (λ { (_ , d , refl , q) → refl }) (λ _ → refl)
  ∘≅ Σ≅ λ d → restart≅ δ (final δ t d) (k a) (final-keeps δ t d)

both-of≅ : {A B : Set} (δ : Decisions) (t : Tree A) (u : Tree B) {v : A} {w : B} → Derivation δ (both-of t u) (v , w) ≅ Pairs δ t v u w
both-of≅ δ t u = keeping≅ δ t (λ _ → u)

------------------------------------------------------------------------
-- The two premises on equations are really needed by CA9C's theorem, because `Joint`
-- says nothing of them. If it held without them, for these three trees with one
-- answer each, then every equation in `A` would have one proof. The core doesn't prove
-- that of all types. `dependent≅` speaks of a tree that is given, and needs neither.

one-answer : {A : Set} (a : A) → Joint (ret a) a (ret tt) tt (ret tt) tt
one-answer a = joint (λ ω _ → refl , refl) (λ ω _ _ → refl)

premise-needed : {A : Set} (a : A) → Derivation [] (ret tt) tt ≅ Pairs [] (ret a) a (ret tt) tt → Prop (a ≡ a)
premise-needed a f p q = cong fst (trans (sym (to-from f (p , refl , tt))) (trans (cong (to f) (unique (λ _ _ → yes refl) _ _)) (to-from f (q , refl , tt))))
