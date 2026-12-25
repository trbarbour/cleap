{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13G, part 2. How two computations are compared: their derivations correspond
-- one to one, and corresponding ones end with the SAME LIST of decisions, in the same
-- order. So multiplicity, labels, order of asking and price are all kept. The runtime's
-- `Link.Follow.Corresponds` asks for less, namely the same lookups.
module CA13G.Same where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Link.Follow
open import CA10G.Sequence using (Threaded; then≅; then-final)

private variable
  A B C D : Set

flipped : A ≅ B → B ≅ A
flipped f = iso (from f) (to f) (to-from f) (from-to f)

nobody : (A → ⊥) → (B → ⊥) → A ≅ B
nobody f g = iso (λ a → ⊥-elim (f a)) (λ b → ⊥-elim (g b)) (λ a → ⊥-elim (f a)) (λ b → ⊥-elim (g b))

infix 3 _⊢_≋_
-- An answer of a tree, and the comparison of two of them.
Answer : Set → Set
Answer A = Tree A × A

Ways : Decisions → Answer A → Set
Ways δ (t , v) = Derivation δ t v

end : (δ : Decisions) (x : Answer A) → Ways δ x → Decisions
end δ (t , v) = final δ t

record _⊢_≋_ {A B : Set} (δ : Decisions) (x : Answer A) (y : Answer B) : Set where
  constructor same
  field
    ways : Ways δ x ≅ Ways δ y
    ends : (d : Ways δ x) → end δ x d ≡ end δ y (to ways d)
open _⊢_≋_ public

same-refl : {δ : Decisions} {x : Answer A} → δ ⊢ x ≋ x
same-refl = same id≅ λ _ → refl

same-trans : {δ : Decisions} {x : Answer A} {y : Answer B} {z : Answer C} → δ ⊢ x ≋ y → δ ⊢ y ≋ z → δ ⊢ x ≋ z
same-trans (same c e) (same c′ e′) = same (c ∘≅ c′) λ d → trans (e d) (e′ (to c d))

same-sym : {δ : Decisions} {x : Answer A} {y : Answer B} → δ ⊢ x ≋ y → δ ⊢ y ≋ x
same-sym {δ = δ} {x} {y} (same c e) = same (flipped c) λ d → sym (trans (e (from c d)) (cong (end δ y) (to-from c d)))

-- Neither has a derivation.
same-none : {δ : Decisions} {x : Answer A} {y : Answer B} → (Ways δ x → ⊥) → (Ways δ y → ⊥) → δ ⊢ x ≋ y
same-none f g = same (nobody f g) λ d → ⊥-elim (f d)

same-ret : {δ : Decisions} {a v : A} {b w : B} → (a ≡ v) ≅ (b ≡ w) → δ ⊢ (ret a , v) ≋ (ret b , w)
same-ret c = same c λ _ → refl

-- One proof of each equation, on both sides.
yes-yes : {a : A} {b : B} → Discrete A → Discrete B → (a ≡ a) ≅ (b ≡ b)
yes-yes u v = iso (λ _ → refl) (λ _ → refl) (λ e → unique u refl e) (λ e → unique v refl e)

tts : Discrete ⊤
tts _ _ = yes refl

-- Both ask the same choice.
same-choice : {i : ID} {l r : Tree A} {l′ r′ : Tree B} {v : A} {w : B}
            → ((δ : Decisions) → δ ⊢ (l , v) ≋ (l′ , w)) → ((δ : Decisions) → δ ⊢ (r , v) ≋ (r′ , w))
            → (δ : Decisions) → δ ⊢ (choice i l r , v) ≋ (choice i l′ r′ , w)
same-choice {i = i} {l} {r} {l′} {r′} {v} {w} f g δ = same (turn (decided i δ)) (kept (decided i δ))
  where
  turn : (m : Maybe Bool) → DerivationC m δ i l r v ≅ DerivationC m δ i l′ r′ w
  turn (just false) = ways (f δ)
  turn (just true)  = ways (g δ)
  turn nothing      = ways (f _) ⊎≅ ways (g _)
  kept : (m : Maybe Bool) (d : DerivationC m δ i l r v) → finalC m δ i l r d ≡ finalC m δ i l′ r′ (to (turn m) d)
  kept (just false) d       = ends (f δ) d
  kept (just true)  d       = ends (g δ) d
  kept nothing      (inl d) = ends (f _) d
  kept nothing      (inr d) = ends (g _) d

------------------------------------------------------------------------
-- In sequence

-- What no continuation gives, the whole doesn't.
then-none : (δ : Decisions) (t : Tree A) (k : A → Tree B) {z : B} → ((δ : Decisions) (a : A) → Derivation δ (k a) z → ⊥) → Derivation δ (t >>=ᵀ k) z → ⊥
then-none δ t k n p = let a , d , q = to (then≅ δ t k) p in n _ a q

private
  -- If only `x` can be there, it is there.
  module At {A : Set} (discrete : Discrete A) (P : A → Set) (x : A) (N : (a : A) → P a → a ≡ x) where
    move : (a : A) → a ≡ x → P a → P x
    move a refl p = p
    moved : (a : A) (e : a ≡ x) (p : P a) → _≡_ {A = Σ A P} (x , move a e p) (a , p)
    moved a refl p = refl
    stays : (e : x ≡ x) (p : P x) → move x e p ≡ p
    stays e p = cong (λ e → move x e p) (unique discrete e refl)
    at≅ : Σ A P ≅ P x
    at≅ = iso (λ { (a , p) → move a (N a p) p }) (λ p → x , p) (λ { (a , p) → moved a (N a p) p }) (λ p → stays (N x p) p)

  decisions : Discrete Decisions
  decisions []            []            = yes refl
  decisions []            (_ ∷ _)       = no λ e → subst (λ { [] → ⊤ ; (_ ∷ _) → ⊥ }) e tt
  decisions (_ ∷ _)       []            = no λ e → subst (λ { [] → ⊥ ; (_ ∷ _) → ⊤ }) e tt
  decisions ((i , b) ∷ δ) ((j , c) ∷ ω) with same-id (b ∷ i) (c ∷ j) | decisions δ ω
  ... | yes e | yes f = yes (put (cong entry-of e) f)
    where
    entry-of : ID → ID × Bool
    entry-of []      = i , b
    entry-of (b ∷ i) = i , b
    put : {x y : ID × Bool} {δ ω : Decisions} → x ≡ y → δ ≡ ω → (x ∷ δ) ≡ (y ∷ ω)
    put refl refl = refl
  ... | no n  | _     = no λ e → n (cong (λ { [] → [] ; ((i , b) ∷ _) → b ∷ i }) e)
  ... | yes _ | no n  = no λ e → n (cong (λ { [] → [] ; (_ ∷ δ) → δ }) e)

  -- A family over the states at the end, along a correspondence that keeps those.
  module Along {X Y : Set} (h : X ≅ Y) (g : Y → Decisions) (F : Decisions → Set) where
    fixed : {δ : Decisions} (s : δ ≡ δ) (e : F δ) → subst F s e ≡ e
    fixed s e = cong (λ s → subst F s e) (unique decisions s refl)
    along≅ : Σ X (λ a → F (g (to h a))) ≅ Σ Y (λ b → F (g b))
    along≅ = iso (λ { (a , e) → to h a , e }) (λ { (b , e) → from h b , subst F (cong g (sym (to-from h b))) e })
      (λ { (a , e) → nearly (from-to h a) (cong g (sym (to-from h (to h a)))) e }) (λ { (b , e) → opposite (to-from h b) (cong g (sym (to-from h b))) e })
      where
      nearly : {a a′ : X} (q : a′ ≡ a) (s : g (to h a) ≡ g (to h a′)) (e : F (g (to h a))) → _≡_ {A = Σ X λ a → F (g (to h a))} (a′ , subst F s e) (a , e)
      nearly {a} refl s e = cong (a ,_) (fixed s e)
      opposite : {b b′ : Y} (q : b′ ≡ b) (s : g b ≡ g b′) (e : F (g b)) → _≡_ {A = Σ Y λ b → F (g b)} (b′ , subst F s e) (b , e)
      opposite {b} refl s e = cong (b ,_) (fixed s e)

-- The first part on the left can give any value, and only `x` leads to `r`. On the
-- right the first part is a demand: it has no value, and it succeeds in the ways in
-- which the first part on the left gives `x`.
module _ (discrete : Discrete A) {t : Tree A} {k : A → Tree B} {x : A} {r : B} {u : Tree ⊤} {m : Tree D} {w : D}
  (f : (δ : Decisions) → δ ⊢ (t , x) ≋ (u , tt)) (n : (δ : Decisions) (a : A) → Derivation δ (k a) r → a ≡ x)
  (g : (δ : Decisions) → δ ⊢ (k x , r) ≋ (m , w)) (δ : Decisions) where

  private
    P : A → Set
    P a = Σ (Derivation δ t a) λ d → Derivation (final δ t d) (k a) r
    Q : Set
    Q = Σ (Derivation δ u tt) λ d → Derivation (final δ u d) m w
    N : (a : A) → P a → a ≡ x
    N a (d , q) = n _ a q
    module X = At discrete P x N
    c : Derivation δ t x ≅ Derivation δ u tt
    c = ways (f δ)
    F : Decisions → Set
    F θ = Derivation θ m w

    endP : (a : A) → P a → Decisions
    endP a (d , q) = final (final δ t d) (k a) q

    shift : {θ ω : Decisions} → θ ≡ ω → F θ ≅ F ω
    shift refl = id≅
    shift-end : {θ ω : Decisions} (e : θ ≡ ω) (q : F θ) → final ω m (to (shift e) q) ≡ final θ m q
    shift-end refl q = refl

    rows : Σ A P ≅ Q
    rows = X.at≅ ∘≅ Σ≅ (λ d → ways (g (final δ t d)) ∘≅ shift (ends (f δ) d)) ∘≅ Along.along≅ c (final δ u) F

    first-value : (a : A) (e : a ≡ x) (p : P a) → endP a p ≡ endP x (X.move a e p)
    first-value a refl p = refl

    row-ends : (p : P x) → endP x p ≡ final (final δ u (to c (fst p))) m (to (shift (ends (f δ) (fst p))) (to (ways (g (final δ t (fst p)))) (snd p)))
    row-ends (d , q) = trans (ends (g (final δ t d)) q) (sym (shift-end (ends (f δ) d) _))

    demanded : Threaded δ u (λ _ → m) w ≅ Q
    demanded = iso (λ { (_ , z) → z }) (λ z → tt , z) (λ _ → refl) (λ _ → refl)

    -- The state at the end, from the cut version.
    whole-end : (z : Q) → final δ (u >>=ᵀ λ _ → m) (from (then≅ δ u (λ _ → m)) (tt , z)) ≡ final (final δ u (fst z)) m (snd z)
    whole-end z = trans (then-final δ u (λ _ → m) (from (then≅ δ u (λ _ → m)) (tt , z)))
      (cong (λ { (_ , d , q) → final (final δ u d) m q }) (to-from (then≅ δ u (λ _ → m)) (tt , z)))

  same-then : δ ⊢ ((t >>=ᵀ k) , r) ≋ ((u >>=ᵀ λ _ → m) , w)
  same-then = same (then≅ δ t k ∘≅ rows ∘≅ flipped (then≅ δ u (λ _ → m) ∘≅ demanded)) λ p →
    let a , z = to (then≅ δ t k) p in
    trans (then-final δ t k p) (trans (first-value a (N a z) z) (trans (row-ends (X.move a (N a z) z)) (sym (whole-end (to rows (a , z))))))

dropped : (u : Tree ⊤) (δ : Decisions) → δ ⊢ ((u >>=ᵀ λ _ → ret tt) , tt) ≋ (u , tt)
dropped (ret _)        δ = same-refl
dropped fail           δ = same-refl
dropped (choice i l r) δ = same-choice (dropped l) (dropped r) δ

-- A result put together from the last value.
same-map : {t : Tree A} {f : A → B} {v : A} {u : Tree ⊤} → Discrete A → Discrete B → ((a : A) → f a ≡ f v → a ≡ v)
         → ((δ : Decisions) → δ ⊢ (t , v) ≋ (u , tt)) → (δ : Decisions) → δ ⊢ ((t >>=ᵀ λ a → ret (f a)) , f v) ≋ (u , tt)
same-map {t = t} {f} {v} {u} dᴬ dᴮ n s δ = same-trans (same-then dᴬ {k = λ a → ret (f a)} {m = ret tt} {w = tt} s (λ _ a e → n a e)
    (λ δ → same-ret (yes-yes dᴮ tts)) δ) (dropped u δ)

------------------------------------------------------------------------
-- Read under decisions that are all given at once, the two say the same

same-follow : {t : Tree A} {v : A} {u : Tree B} {w : B} → [] ⊢ (t , v) ≋ (u , w) → (ω : Decisions) → follow ω t ≡ just v → follow ω u ≡ just w
same-follow {t = t} {u = u} (same c k) ω e = let d , f = led [] ω t (λ _ _ x → ⊥-elim (nothing≢just x)) e in
  followed [] ω u (to c d) λ i b x → f i b (trans (cong (decided i) (k d)) x)
