{-# OPTIONS --safe --cubical-compatible #-}

-- The main result of step CA10G: the derivations of `t >>=ᵀ k` are, one to one, an
-- intermediate value `a` with a compatible pair of derivations of `t` and of `k a`,
-- both made from the SAME earlier decisions. The left side hands on what `t` decided.
--
-- It goes in two steps, each by recursion on a tree. `then≅` cuts a derivation where
-- `t` ends, and still hands the decisions on. `restart≅` lets the second part begin
-- again without them. Neither assumes anything of equality in the types of values.
module CA10G.Sequence where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies using (_occurs-in_)
open import Link.Follow
open import CA9C.Partial
open import CA9C.Pairs using (Pairs)
open import CA9C.Universal using (Occ; was-read)

------------------------------------------------------------------------
-- 1. Cut where the first computation ends

Threaded : {A B : Set} → Decisions → Tree A → (A → Tree B) → B → Set
Threaded {A} δ t k z = Σ A λ a → Σ (Derivation δ t a) λ d → Derivation (final δ t d) (k a) z

private
  ThreadedC : {A B : Set} → Maybe Bool → Decisions → ID → Tree A → Tree A → (A → Tree B) → B → Set
  ThreadedC {A} m δ i l r k z = Σ A λ a → Σ (DerivationC m δ i l r a) λ d → Derivation (finalC m δ i l r d) (k a) z

  -- A choice made in the first part belongs to that part.
  sides : {A : Set} {P Q : A → Set} {R : (a : A) → P a ⊎ Q a → Set}
        → (Σ A λ a → Σ (P a) λ p → R a (inl p)) ⊎ (Σ A λ a → Σ (Q a) λ q → R a (inr q)) ≅ (Σ A λ a → Σ (P a ⊎ Q a) (R a))
  sides = iso (λ { (inl (a , p , r)) → a , inl p , r ; (inr (a , q , r)) → a , inr q , r })
              (λ { (a , inl p , r) → inl (a , p , r) ; (a , inr q , r) → inr (a , q , r) })
              (λ { (inl _) → refl ; (inr _) → refl }) (λ { (_ , inl _ , _) → refl ; (_ , inr _ , _) → refl })

then≅  : {A B : Set} (δ : Decisions) (t : Tree A) (k : A → Tree B) {z : B} → Derivation δ (t >>=ᵀ k) z ≅ Threaded δ t k z
then≅C : {A B : Set} (m : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) (k : A → Tree B) {z : B}
       → DerivationC m δ i (l >>=ᵀ k) (r >>=ᵀ k) z ≅ ThreadedC m δ i l r k z
then≅ δ (ret a)        k = iso (λ q → a , refl , q) (λ { (_ , refl , q) → q }) (λ _ → refl) (λ { (_ , refl , q) → refl })
then≅ δ fail           k = iso (λ ()) (λ { (_ , () , _) }) (λ ()) (λ { (_ , () , _) })
then≅ δ (choice i l r) k = then≅C (decided i δ) δ i l r k
then≅C (just false) δ i l r k = then≅ δ l k
then≅C (just true)  δ i l r k = then≅ δ r k
then≅C nothing      δ i l r k = (then≅ _ l k ⊎≅ then≅ _ r k) ∘≅ sides

-- The state at the end is the very same list.
then-final  : {A B : Set} (δ : Decisions) (t : Tree A) (k : A → Tree B) {z : B} (p : Derivation δ (t >>=ᵀ k) z)
            → let a , d , q = to (then≅ δ t k) p in final δ (t >>=ᵀ k) p ≡ final (final δ t d) (k a) q
then-finalC : {A B : Set} (m : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) (k : A → Tree B) {z : B}
            → (p : DerivationC m δ i (l >>=ᵀ k) (r >>=ᵀ k) z)
            → let a , d , q = to (then≅C m δ i l r k) p in finalC m δ i (l >>=ᵀ k) (r >>=ᵀ k) p ≡ final (finalC m δ i l r d) (k a) q
then-final δ (ret a)        k p = refl
then-final δ fail           k ()
then-final δ (choice i l r) k p = then-finalC (decided i δ) δ i l r k p
then-finalC (just false) δ i l r k p       = then-final δ l k p
then-finalC (just true)  δ i l r k p       = then-final δ r k p
then-finalC nothing      δ i l r k (inl p) = then-final _ l k p
then-finalC nothing      δ i l r k (inr p) = then-final _ r k p

------------------------------------------------------------------------
-- 2. Begin again with fewer decisions

-- `θ` keeps `δ`, and may hold more. What `u` can do from `θ` is what it can do from
-- `δ` without contradicting `θ`. Where `u` meets a choice that only `θ` has decided,
-- the derivation from `δ` takes that alternative itself and so records it again. What
-- `u` never meets is recorded nowhere, and that is how the rest of `θ` disappears.
Apart-from : {B : Set} → Decisions → Decisions → Tree B → B → Set
Apart-from δ θ u z = Σ (Derivation δ u z) λ e → Compatible θ (final δ u e)

private
  Apart-fromC : {B : Set} → Maybe Bool → Decisions → Decisions → ID → Tree B → Tree B → B → Set
  Apart-fromC m δ θ i l r z = Σ (DerivationC m δ i l r z) λ e → Compatible θ (finalC m δ i l r e)

  mid-iso : {P : Set} {C D : P → Set} → ((p : P) → C p → D p) → ((p : P) → D p → C p)
          → ((p : P) (x y : C p) → x ≡ y) → ((p : P) (x y : D p) → x ≡ y) → Σ P C ≅ Σ P D
  mid-iso f g u v = Σ≅ λ p → iso (f p) (g p) (λ c → u p _ c) (λ d → v p _ d)

  only-left : {P Q : Set} {C : P ⊎ Q → Set} → ((q : Q) → C (inr q) → ⊥) → Σ P (λ p → C (inl p)) ≅ Σ (P ⊎ Q) C
  only-left n = iso (λ { (p , c) → inl p , c }) (λ { (inl p , c) → p , c ; (inr q , c) → ⊥-elim (n q c) })
    (λ _ → refl) (λ { (inl p , c) → refl ; (inr q , c) → ⊥-elim (n q c) })
  only-right : {P Q : Set} {C : P ⊎ Q → Set} → ((p : P) → C (inl p) → ⊥) → Σ Q (λ q → C (inr q)) ≅ Σ (P ⊎ Q) C
  only-right n = iso (λ { (q , c) → inr q , c }) (λ { (inr q , c) → q , c ; (inl p , c) → ⊥-elim (n p c) })
    (λ _ → refl) (λ { (inr q , c) → refl ; (inl p , c) → ⊥-elim (n p c) })
  either-side : {P Q : Set} {C : P ⊎ Q → Set} → Σ P (λ p → C (inl p)) ⊎ Σ Q (λ q → C (inr q)) ≅ Σ (P ⊎ Q) C
  either-side = iso (λ { (inl (p , c)) → inl p , c ; (inr (q , c)) → inr q , c }) (λ { (inl p , c) → inl (p , c) ; (inr q , c) → inr (q , c) })
    (λ { (inl _) → refl ; (inr _) → refl }) (λ { (inl _ , _) → refl ; (inr _ , _) → refl })

  -- After the turn `b` at `i`, the derivation has that turn in its report.
  turned : {B : Set} {z : B} (δ : Decisions) (i : ID) (b : Bool) (u : Tree B) (e : Derivation ((i , b) ∷ δ) u z)
         → decided i (final ((i , b) ∷ δ) u e) ≡ just b
  turned δ i b u e = final-keeps _ u e i b (decided-here i b δ)

  -- So it makes no difference whether the other side is told of the turn too.
  untold : (θ ε : Decisions) (i : ID) (b : Bool) → decided i θ ≡ nothing → Compatible ((i , b) ∷ θ) ε → Compatible θ ε
  untold θ ε i b n c = is-compatible θ ε λ j x y e → agrees ((i , b) ∷ θ) ε c j x y (into-new θ i b n j x e)
  told : (θ ε : Decisions) (i : ID) (b : Bool) → decided i ε ≡ just b → Compatible θ ε → Compatible ((i , b) ∷ θ) ε
  told θ ε i b h c = is-compatible ((i , b) ∷ θ) ε λ j x y e f → go j x y (same-id j i) e f
    where
    go : (j : ID) (x y : Bool) → Dec (j ≡ i) → decided j ((i , b) ∷ θ) ≡ just x → decided j ε ≡ just y → x ≡ y
    go j x y (yes s) e f = just-injective (trans (trans (sym e) (subst (λ j → decided j ((i , b) ∷ θ) ≡ just b) (sym s) (decided-here i b θ)))
      (trans (sym h) (subst (λ j → decided j ε ≡ just y) s f)))
    go j x y (no n)  e f = agrees θ ε c j x y (trans (sym (decided-other j i b θ n)) e) f

  wrong-turn : (θ ε : Decisions) (i : ID) {b c : Bool} → (b ≡ c → ⊥) → decided i θ ≡ just b → decided i ε ≡ just c → Compatible θ ε → ⊥
  wrong-turn θ ε i n e f c = n (agrees θ ε c i _ _ e f)

  into-turn : (δ θ : Decisions) (i : ID) (b : Bool) → Into δ θ → decided i θ ≡ nothing → Into ((i , b) ∷ δ) ((i , b) ∷ θ)
  into-turn δ θ i b f n = into-more δ ((i , b) ∷ θ) i b (into-trans δ θ ((i , b) ∷ θ) f (into-new θ i b n)) (decided-here i b θ)

restart≅  : {B : Set} (δ θ : Decisions) (u : Tree B) {z : B} → Into δ θ → Derivation θ u z ≅ Apart-from δ θ u z
restart≅C : {B : Set} (m n : Maybe Bool) (δ θ : Decisions) (i : ID) (l r : Tree B) {z : B} → decided i δ ≡ m → decided i θ ≡ n → Into δ θ
          → DerivationC n θ i l r z ≅ Apart-fromC m δ θ i l r z
restart≅ δ θ (ret w)        f = iso (λ e → e , is-compatible θ δ (common θ δ θ (into-refl θ) f)) fst (λ _ → refl)
                                    (λ { (e , c) → cong (e ,_) (compatible-prop θ δ _ c) })
restart≅ δ θ fail           f = iso (λ ()) (λ { (() , _) }) (λ ()) (λ { (() , _) })
restart≅ δ θ (choice i l r) f = restart≅C (decided i δ) (decided i θ) δ θ i l r refl refl f
restart≅C (just false) (just false) δ θ i l r a b f = restart≅ δ θ l f
restart≅C (just true)  (just true)  δ θ i l r a b f = restart≅ δ θ r f
restart≅C (just false) (just true)  δ θ i l r a b f = no-turn {ω = θ} i (f i false a) b
restart≅C (just true)  (just false) δ θ i l r a b f = no-turn {ω = θ} i b (f i true a)
restart≅C (just x)     nothing      δ θ i l r a b f = ⊥-elim (nothing≢just (trans (sym b) (f i x a)))
restart≅C nothing      (just false) δ θ i l r a b f = restart≅ _ θ l (into-more δ θ i false f b)
  ∘≅ only-left  λ e → wrong-turn θ (final _ r e) i false≢true b (turned δ i true r e)
restart≅C nothing      (just true)  δ θ i l r a b f = restart≅ _ θ r (into-more δ θ i true f b)
  ∘≅ only-right λ e → wrong-turn θ (final _ l e) i (λ s → false≢true (sym s)) b (turned δ i false l e)
restart≅C {B} nothing  nothing      δ θ i l r {z} a b f = (half false l ⊎≅ half true r) ∘≅ either-side
  where
  half : (x : Bool) (u : Tree B) → Derivation ((i , x) ∷ θ) u z ≅ Σ (Derivation ((i , x) ∷ δ) u z) λ e → Compatible θ (final _ u e)
  half x u = restart≅ ((i , x) ∷ δ) ((i , x) ∷ θ) u (into-turn δ θ i x f b) ∘≅ mid-iso
    (λ e → untold θ (final _ u e) i x b) (λ e → told θ (final _ u e) i x (turned δ i x u e))
    (λ e → compatible-prop ((i , x) ∷ θ) (final _ u e)) (λ e → compatible-prop θ (final _ u e))

-- Together the two states say what the continued derivation has decided.
restart-end  : {B : Set} (δ θ : Decisions) (u : Tree B) {z : B} (f : Into δ θ) (q : Derivation θ u z)
             → final θ u q ≈ merge θ (final δ u (fst (to (restart≅ δ θ u f) q)))
restart-endC : {B : Set} (m n : Maybe Bool) (δ θ : Decisions) (i : ID) (l r : Tree B) {z : B} (a : decided i δ ≡ m) (b : decided i θ ≡ n)
             → (f : Into δ θ) (q : DerivationC n θ i l r z) → finalC n θ i l r q ≈ merge θ (finalC m δ i l r (fst (to (restart≅C m n δ θ i l r a b f) q)))
restart-end δ θ (ret w)        f q = into-both θ (merge θ δ) (left-in (merge-least θ δ (common θ δ θ (into-refl θ) f))) (merge-below θ δ θ (into-refl θ) f)
restart-end δ θ (choice i l r) f q = restart-endC (decided i δ) (decided i θ) δ θ i l r refl refl f q
restart-endC (just false) (just false) δ θ i l r a b f q = restart-end δ θ l f q
restart-endC (just true)  (just true)  δ θ i l r a b f q = restart-end δ θ r f q
restart-endC (just false) (just true)  δ θ i l r a b f q = no-turn {ω = θ} i (f i false a) b
restart-endC (just true)  (just false) δ θ i l r a b f q = no-turn {ω = θ} i b (f i true a)
restart-endC (just x)     nothing      δ θ i l r a b f q = ⊥-elim (nothing≢just (trans (sym b) (f i x a)))
restart-endC nothing      (just false) δ θ i l r a b f q = restart-end _ θ l (into-more δ θ i false f b) q
restart-endC nothing      (just true)  δ θ i l r a b f q = restart-end _ θ r (into-more δ θ i true f b) q
restart-endC {B} nothing  nothing      δ θ i l r {z} a b f = λ { (inl q) → half false l q ; (inr q) → half true r q }
  where
  half : (x : Bool) (u : Tree B) (q : Derivation ((i , x) ∷ θ) u z)
       → final ((i , x) ∷ θ) u q ≈ merge θ (final ((i , x) ∷ δ) u (fst (to (restart≅ ((i , x) ∷ δ) ((i , x) ∷ θ) u (into-turn δ θ i x f b)) q)))
  half x u q = ≈-trans {final _ u q} {merge ((i , x) ∷ θ) ε} {merge θ ε} (restart-end _ _ u _ q)
      (into-both (merge ((i , x) ∷ θ) ε) (merge θ ε)
        (merge-below ((i , x) ∷ θ) ε (merge θ ε) (into-more θ (merge θ ε) i x (left-in joined) (right-in joined i x (turned δ i x u (fst e)))) (right-in joined))
        (merge-below θ ε (merge ((i , x) ∷ θ) ε) (into-trans θ ((i , x) ∷ θ) (merge ((i , x) ∷ θ) ε) (into-new θ i x b) (left-in whole)) (right-in whole)))
    where
    e = to (restart≅ ((i , x) ∷ δ) ((i , x) ∷ θ) u (into-turn δ θ i x f b)) q
    ε = final ((i , x) ∷ δ) u (fst e)
    whole : Least ((i , x) ∷ θ) ε (merge ((i , x) ∷ θ) ε)
    whole = merge-least _ ε (agrees _ ε (snd e))
    joined : Least θ ε (merge θ ε)
    joined = merge-least θ ε (agrees θ ε (untold θ ε i x b (snd e)))

------------------------------------------------------------------------
-- 3. The comparison

Dependent : {A B : Set} → Decisions → Tree A → (A → Tree B) → B → Set
Dependent {A} δ t k z = Σ A λ a → Pairs δ t a (k a) z

module _ {A B : Set} (δ : Decisions) (t : Tree A) (k : A → Tree B) {z : B} where

  -- For any finite trees, from any decisions, with no premise.
  dependent≅ : Derivation δ (t >>=ᵀ k) z ≅ Dependent δ t k z
  dependent≅ = then≅ δ t k ∘≅ Σ≅ λ a → Σ≅ λ d → restart≅ δ (final δ t d) (k a) (final-keeps δ t d)

  -- The whole has decided the union of what its two parts decided on their own,
  dependent-end : (p : Derivation δ (t >>=ᵀ k) z) → let a , d , e , _ = to dependent≅ p in final δ (t >>=ᵀ k) p ≈ merge (final δ t d) (final δ (k a) e)
  dependent-end p i = let a , d , q = to (then≅ δ t k) p in
    trans (cong (decided i) (then-final δ t k p)) (restart-end δ (final δ t d) (k a) (final-keeps δ t d) q i)

  -- which is their least common extension.
  dependent-least : (p : Derivation δ (t >>=ᵀ k) z) → let a , d , e , _ = to dependent≅ p in Least (final δ t d) (final δ (k a) e) (final δ (t >>=ᵀ k) p)
  dependent-least p = let a , d , e , c = to dependent≅ p in least-≈ (final δ t d) (final δ (k a) e) (dependent-end p) (merge-least _ _ (agrees (final δ t d) (final δ (k a) e) c))
    where
    least-≈ : (δ ε : Decisions) {μ ν : Decisions} → μ ≈ ν → Least δ ε ν → Least δ ε μ
    least-≈ δ ε {μ} {ν} s l = least (into-trans δ ν μ (left-in l) over) (into-trans ε ν μ (right-in l) over) λ ω f g → into-trans μ ν ω (into-≈ {μ} {ν} s) (below l ω f g)
      where
      over : Into ν μ
      over = into-≈ {ν} {μ} (≈-sym {μ} {ν} s)

  -- What the second part reports was there before both, or is a choice of its own. No
  -- decision of `t` alone is left in it.
  second-own : (x : Dependent δ t k z) (i : ID) (b : Bool) → decided i (final δ (k (fst x)) (fst (snd (snd x)))) ≡ just b
             → (decided i δ ≡ just b) ⊎ (i occurs-in k (fst x))
  second-own (a , _ , e , _) = was-read δ (k a) e

-- Over all values at the end: an occurrence of the first computation, then one of the
-- computation that its value selects. Two ways to reach one `a` stay two.
occurrences-then : {A B : Set} (t : Tree A) (k : A → Tree B)
                 → Occ (t >>=ᵀ k) ≅ Σ (Occ t) λ x → Σ (Occ (k (fst x))) λ y → Compatible (final [] t (snd x)) (final [] (k (fst x)) (snd y))
occurrences-then t k = Σ≅ (λ z → dependent≅ [] t k) ∘≅ iso
  (λ { (z , a , d , e , c) → (a , d) , (z , e) , c }) (λ { ((a , d) , (z , e) , c) → z , a , d , e , c }) (λ _ → refl) (λ _ → refl)

-- A continuation that ignores the value forgets no occurrence of the first part.
ignoring : {A B : Set} (δ : Decisions) (t : Tree A) (u : Tree B) {z : B}
         → Derivation δ (t >>=ᵀ λ _ → u) z ≅ Σ (Σ A (Derivation δ t)) λ x → Apart-from δ (final δ t (snd x)) u z
ignoring δ t u = dependent≅ δ t (λ _ → u) ∘≅ iso (λ { (a , d , e) → (a , d) , e }) (λ { ((a , d) , e) → a , d , e }) (λ _ → refl) (λ _ → refl)
