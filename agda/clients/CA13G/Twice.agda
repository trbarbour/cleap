{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13G, part 5. One list observed twice. With ONE evaluation the two observations
-- together need the join of their parts, and what clashes has no answer. With an
-- evaluation for each, every way of the one goes with every way of the other.
module CA13G.Twice where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies
open import Kics.Types
open import Meaning.Demand using (Natᵖ; ⊥ᵖ; zeroᵖ; sucᵖ)
open import Link.Follow
open import Link.Read using (demandᴺ)
open import CA9C.Partial using (into-refl)
open import Meaning.Approximation using (Prop)
open import CA9C.Pairs using (both-of; pair-prop)
open import CA10G.Sequence using (then≅; then-final)
open import CA13G.Source
open import CA13G.Same
open import CA13G.Observe
open import CA13G.Correspond

------------------------------------------------------------------------
-- 1. What serves two demands on one value, under given decisions

Succeeds : Decisions → Tree ⊤ → Set
Succeeds ω t = follow ω t ≡ just tt

-- `m` is the join: it succeeds exactly when both do. Without a join, never both.
Serves : {P : Set} → (P → Set) → P → P → Maybe P → Set
Serves S p q nothing  = S p → S q → ⊥
Serves S p q (just m) = (S p → S q → S m) × (S m → S p × S q)

private
  Asked : Natᵖ → Set
  Asked ⊥ᵖ = ⊥
  Asked _  = ⊤

  Askedˡ : Listᵖ → Set
  Askedˡ hole = ⊥
  Askedˡ _    = ⊤

  Askedᴹ : {P : Set} → (P → Set) → Maybe P → Set
  Askedᴹ A nothing  = ⊤
  Askedᴹ A (just m) = A m

  -- A family that is another one at all that ask.
  through : {P : Set} (A : P → Set) {S T : P → Set} → ((p : P) → A p → (S p → T p) × (T p → S p))
          → (p q : P) (m : Maybe P) → A p → A q → Askedᴹ A m → Serves T p q m → Serves S p q m
  through A e p q nothing  a b c f x y = f (fst (e p a) x) (fst (e q b) y)
  through A e p q (just m) a b c (f , g) = (λ x y → snd (e m c) (f (fst (e p a) x) (fst (e q b) y))) ,
    λ z → let x , y = g (fst (e m c) z) in snd (e p a) x , snd (e q b) y

  never : {P : Set} (A : P → Set) {S : P → Set} → ((p : P) → A p → S p → ⊥) → (p q : P) (m : Maybe P) → A p → Askedᴹ A m → Serves S p q m
  never A n p q nothing  a c x _ = n p a x
  never A n p q (just m) a c = (λ x → ⊥-elim (n p a x)) , λ z → ⊥-elim (n m c z)

module _ (ω : Decisions) where

  private
    Sⁿ : Natᴸ → Natᵖ → Set
    Sⁿ h p = Succeeds ω (demandᴺ h p)
    Sˡ : Listᴸ → Listᵖ → Set
    Sˡ t p = Succeeds ω (demandᴸ t p)

    joined-asked : (p q : Natᵖ) → Askedᴹ Asked (both-parts (λ r _ → sucᵖ r) (p ⊔ⁿ q) (just tt))
    joined-asked p q with p ⊔ⁿ q
    ... | nothing = tt
    ... | just _  = tt
    cells-asked : (a b : Natᵖ) (p q : Listᵖ) → Askedᴹ Askedˡ (both-parts consᵖ (a ⊔ⁿ b) (p ⊔ˡ q))
    cells-asked a b p q with a ⊔ⁿ b | p ⊔ˡ q
    ... | nothing | _       = tt
    ... | just _  | nothing = tt
    ... | just _  | just _  = tt

    fail-no : (p : Natᵖ) → Asked p → Sⁿ failᴺ p → ⊥
    fail-no zeroᵖ    _ = nothing≢just
    fail-no (sucᵖ _) _ = nothing≢just
    fail-noˡ : (p : Listᵖ) → Askedˡ p → Sˡ failᴸ p → ⊥
    fail-noˡ nilᵖ        _ = nothing≢just
    fail-noˡ (consᵖ _ _) _ = nothing≢just

    -- At a choice: the side that is taken, or no answer.
    sideⁿ : (i : ID) (l r : Natᴸ) (p : Natᵖ) → Asked p → Sⁿ (choiceᴺ i l r) p ≡ (pick (decided i ω) nothing (follow ω (demandᴺ l p)) (follow ω (demandᴺ r p)) ≡ just tt)
    sideⁿ i l r zeroᵖ    _ = refl
    sideⁿ i l r (sucᵖ _) _ = refl
    sideˡ : (i : ID) (l r : Listᴸ) (p : Listᵖ) → Askedˡ p → Sˡ (choiceᴸ i l r) p ≡ (pick (decided i ω) nothing (follow ω (demandᴸ l p)) (follow ω (demandᴸ r p)) ≡ just tt)
    sideˡ i l r nilᵖ        _ = refl
    sideˡ i l r (consᵖ _ _) _ = refl

    cast : {A B : Set} → A ≡ B → (A → B) × (B → A)
    cast refl = (λ a → a) , (λ a → a)

    choiceⁿ : (i : ID) (l r : Natᴸ) (p q : Natᵖ) (m : Maybe Natᵖ) → Asked p → Asked q → Askedᴹ Asked m
            → Serves (Sⁿ l) p q m → Serves (Sⁿ r) p q m → Serves (Sⁿ (choiceᴺ i l r)) p q m
    choiceⁿ i l r p q m a b c f g = through Asked (λ p a → cast (sideⁿ i l r p a)) p q m a b c (taken (decided i ω))
      where
      taken : (n : Maybe Bool) → Serves (λ p → pick n nothing (follow ω (demandᴺ l p)) (follow ω (demandᴺ r p)) ≡ just tt) p q m
      taken nothing      = never Asked (λ _ _ → nothing≢just) p q m a c
      taken (just false) = f
      taken (just true)  = g
    choiceˡ : (i : ID) (l r : Listᴸ) (p q : Listᵖ) (m : Maybe Listᵖ) → Askedˡ p → Askedˡ q → Askedᴹ Askedˡ m
            → Serves (Sˡ l) p q m → Serves (Sˡ r) p q m → Serves (Sˡ (choiceᴸ i l r)) p q m
    choiceˡ i l r p q m a b c f g = through Askedˡ (λ p a → cast (sideˡ i l r p a)) p q m a b c (taken (decided i ω))
      where
      taken : (n : Maybe Bool) → Serves (λ p → pick n nothing (follow ω (demandᴸ l p)) (follow ω (demandᴸ r p)) ≡ just tt) p q m
      taken nothing      = never Askedˡ (λ _ _ → nothing≢just) p q m a c
      taken (just false) = f
      taken (just true)  = g

    under : (h : Natᴸ) (p q : Natᵖ) (m : Maybe Natᵖ) → Serves (Sⁿ h) p q m → Serves (Sⁿ (sucᴸ h)) (sucᵖ p) (sucᵖ q) (both-parts (λ r _ → sucᵖ r) m (just tt))
    under h p q nothing  f = f
    under h p q (just m) f = f

    not-suc : (p q : Natᵖ) (m : Maybe Natᵖ) → Serves (Sⁿ zeroᴸ) (sucᵖ p) (sucᵖ q) (both-parts (λ r _ → sucᵖ r) m (just tt))
    not-suc p q nothing  = λ x _ → nothing≢just x
    not-suc p q (just m) = (λ x _ → ⊥-elim (nothing≢just x)) , λ z → ⊥-elim (nothing≢just z)

    -- A cell succeeds when its head and its tail do.
    cell→ : (h : Natᴸ) (t : Listᴸ) (p : Natᵖ) (q : Listᵖ) → Sˡ (consᴸ h t) (consᵖ p q) → Sⁿ h p × Sˡ t q
    cell→ h t p q e = let _ , x , y = follow-first ω (demandᴺ h p) (λ _ → demandᴸ t q) e in x , y
    cell← : (h : Natᴸ) (t : Listᴸ) (p : Natᵖ) (q : Listᵖ) → Sⁿ h p → Sˡ t q → Sˡ (consᴸ h t) (consᵖ p q)
    cell← h t p q x y = trans (follow-then ω (demandᴺ h p) (λ _ → demandᴸ t q) x) y

    cells : (h : Natᴸ) (t : Listᴸ) (a b : Natᵖ) (p q : Listᵖ) (m : Maybe Natᵖ) (n : Maybe Listᵖ) → Serves (Sⁿ h) a b m → Serves (Sˡ t) p q n
          → Serves (Sˡ (consᴸ h t)) (consᵖ a p) (consᵖ b q) (both-parts consᵖ m n)
    cells h t a b p q nothing  n        f g x y = f (fst (cell→ h t a p x)) (fst (cell→ h t b q y))
    cells h t a b p q (just m) nothing  f g x y = g (snd (cell→ h t a p x)) (snd (cell→ h t b q y))
    cells h t a b p q (just m) (just n) (f , f′) (g , g′) =
      (λ x y → let x₁ , x₂ = cell→ h t a p x ; y₁ , y₂ = cell→ h t b q y in cell← h t m n (f x₁ y₁) (g x₂ y₂)) ,
      λ z → let z₁ , z₂ = cell→ h t m n z ; x₁ , y₁ = f′ z₁ ; x₂ , y₂ = g′ z₂ in cell← h t a p x₁ x₂ , cell← h t b q y₁ y₂

  servesⁿ : (h : Natᴸ) (p q : Natᵖ) → Serves (Sⁿ h) p q (p ⊔ⁿ q)
  servesⁿ h               ⊥ᵖ       q        = (λ _ y → y) , λ y → refl , y
  servesⁿ h               zeroᵖ    ⊥ᵖ       = (λ x _ → x) , λ x → x , refl
  servesⁿ h               (sucᵖ p) ⊥ᵖ       = (λ x _ → x) , λ x → x , refl
  servesⁿ zeroᴸ           zeroᵖ    zeroᵖ    = (λ x _ → x) , λ x → x , x
  servesⁿ zeroᴸ           zeroᵖ    (sucᵖ q) = λ _ → nothing≢just
  servesⁿ zeroᴸ           (sucᵖ p) zeroᵖ    = λ x _ → nothing≢just x
  servesⁿ zeroᴸ           (sucᵖ p) (sucᵖ q) = not-suc p q (p ⊔ⁿ q)
  servesⁿ (sucᴸ h)        zeroᵖ    zeroᵖ    = (λ x _ → x) , λ x → x , x
  servesⁿ (sucᴸ h)        zeroᵖ    (sucᵖ q) = λ x _ → nothing≢just x
  servesⁿ (sucᴸ h)        (sucᵖ p) zeroᵖ    = λ _ → nothing≢just
  servesⁿ (sucᴸ h)        (sucᵖ p) (sucᵖ q) = under h p q (p ⊔ⁿ q) (servesⁿ h p q)
  servesⁿ (choiceᴺ i l r) zeroᵖ    zeroᵖ    = choiceⁿ i l r zeroᵖ zeroᵖ (just zeroᵖ) tt tt tt (servesⁿ l zeroᵖ zeroᵖ) (servesⁿ r zeroᵖ zeroᵖ)
  servesⁿ (choiceᴺ i l r) zeroᵖ    (sucᵖ q) = choiceⁿ i l r zeroᵖ (sucᵖ q) _ tt tt tt (servesⁿ l zeroᵖ (sucᵖ q)) (servesⁿ r zeroᵖ (sucᵖ q))
  servesⁿ (choiceᴺ i l r) (sucᵖ p) zeroᵖ    = choiceⁿ i l r (sucᵖ p) zeroᵖ _ tt tt tt (servesⁿ l (sucᵖ p) zeroᵖ) (servesⁿ r (sucᵖ p) zeroᵖ)
  servesⁿ (choiceᴺ i l r) (sucᵖ p) (sucᵖ q) = choiceⁿ i l r (sucᵖ p) (sucᵖ q) _ tt tt (joined-asked p q) (servesⁿ l (sucᵖ p) (sucᵖ q)) (servesⁿ r (sucᵖ p) (sucᵖ q))
  servesⁿ failᴺ           zeroᵖ    q        = never Asked {S = Sⁿ failᴺ} fail-no zeroᵖ q _ tt (after-zero q)
    where
    after-zero : (q : Natᵖ) → Askedᴹ Asked (zeroᵖ ⊔ⁿ q)
    after-zero ⊥ᵖ       = tt
    after-zero zeroᵖ    = tt
    after-zero (sucᵖ _) = tt
  servesⁿ failᴺ           (sucᵖ p) zeroᵖ    = λ x _ → nothing≢just x
  servesⁿ failᴺ           (sucᵖ p) (sucᵖ q) = never Asked {S = Sⁿ failᴺ} fail-no (sucᵖ p) (sucᵖ q) _ tt (joined-asked p q)

  servesˡ : (t : Listᴸ) (p q : Listᵖ) → Serves (Sˡ t) p q (p ⊔ˡ q)
  servesˡ t               hole        q           = (λ _ y → y) , λ y → refl , y
  servesˡ t               nilᵖ        hole        = (λ x _ → x) , λ x → x , refl
  servesˡ t               (consᵖ a p) hole        = (λ x _ → x) , λ x → x , refl
  servesˡ nilᴸ            nilᵖ        nilᵖ        = (λ x _ → x) , λ x → x , x
  servesˡ nilᴸ            nilᵖ        (consᵖ b q) = λ _ → nothing≢just
  servesˡ nilᴸ            (consᵖ a p) nilᵖ        = λ x _ → nothing≢just x
  servesˡ nilᴸ            (consᵖ a p) (consᵖ b q) = not-cell a b p q (a ⊔ⁿ b) (p ⊔ˡ q)
    where
    not-cell : (a b : Natᵖ) (p q : Listᵖ) (m : Maybe Natᵖ) (n : Maybe Listᵖ) → Serves (Sˡ nilᴸ) (consᵖ a p) (consᵖ b q) (both-parts consᵖ m n)
    not-cell a b p q nothing  n        = λ x _ → nothing≢just x
    not-cell a b p q (just m) nothing  = λ x _ → nothing≢just x
    not-cell a b p q (just m) (just n) = (λ x _ → ⊥-elim (nothing≢just x)) , λ z → ⊥-elim (nothing≢just z)
  servesˡ (consᴸ h t)     nilᵖ        nilᵖ        = (λ x _ → x) , λ x → x , x
  servesˡ (consᴸ h t)     nilᵖ        (consᵖ b q) = λ x _ → nothing≢just x
  servesˡ (consᴸ h t)     (consᵖ a p) nilᵖ        = λ _ → nothing≢just
  servesˡ (consᴸ h t)     (consᵖ a p) (consᵖ b q) = cells h t a b p q (a ⊔ⁿ b) (p ⊔ˡ q) (servesⁿ h a b) (servesˡ t p q)
  servesˡ (choiceᴸ i l r) nilᵖ        nilᵖ        = choiceˡ i l r nilᵖ nilᵖ (just nilᵖ) tt tt tt (servesˡ l nilᵖ nilᵖ) (servesˡ r nilᵖ nilᵖ)
  servesˡ (choiceᴸ i l r) nilᵖ        (consᵖ b q) = choiceˡ i l r nilᵖ (consᵖ b q) _ tt tt tt (servesˡ l nilᵖ (consᵖ b q)) (servesˡ r nilᵖ (consᵖ b q))
  servesˡ (choiceᴸ i l r) (consᵖ a p) nilᵖ        = choiceˡ i l r (consᵖ a p) nilᵖ _ tt tt tt (servesˡ l (consᵖ a p) nilᵖ) (servesˡ r (consᵖ a p) nilᵖ)
  servesˡ (choiceᴸ i l r) (consᵖ a p) (consᵖ b q) = choiceˡ i l r (consᵖ a p) (consᵖ b q) _ tt tt (cells-asked a b p q)
    (servesˡ l (consᵖ a p) (consᵖ b q)) (servesˡ r (consᵖ a p) (consᵖ b q))
  servesˡ failᴸ           nilᵖ        nilᵖ        = (λ x _ → x) , λ x → x , x
  servesˡ failᴸ           nilᵖ        (consᵖ b q) = λ x _ → nothing≢just x
  servesˡ failᴸ           (consᵖ a p) nilᵖ        = λ x _ → nothing≢just x
  servesˡ failᴸ           (consᵖ a p) (consᵖ b q) = never Askedˡ {S = Sˡ failᴸ} fail-noˡ (consᵖ a p) (consᵖ b q) _ tt (cells-asked a b p q)

------------------------------------------------------------------------
-- 2. One evaluation, for any runtime list and from any decisions

module One {R R′ : Set} (O : Observation R) (O′ : Observation R′) (t : Listᴸ) (r : R) (r′ : R′) where

  -- The list is one value, and both observers get it.
  together : Tree (R × R′)
  together = both-of (look O t) (look O′ t)

  private
    p q : Listᵖ
    p = needs O r
    q = needs O′ r′

    apart-two : (ω : Decisions) → follow ω together ≡ just (r , r′) → Succeeds ω (demandᴸ t p) × Succeeds ω (demandᴸ t q)
    apart-two ω e with follow-first ω (look O t) _ e
    ... | a , x , e′ with follow-first ω (look O′ t) _ e′
    ... | b , y , z = same-follow (meets O t r []) ω (trans x (cong (λ { nothing → just a ; (just w) → just (fst w) }) z))
                    , same-follow (meets O′ t r′ []) ω (trans y (cong (λ { nothing → just b ; (just w) → just (snd w) }) z))

    back-two : (ω : Decisions) → Succeeds ω (demandᴸ t p) → Succeeds ω (demandᴸ t q) → follow ω together ≡ just (r , r′)
    back-two ω x y = trans (follow-then ω (look O t) _ (same-follow (same-sym (meets O t r [])) ω x))
                           (follow-then ω (look O′ t) _ (same-follow (same-sym (meets O′ t r′ [])) ω y))

  -- The ways to both answers are the ways to the join of the two parts. States agree
  -- on every lookup. As lists they may differ, since the second observer asks again.
  joined : (m : Listᵖ) → p ⊔ˡ q ≡ just m → (δ : Decisions) → Corresponds δ together (r , r′) (demandᴸ t m) tt
  joined m e = same-reading (pair-prop (unique (equals O)) (unique (equals O′))) (unique tts) together (demandᴸ t m)
    (λ ω z → let x , y = apart-two ω z in fst (law ω) x y) (λ ω z → let x , y = snd (law ω) z in back-two ω x y)
    where
    law : (ω : Decisions) → Serves (λ p → Succeeds ω (demandᴸ t p)) p q (just m)
    law ω = subst (Serves (λ p → Succeeds ω (demandᴸ t p)) p q) e (servesˡ ω t p q)

  clash : p ⊔ˡ q ≡ nothing → (δ : Decisions) → Derivation δ together (r , r′) → ⊥
  clash e δ d = let ω = final δ together d ; x , y = apart-two ω (followed δ ω together d (into-refl ω)) in
    subst (Serves (λ p → Succeeds ω (demandᴸ t p)) p q) e (servesˡ ω t p q) x y

------------------------------------------------------------------------
-- 3. Source lists: one evaluation, or one for each observer

module _ {R R′ : Set} (O : Observation R) (O′ : Observation R′) (e : Lst) (r : R) (r′ : R′) where

  shared fresh : Tree (R × R′)
  shared = both-of (look O (listᴸ [] e)) (look O′ (listᴸ [] e))
  fresh  = both-of (look O (listᴸ (left []) e)) (look O′ (listᴸ (right []) e))

  shared≅ : (m : Listᵖ) → needs O r ⊔ˡ needs O′ r′ ≡ just m → Derivation [] shared (r , r′) ≅ (e ⇓ˡ m)
  shared≅ m h = fst (One.joined O O′ (listᴸ [] e) r r′ m h []) ∘≅ source (part-reads [] e m [] λ _ _ → refl)

  private
    first-part : Reads [] (look O (listᴸ (left []) e) , r) (e ⇓ˡ needs O r) (λ d → marksˡ (left []) e (needs O r) d [])
    first-part = observed O (left []) e r [] λ _ _ → refl

    second-part : (d : Derivation [] (look O (listᴸ (left []) e)) r) → Fresh (right []) (final [] (look O (listᴸ (left []) e)) d)
    second-part d i b = trans (cong (decided i) (labels first-part d)) (outsideˡ (left []) e (needs O r) _ [] i λ a → siblings [] a b)

    halves : {a : R} {b : R′} → ((a , b) ≡ (r , r′)) ≅ (a ≡ r) × (b ≡ r′)
    halves = iso (λ e → cong fst e , cong snd e) put eta (λ { (refl , refl) → refl })
      where
      put : {a a′ : R} {b b′ : R′} → (a ≡ a′) × (b ≡ b′) → (a , b) ≡ (a′ , b′)
      put (refl , refl) = refl
      eta : {x y : R × R′} (e : x ≡ y) → put (cong fst e , cong snd e) ≡ e
      eta refl = refl

    -- One after the other: a way to some `a`, and then one to some `b`.
    Some : Tree R → Tree R′ → Set
    Some t u = Σ R λ a → Σ (Derivation [] t a) λ d → Σ R′ λ b → Σ (Derivation (final [] t d) u b) λ _ → (a ≡ r) × (b ≡ r′)

    in-turn : (t : Tree R) (u : Tree R′) → Derivation [] (both-of t u) (r , r′) ≅ Some t u
    in-turn t u = then≅ [] t _ ∘≅ Σ≅ λ a → Σ≅ λ d → then≅ (final [] t d) u _ ∘≅ Σ≅ λ b → Σ≅ λ c → halves

    settled : (t : Tree R) (u : Tree R′) → Some t u ≅ Σ (Derivation [] t r) λ d → Derivation (final [] t d) u r′
    settled t u = iso (λ { (_ , d , _ , c , refl , refl) → d , c }) (λ { (d , c) → _ , d , _ , c , refl , refl })
      (λ { (_ , _ , _ , _ , refl , refl) → refl }) (λ _ → refl)

    one-list other-list : Listᴸ
    one-list   = listᴸ (left []) e
    other-list = listᴸ (right []) e

    after-first : (d : Derivation [] (look O one-list) r)
                → Reads (final [] (look O one-list) d) (look O′ other-list , r′) (e ⇓ˡ needs O′ r′) (λ c → marksˡ (right []) e (needs O′ r′) c (final [] (look O one-list) d))
    after-first d = observed O′ (right []) e r′ (final [] (look O one-list) d) (second-part d)

  -- Every way of the one goes with every way of the other.
  fresh≅ : Derivation [] fresh (r , r′) ≅ (e ⇓ˡ needs O r) × (e ⇓ˡ needs O′ r′)
  fresh≅ = in-turn (look O one-list) (look O′ other-list) ∘≅ settled (look O one-list) (look O′ other-list) ∘≅ Σ≅ (λ d → source (after-first d)) ∘≅ ×≅ (source first-part) id≅

  -- Decided are first the choices of the one, and then those of the other.
  fresh-labels : (p : Derivation [] fresh (r , r′)) → let d , c = to fresh≅ p in
                 final [] fresh p ≡ marksˡ (right []) e (needs O′ r′) c (marksˡ (left []) e (needs O r) d [])
  fresh-labels p = let a , d , q = to (then≅ [] t _) p ; b , c , h = to (then≅ (final [] t d) u _) q in
    trans (then-final [] t _ p) (trans (then-final (final [] t d) u _ q) (at-ends a d b c (cong fst h) (cong snd h)))
    where
    t : Tree R
    t = look O one-list
    u : Tree R′
    u = look O′ other-list
    at-ends : (a : R) (d : Derivation [] t a) (b : R′) (c : Derivation (final [] t d) u b) (h : a ≡ r) (h′ : b ≡ r′)
            → let d′ , c′ = to (settled t u) (a , d , b , c , h , h′) in
              final (final [] t d) u c ≡ marksˡ (right []) e (needs O′ r′) (to (source (after-first d′)) c′) (marksˡ (left []) e (needs O r) (to (source first-part) d′) [])
    at-ends a d b c refl refl = trans (labels (after-first d) c) (cong (marksˡ (right []) e (needs O′ r′) _) (labels first-part d))
