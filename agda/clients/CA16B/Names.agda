{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA16B, the compressed machine beside a run that carries evidence. It exists for
-- the proof only. Its derivations follow the branches that the STORE decides, as the
-- machine does, and know nothing of the list of decisions. The relation with CA11F's
-- labelled machine then says, item by item, that the branch taken is the branch named.
module CA16B.Names where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA11C.Compressed using (Trie; leaf; at; put)
open import CA11C.Agreement using (_≃_; left-successor; right-successor) renaming (start to nothing-decided)
open import CA11F.Machine as L using (onto)
open import CA11F.Labelled as LL using (Entry; values; values-onto)
open import CA13B.Machine
open import CA13B.Simulation using (_≈_; alike; _∼_)

------------------------------------------------------------------------
-- The ways to a value that agree with a store

Way  : {A : Set} → Trie Bool → Tree A → A → Set
WayC : {A : Set} → Maybe Bool → Trie Bool → ID → Tree A → Tree A → A → Set
Way t (ret w)        v = w ≡ v
Way t (choice i l r) v = WayC (at t i) t i l r v
Way t fail           v = ⊥
WayC (just false) t i l r v = Way t l v
WayC (just true)  t i l r v = Way t r v
WayC nothing      t i l r v = Way (put i false t) l v ⊎ Way (put i true t) r v

-- With a store that agrees with the decisions, each is a derivation of the runtime.
-- Left goes to left and right to right, at every choice.
derive  : {A : Set} {t : Trie Bool} {δ : Decisions} → t ≃ δ → (x : Tree A) {v : A} → Way t x v → Derivation δ x v
deriveC : {A : Set} {m d : Maybe Bool} → m ≡ d → {t : Trie Bool} {δ : Decisions} → t ≃ δ → (i : ID) (l r : Tree A) {v : A}
        → WayC m t i l r v → DerivationC d δ i l r v
derive a (ret w)        p = p
derive a (choice i l r) p = deriveC (a i) a i l r p
deriveC {m = just false} refl a i l r p       = derive a l p
deriveC {m = just true}  refl a i l r p       = derive a r p
deriveC {m = nothing}    refl {t} {δ} a i l r (inl p) = inl (derive (left-successor t δ a i) l p)
deriveC {m = nothing}    refl {t} {δ} a i l r (inr p) = inr (derive (right-successor t δ a i) r p)

------------------------------------------------------------------------
-- The labelled run

module _ {A : Set} (D : A → Set) where

  record Item⁺ : Set where
    constructor item⁺
    field
      fuel⁺    : Nat
      store⁺   : Trie Bool
      subtree⁺ : Tree A
      embed    : (v : A) → Way store⁺ subtree⁺ v → D v
  open Item⁺ public

  record State⁺ : Set where
    constructor state⁺
    field
      latest⁺   : List (Entry D)
      seen⁺     : Status
      frontier⁺ : List Item⁺
  open State⁺ public

module _ {A : Set} {D : A → Set} where

  start⁺ : (n : Nat) (t : Trie Bool) (x : Tree A) → ((v : A) → Way t x v → D v) → State⁺ D
  start⁺ n t x e = state⁺ [] exhausted (item⁺ n t x e ∷ [])

  advance⁺  : List (Entry D) → Status → (n : Nat) (t : Trie Bool) (x : Tree A) → ((v : A) → Way t x v → D v) → List (Item⁺ D) → State⁺ D
  advanceC⁺ : (m : Maybe Bool) → List (Entry D) → Status → (n : Nat) (t : Trie Bool) (i : ID) (l r : Tree A)
            → ((v : A) → WayC m t i l r v → D v) → List (Item⁺ D) → State⁺ D
  advance⁺ es s n t (ret v)        e k = state⁺ ((v , e v refl) ∷ es) s k
  advance⁺ es s n t (choice i l r) e k = advanceC⁺ (at t i) es s n t i l r e k
  advance⁺ es s n t fail           e k = state⁺ es s k
  advanceC⁺ (just false) es s n       t i l r e k = state⁺ es s (item⁺ n t l e ∷ k)
  advanceC⁺ (just true)  es s n       t i l r e k = state⁺ es s (item⁺ n t r e ∷ k)
  advanceC⁺ nothing      es s zero    t i l r e k = state⁺ es cut k
  advanceC⁺ nothing      es s (suc n) t i l r e k =
    state⁺ es s (item⁺ n (put i false t) l (λ v p → e v (inl p)) ∷ item⁺ n (put i true t) r (λ v p → e v (inr p)) ∷ k)

  resume⁺ : Nat → State⁺ D → State⁺ D
  resume⁺ zero    σ                                 = σ
  resume⁺ (suc q) (state⁺ es s [])                  = state⁺ es s []
  resume⁺ (suc q) (state⁺ es s (item⁺ n t x e ∷ k)) = resume⁺ q (advance⁺ es s n t x e k)

  so-far⁺ : State⁺ D → List (Entry D)
  so-far⁺ σ = onto (latest⁺ σ) []

  emptied⁺ : State⁺ D → State⁺ D
  emptied⁺ (state⁺ es s k) = state⁺ [] s k

  ----------------------------------------------------------------------
  -- Without the evidence it is the machine that runs

  bare : List (Item⁺ D) → List (Item A)
  bare []                  = []
  bare (item⁺ n t x _ ∷ k) = item n t x ∷ bare k

  erase : State⁺ D → State A
  erase (state⁺ es s k) = state (values es) s (bare k)

  advance-erase  : (es : List (Entry D)) (s : Status) (n : Nat) (t : Trie Bool) (x : Tree A) (e : (v : A) → Way t x v → D v) (k : List (Item⁺ D))
                 → erase (advance⁺ es s n t x e k) ≡ advance (values es) s n t x (bare k)
  advanceC-erase : (m : Maybe Bool) (es : List (Entry D)) (s : Status) (n : Nat) (t : Trie Bool) (i : ID) (l r : Tree A)
                   (e : (v : A) → WayC m t i l r v → D v) (k : List (Item⁺ D))
                 → erase (advanceC⁺ m es s n t i l r e k) ≡ advanceC m (values es) s n t i l r (bare k)
  advance-erase es s n t (ret v)        e k = refl
  advance-erase es s n t (choice i l r) e k = advanceC-erase (at t i) es s n t i l r e k
  advance-erase es s n t fail           e k = refl
  advanceC-erase (just false) es s n       t i l r e k = refl
  advanceC-erase (just true)  es s n       t i l r e k = refl
  advanceC-erase nothing      es s zero    t i l r e k = refl
  advanceC-erase nothing      es s (suc n) t i l r e k = refl

  resume-erase : (q : Nat) (σ : State⁺ D) → erase (resume⁺ q σ) ≡ resume q (erase σ)
  resume-erase zero    σ                                 = refl
  resume-erase (suc q) (state⁺ es s [])                  = refl
  resume-erase (suc q) (state⁺ es s (item⁺ n t x e ∷ k)) =
    trans (resume-erase q (advance⁺ es s n t x e k)) (cong (resume q) (advance-erase es s n t x e k))

  so-far-erase : (σ : State⁺ D) → values (so-far⁺ σ) ≡ so-far (erase σ)
  so-far-erase (state⁺ es s k) = values-onto es []

  ----------------------------------------------------------------------
  -- The relation with the reference. To fuel, store and subtree it adds the invariant
  -- that the values can't give: what an item will name a way is what the reference
  -- names the derivation along the same branches.

  Named : (t : Trie Bool) (δ : Decisions) (x y : Tree A) → ((v : A) → Way t x v → D v) → ((v : A) → Derivation δ y v → D v) → Set
  Named t δ x y e f = Σ (x ≡ y) λ p → Σ (t ≃ δ) λ a → (v : A) (w : Way t x v) → e v w ≡ f v (subst (λ z → Derivation δ z v) p (derive a x w))

  infix 4 _∼⁺_ _≈⁺_
  _∼⁺_ : List (Item⁺ D) → List (LL.Item⁺ D) → Set
  []                  ∼⁺ []                     = ⊤
  (item⁺ n t x e ∷ k) ∼⁺ (LL.item⁺ m δ y f ∷ h) = (n ≡ m) × Named t δ x y e f × (k ∼⁺ h)
  []                  ∼⁺ (_ ∷ _)                = ⊥
  (_ ∷ _)             ∼⁺ []                     = ⊥

  record _≈⁺_ (σ : State⁺ D) (ρ : LL.State⁺ D) : Set where
    constructor alike⁺
    field
      entries≡   : latest⁺ σ ≡ LL.latest⁺ ρ
      status≡⁺   : seen⁺ σ ≡ LL.seen⁺ ρ
      frontier∼⁺ : frontier⁺ σ ∼⁺ LL.frontier⁺ ρ
  open _≈⁺_ public

  start-alike⁺ : (n : Nat) {t : Trie Bool} {δ : Decisions} (a : t ≃ δ) (x : Tree A) (f : (v : A) → Derivation δ x v → D v)
               → start⁺ n t x (λ v w → f v (derive a x w)) ≈⁺ LL.start⁺ n δ x f
  start-alike⁺ n a x f = alike⁺ refl refl (refl , (refl , a , λ v w → refl) , tt)

  advance-alike⁺  : (es : List (Entry D)) (s : Status) (n : Nat) {t : Trie Bool} {δ : Decisions} (a : t ≃ δ) (x : Tree A)
                    (e : (v : A) → Way t x v → D v) (f : (v : A) → Derivation δ x v → D v) → ((v : A) (w : Way t x v) → e v w ≡ f v (derive a x w))
                  → (k : List (Item⁺ D)) (h : List (LL.Item⁺ D)) → k ∼⁺ h → advance⁺ es s n t x e k ≈⁺ LL.advance⁺ es s n δ x f h
  advanceC-alike⁺ : (m d : Maybe Bool) (p : m ≡ d) (es : List (Entry D)) (s : Status) (n : Nat) {t : Trie Bool} {δ : Decisions} (a : t ≃ δ) (i : ID) (l r : Tree A)
                    (e : (v : A) → WayC m t i l r v → D v) (f : (v : A) → DerivationC d δ i l r v → D v)
                  → ((v : A) (w : WayC m t i l r v) → e v w ≡ f v (deriveC p a i l r w))
                  → (k : List (Item⁺ D)) (h : List (LL.Item⁺ D)) → k ∼⁺ h → advanceC⁺ m es s n t i l r e k ≈⁺ LL.advanceC⁺ d es s n δ i l r f h
  advance-alike⁺ es s n a (ret v)        e f g k h u = alike⁺ (cong (λ y → (v , y) ∷ es) (g v refl)) refl u
  advance-alike⁺ es s n {t} {δ} a (choice i l r) e f g k h u = advanceC-alike⁺ (at t i) (decided i δ) (a i) es s n a i l r e f g k h u
  advance-alike⁺ es s n a fail           e f g k h u = alike⁺ refl refl u
  advanceC-alike⁺ (just false) _ refl es s n       a i l r e f g k h u = alike⁺ refl refl (refl , (refl , a , g) , u)
  advanceC-alike⁺ (just true)  _ refl es s n       a i l r e f g k h u = alike⁺ refl refl (refl , (refl , a , g) , u)
  advanceC-alike⁺ nothing      _ refl es s zero    a i l r e f g k h u = alike⁺ refl refl u
  advanceC-alike⁺ nothing      _ refl es s (suc n) {t} {δ} a i l r e f g k h u =
    alike⁺ refl refl (refl , (refl , left-successor t δ a i , λ v w → g v (inl w)) , refl , (refl , right-successor t δ a i , λ v w → g v (inr w)) , u)

  resume-alike⁺ : (q : Nat) (σ : State⁺ D) (ρ : LL.State⁺ D) → σ ≈⁺ ρ → resume⁺ q σ ≈⁺ LL.resume⁺ q ρ
  resume-alike⁺ zero    σ                                 ρ                                          u = u
  resume-alike⁺ (suc q) (state⁺ es s [])                  (LL.state⁺ .es .s [])                      (alike⁺ refl refl u) = alike⁺ refl refl tt
  resume-alike⁺ (suc q) (state⁺ es s (item⁺ n t x e ∷ k)) (LL.state⁺ .es .s (LL.item⁺ .n δ .x f ∷ h)) (alike⁺ refl refl (refl , (refl , a , g) , u)) =
    resume-alike⁺ q (advance⁺ es s n t x e k) (LL.advance⁺ es s n δ x f h) (advance-alike⁺ es s n a x e f g k h u)
  resume-alike⁺ (suc q) (state⁺ _ _ [])                   (LL.state⁺ _ _ (_ ∷ _))                    (alike⁺ _ _ ())
  resume-alike⁺ (suc q) (state⁺ _ _ (_ ∷ _))              (LL.state⁺ _ _ [])                         (alike⁺ _ _ ())

  emptied-alike⁺ : (σ : State⁺ D) (es : List (Entry D)) (s : Status) (h : List (LL.Item⁺ D)) → σ ≈⁺ LL.state⁺ es s h → emptied⁺ σ ≈⁺ LL.state⁺ [] s h
  emptied-alike⁺ (state⁺ _ _ _) es s h (alike⁺ _ p u) = alike⁺ refl p u

  -- It is CA13B's relation once the labels are gone, and says more.
  forget-names : (σ : State⁺ D) (ρ : LL.State⁺ D) → σ ≈⁺ ρ → erase σ ≈ LL.erase ρ
  forget-names (state⁺ es s k) (LL.state⁺ .es .s h) (alike⁺ refl refl u) = alike refl refl (items k h u)
    where
    items : (k : List (Item⁺ D)) (h : List (LL.Item⁺ D)) → k ∼⁺ h → bare k ∼ LL.bare h
    items []                  []                     u                       = tt
    items (item⁺ n t x e ∷ k) (LL.item⁺ m δ y f ∷ h) (p , (q , a , _) , u) = p , a , q , items k h u
