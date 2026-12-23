{-# OPTIONS --safe --cubical-compatible #-}

-- A search tree read under decisions that are all given at once. `follow ω t` is
-- the answer that `ω` leads to, if there is one; no order comes into it. A
-- `Derivation` makes its decisions one after the other, and `final` is what it has
-- decided at its end. The two are related both ways: a derivation is followed by
-- what it ends with, and whatever `ω` leads to an answer keeps the decisions of
-- one derivation of it. So derivations are compared through `follow`, and two
-- traversals that read the same are in correspondence (`same-reading`).
module Link.Follow where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies using (_occurs-in_)
open import Meaning.Approximation using (Prop; by-prop)
open import Link.States public

-- What a decision picks.
pick : {A : Set} → Maybe Bool → A → A → A → A
pick nothing      z l r = z
pick (just false) z l r = l
pick (just true)  z l r = r

follow : {A : Set} → Decisions → Tree A → Maybe A
follow ω (ret a)        = just a
follow ω (choice i l r) = pick (decided i ω) nothing (follow ω l) (follow ω r)
follow ω fail           = nothing

------------------------------------------------------------------------
-- What a derivation has decided at its end

final  : {A : Set} {v : A} (δ : Decisions) (t : Tree A) → Derivation δ t v → Decisions
finalC : {A : Set} {v : A} (m : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) → DerivationC m δ i l r v → Decisions
final δ (ret w)        d = δ
final δ (choice i l r) d = finalC (decided i δ) δ i l r d
finalC (just false) δ i l r d       = final δ l d
finalC (just true)  δ i l r d       = final δ r d
finalC nothing      δ i l r (inl d) = final _ l d
finalC nothing      δ i l r (inr d) = final _ r d

final-keeps  : {A : Set} {v : A} (δ : Decisions) (t : Tree A) (d : Derivation δ t v) → Into δ (final δ t d)
final-keepsC : {A : Set} {v : A} (m : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) → decided i δ ≡ m
             → (d : DerivationC m δ i l r v) → Into δ (finalC m δ i l r d)
final-keeps δ (ret w)        d i b e = e
final-keeps δ (choice i l r) d       = final-keepsC (decided i δ) δ i l r refl d
final-keepsC (just false) δ i l r e d       = final-keeps δ l d
final-keepsC (just true)  δ i l r e d       = final-keeps δ r d
final-keepsC nothing      δ i l r e (inl d) = into-trans δ ((i , false) ∷ δ) (final _ l d) (into-new δ i false e) (final-keeps _ l d)
final-keepsC nothing      δ i l r e (inr d) = into-trans δ ((i , true) ∷ δ) (final _ r d) (into-new δ i true e) (final-keeps _ r d)

-- It has decided nothing but identities of its tree.
final-outside  : {A : Set} {v : A} (δ : Decisions) (t : Tree A) (d : Derivation δ t v) (i : ID) → (i occurs-in t → ⊥)
               → decided i (final δ t d) ≡ decided i δ
final-outsideC : {A : Set} {v : A} (m : Maybe Bool) (δ : Decisions) (j : ID) (l r : Tree A) (d : DerivationC m δ j l r v) (i : ID)
               → (i occurs-in choice j l r → ⊥) → decided i (finalC m δ j l r d) ≡ decided i δ
final-outside δ (ret w)        d i n = refl
final-outside δ (choice j l r) d i n = final-outsideC (decided j δ) δ j l r d i n
final-outsideC (just false) δ j l r d       i n = final-outside δ l d i (n ∘ inr ∘ inl)
final-outsideC (just true)  δ j l r d       i n = final-outside δ r d i (n ∘ inr ∘ inr)
final-outsideC nothing      δ j l r (inl d) i n = trans (final-outside _ l d i (n ∘ inr ∘ inl)) (decided-other i j false δ (n ∘ inl))
final-outsideC nothing      δ j l r (inr d) i n = trans (final-outside _ r d i (n ∘ inr ∘ inr)) (decided-other i j true δ (n ∘ inl))

------------------------------------------------------------------------
-- Derivations and readings

picked : {A : Set} {m : Maybe Bool} {b : Bool} (z l r : A) → m ≡ just b → pick m z l r ≡ pick (just b) z l r
picked z l r refl = refl

followed  : {A : Set} {v : A} (δ ω : Decisions) (t : Tree A) (d : Derivation δ t v) → Into (final δ t d) ω → follow ω t ≡ just v
followedC : {A : Set} {v : A} (m : Maybe Bool) (δ ω : Decisions) (i : ID) (l r : Tree A) → decided i δ ≡ m
          → (d : DerivationC m δ i l r v) → Into (finalC m δ i l r d) ω → follow ω (choice i l r) ≡ just v
followed δ ω (ret w)        d f = cong just d
followed δ ω (choice i l r) d f = followedC (decided i δ) δ ω i l r refl d f
followedC (just false) δ ω i l r e d       f = trans (picked _ _ _ (f i false (final-keeps δ l d i false e))) (followed δ ω l d f)
followedC (just true)  δ ω i l r e d       f = trans (picked _ _ _ (f i true (final-keeps δ r d i true e))) (followed δ ω r d f)
followedC nothing      δ ω i l r e (inl d) f =
  trans (picked _ _ _ (f i false (final-keeps _ l d i false (decided-here i false δ)))) (followed _ ω l d f)
followedC nothing      δ ω i l r e (inr d) f =
  trans (picked _ _ _ (f i true (final-keeps _ r d i true (decided-here i true δ)))) (followed _ ω r d f)

into-more : (δ ω : Decisions) (i : ID) (b : Bool) → Into δ ω → decided i ω ≡ just b → Into ((i , b) ∷ δ) ω
into-more δ ω i b f e j c h with sameID j i | sameID-true j i
... | true  | same = trans (cong (λ x → decided x ω) (same refl)) (trans e h)
... | false | _    = f j c h

led  : {A : Set} {v : A} (δ ω : Decisions) (t : Tree A) → Into δ ω → follow ω t ≡ just v
     → Σ (Derivation δ t v) λ d → Into (final δ t d) ω
ledC : {A : Set} {v : A} (m n : Maybe Bool) (δ ω : Decisions) (i : ID) (l r : Tree A) → decided i δ ≡ m → decided i ω ≡ n → Into δ ω
     → pick n nothing (follow ω l) (follow ω r) ≡ just v → Σ (DerivationC m δ i l r v) λ d → Into (finalC m δ i l r d) ω
led δ ω (ret w)        f e = just-same e , f
  where
  just-same : {A : Set} {a b : A} → just a ≡ just b → a ≡ b
  just-same {a = a} e = cong (λ { nothing → a ; (just x) → x }) e
led δ ω fail           f e = ⊥-elim (nothing≢just e)
led δ ω (choice i l r) f e = ledC (decided i δ) (decided i ω) δ ω i l r refl refl f e
ledC m nothing δ ω i l r a b f e = ⊥-elim (nothing≢just e)
ledC (just false) (just false) δ ω i l r a b f e = led δ ω l f e
ledC (just true)  (just true)  δ ω i l r a b f e = led δ ω r f e
ledC (just false) (just true)  δ ω i l r a b f e = no-turn {ω = ω} i (f i false a) b
ledC (just true)  (just false) δ ω i l r a b f e = no-turn {ω = ω} i b (f i true a)
ledC nothing (just false) δ ω i l r a b f e = let d , g = led _ ω l (into-more δ ω i false f b) e in inl d , g
ledC nothing (just true)  δ ω i l r a b f e = let d , g = led _ ω r (into-more δ ω i true f b) e in inr d , g

-- One set of decisions keeps at most one derivation.
led-once  : {A : Set} → ({x y : A} → Prop (x ≡ y)) → {v : A} (δ ω : Decisions) (t : Tree A) (d c : Derivation δ t v)
          → Into (final δ t d) ω → Into (final δ t c) ω → d ≡ c
led-onceC : {A : Set} → ({x y : A} → Prop (x ≡ y)) → {v : A} (m : Maybe Bool) (δ ω : Decisions) (i : ID) (l r : Tree A) (d c : DerivationC m δ i l r v)
          → Into (finalC m δ i l r d) ω → Into (finalC m δ i l r c) ω → d ≡ c
led-once u δ ω (ret w)        d c f g = u d c
led-once u δ ω (choice i l r) d c f g = led-onceC u (decided i δ) δ ω i l r d c f g
led-onceC u (just false) δ ω i l r d       c       f g = led-once u δ ω l d c f g
led-onceC u (just true)  δ ω i l r d       c       f g = led-once u δ ω r d c f g
led-onceC u nothing      δ ω i l r (inl d) (inl c) f g = cong inl (led-once u _ ω l d c f g)
led-onceC u nothing      δ ω i l r (inr d) (inr c) f g = cong inr (led-once u _ ω r d c f g)
led-onceC u nothing      δ ω i l r (inl d) (inr c) f g = no-turn {ω = ω} i
  (f i false (final-keeps _ l d i false (decided-here i false δ))) (g i true (final-keeps _ r c i true (decided-here i true δ)))
led-onceC u nothing      δ ω i l r (inr d) (inl c) f g = no-turn {ω = ω} i
  (g i false (final-keeps _ l c i false (decided-here i false δ))) (f i true (final-keeps _ r d i true (decided-here i true δ)))

------------------------------------------------------------------------
-- States that agree on every lookup

infix 4 _≈_
_≈_ : Decisions → Decisions → Set
δ ≈ ω = (i : ID) → decided i δ ≡ decided i ω

into-both : (δ ω : Decisions) → Into δ ω → Into ω δ → δ ≈ ω
into-both δ ω f g i = go (decided i δ) (decided i ω) refl refl
  where
  go : (m n : Maybe Bool) → decided i δ ≡ m → decided i ω ≡ n → m ≡ n
  go nothing  nothing  a b = refl
  go nothing  (just c) a b = trans (sym a) (g i c b)
  go (just c) n        a b = trans (sym (f i c a)) b

-- The derivations of `v` in `t` and of `w` in `u` correspond, from the state `δ`, and
-- corresponding ones end in states that agree on every lookup.
Corresponds : {A B : Set} → Decisions → Tree A → A → Tree B → B → Set
Corresponds δ t v u w = Σ (Derivation δ t v ≅ Derivation δ u w) λ c → (d : Derivation δ t v) → final δ t d ≈ final δ u (to c d)

-- Two trees that read the same under all decisions, whatever the order in which
-- they ask for them, correspond from any state. The agreement of the states is a
-- property of the correspondence. It is no part of what is counted.
module _ {A B : Set} (uᴬ : {x y : A} → Prop (x ≡ y)) (uᴮ : {x y : B} → Prop (x ≡ y)) {v : A} {w : B} (t : Tree A) (u : Tree B)
  (there : (ω : Decisions) → follow ω t ≡ just v → follow ω u ≡ just w)
  (back  : (ω : Decisions) → follow ω u ≡ just w → follow ω t ≡ just v) where

  private
    all : (ω : Decisions) → Into ω ω
    all ω _ _ e = e

  same-reading : (δ : Decisions) → Corresponds δ t v u w
  same-reading δ = iso (λ d → fst (over d)) (λ c → fst (under c)) round-t round-u , λ d →
      into-both (T d) (U (fst (over d))) (subst (λ x → Into (T x) (U (fst (over d)))) (round-t d) (snd (under (fst (over d))))) (snd (over d))
    where
    T : Derivation δ t v → Decisions
    T = final δ t
    U : Derivation δ u w → Decisions
    U = final δ u
    over : (d : Derivation δ t v) → Σ (Derivation δ u w) λ c → Into (U c) (T d)
    over d = led δ (T d) u (final-keeps δ t d) (there (T d) (followed δ (T d) t d (all (T d))))
    under : (c : Derivation δ u w) → Σ (Derivation δ t v) λ d → Into (T d) (U c)
    under c = led δ (U c) t (final-keeps δ u c) (back (U c) (followed δ (U c) u c (all (U c))))
    round-t : (d : Derivation δ t v) → fst (under (fst (over d))) ≡ d
    round-t d = let c , f = over d ; d′ , g = under c in led-once uᴬ δ (T d) t d′ d (into-trans (T d′) (U c) (T d) g f) (all (T d))
    round-u : (c : Derivation δ u w) → fst (over (fst (under c))) ≡ c
    round-u c = let d , f = under c ; c′ , g = over d in led-once uᴮ δ (U c) u c′ c (into-trans (U c′) (T d) (U c) g f) (all (U c))

------------------------------------------------------------------------
-- Trees in sequence

follow-then : {A B : Set} (ω : Decisions) (t : Tree A) (k : A → Tree B) {a : A} → follow ω t ≡ just a → follow ω (t >>=ᵀ k) ≡ follow ω (k a)
follow-then ω (ret b)        k e = cong (λ { nothing → follow ω (k b) ; (just x) → follow ω (k x) }) e
follow-then ω fail           k e = ⊥-elim (nothing≢just e)
follow-then ω (choice i l r) k e with decided i ω
... | nothing    = ⊥-elim (nothing≢just e)
... | just false = follow-then ω l k e
... | just true  = follow-then ω r k e

follow-first : {A B : Set} (ω : Decisions) (t : Tree A) (k : A → Tree B) {b : B} → follow ω (t >>=ᵀ k) ≡ just b
             → Σ A λ a → (follow ω t ≡ just a) × (follow ω (k a) ≡ just b)
follow-first ω (ret a)        k e = a , refl , e
follow-first ω fail           k e = ⊥-elim (nothing≢just e)
follow-first ω (choice i l r) k e with decided i ω
... | nothing    = ⊥-elim (nothing≢just e)
... | just false = follow-first ω l k e
... | just true  = follow-first ω r k e

occurs-then : {A B : Set} (i : ID) (t : Tree A) (k : A → Tree B) → i occurs-in (t >>=ᵀ k) → (i occurs-in t) ⊎ Σ A λ a → i occurs-in k a
occurs-then i (ret a) k o = inr (a , o)
occurs-then i (choice j l r) k (inl e) = inl (inl e)
occurs-then i (choice j l r) k (inr (inl o)) with occurs-then i l k o
... | inl x = inl (inr (inl x))
... | inr x = inr x
occurs-then i (choice j l r) k (inr (inr o)) with occurs-then i r k o
... | inl x = inl (inr (inr x))
... | inr x = inr x
