{-# OPTIONS --safe --cubical-compatible #-}

-- What a part of a value is, said by structure and without the list `parts`,
-- and the laws of joint demand. `results≅` could not show a repeated entry in
-- `parts`, since the judgement and the enumeration both use that list.
module Meaning.Approximation where

open import Kics.Base
open import Kics.Bag
open import Meaning.Demand
open import Meaning.Answers using (pred; firstOr; secondOr; _≟ᵖ_)

------------------------------------------------------------------------
-- `p ⊑ q`: `p` demands no more than `q` holds

infix 4 _⊑ᴺ_
_⊑ᴺ_ : Natᵖ → Natᵖ → Set
⊥ᵖ     ⊑ᴺ q      = ⊤
zeroᵖ  ⊑ᴺ ⊥ᵖ     = ⊥
zeroᵖ  ⊑ᴺ zeroᵖ  = ⊤
zeroᵖ  ⊑ᴺ sucᵖ q = ⊥
sucᵖ p ⊑ᴺ ⊥ᵖ     = ⊥
sucᵖ p ⊑ᴺ zeroᵖ  = ⊥
sucᵖ p ⊑ᴺ sucᵖ q = p ⊑ᴺ q

AtMost : (τ : Ty) → Part τ → Part τ → Set
AtMost nat     p           q           = p ⊑ᴺ q
AtMost (σ ⊗ τ) none        q           = ⊤
AtMost (σ ⊗ τ) (pairᵖ a b) none        = ⊥
AtMost (σ ⊗ τ) (pairᵖ a b) (pairᵖ c d) = AtMost σ a c × AtMost τ b d

-- Whether anything is demanded. To look at a pair and at neither field is a
-- demand: `pairᵖ` of two nothings, and not `none`.
Some : (τ : Ty) → Part τ → Set
Some nat     ⊥ᵖ          = ⊥
Some nat     zeroᵖ       = ⊤
Some nat     (sucᵖ _)    = ⊤
Some (σ ⊗ τ) none        = ⊥
Some (σ ⊗ τ) (pairᵖ _ _) = ⊤

-- Both are propositions.
Prop : Set → Set
Prop A = (x y : A) → x ≡ y

pair≡ : {A B : Set} {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → (a , b) ≡ (a′ , b′)
pair≡ refl refl = refl

atMostᴺ-prop : (p q : Natᵖ) → Prop (p ⊑ᴺ q)
atMostᴺ-prop ⊥ᵖ       q        _ _ = refl
atMostᴺ-prop zeroᵖ    zeroᵖ    _ _ = refl
atMostᴺ-prop (sucᵖ p) (sucᵖ q) x y = atMostᴺ-prop p q x y

atMost-prop : (τ : Ty) (p q : Part τ) → Prop (AtMost τ p q)
atMost-prop nat     p           q           = atMostᴺ-prop p q
atMost-prop (σ ⊗ τ) none        q           _ _ = refl
atMost-prop (σ ⊗ τ) (pairᵖ a b) (pairᵖ c d) (x , y) (x′ , y′) = pair≡ (atMost-prop σ a c x x′) (atMost-prop τ b d y y′)

some-prop : (τ : Ty) (p : Part τ) → Prop (Some τ p)
some-prop nat     zeroᵖ       _ _ = refl
some-prop nat     (sucᵖ _)    _ _ = refl
some-prop (σ ⊗ τ) (pairᵖ _ _) _ _ = refl

nothing-atMost : (τ : Ty) (q : Part τ) → AtMost τ (nothingOf τ) q
nothing-atMost nat     q = tt
nothing-atMost (σ ⊗ τ) q = tt

nothing-not-some : (τ : Ty) → Some τ (nothingOf τ) → ⊥
nothing-not-some nat     ()
nothing-not-some (σ ⊗ τ) ()

------------------------------------------------------------------------
-- The order

reflᴺ : (p : Natᵖ) → p ⊑ᴺ p
reflᴺ ⊥ᵖ       = tt
reflᴺ zeroᵖ    = tt
reflᴺ (sucᵖ p) = reflᴺ p

transᴺ : (p q r : Natᵖ) → p ⊑ᴺ q → q ⊑ᴺ r → p ⊑ᴺ r
transᴺ ⊥ᵖ       q        r        x y = tt
transᴺ zeroᵖ    zeroᵖ    zeroᵖ    x y = tt
transᴺ (sucᵖ p) (sucᵖ q) (sucᵖ r) x y = transᴺ p q r x y

atMost-refl : (τ : Ty) (p : Part τ) → AtMost τ p p
atMost-refl nat     p           = reflᴺ p
atMost-refl (σ ⊗ τ) none        = tt
atMost-refl (σ ⊗ τ) (pairᵖ a b) = atMost-refl σ a , atMost-refl τ b

atMost-trans : (τ : Ty) (p q r : Part τ) → AtMost τ p q → AtMost τ q r → AtMost τ p r
atMost-trans nat     p           q           r           x y = transᴺ p q r x y
atMost-trans (σ ⊗ τ) none        q           r           x y = tt
atMost-trans (σ ⊗ τ) (pairᵖ a b) (pairᵖ c d) (pairᵖ e f) (x , x′) (y , y′) =
  atMost-trans σ a c e x y , atMost-trans τ b d f x′ y′

antisymᴺ : (p q : Natᵖ) → p ⊑ᴺ q → q ⊑ᴺ p → p ≡ q
antisymᴺ ⊥ᵖ       ⊥ᵖ       x y = refl
antisymᴺ zeroᵖ    zeroᵖ    x y = refl
antisymᴺ (sucᵖ p) (sucᵖ q) x y = cong sucᵖ (antisymᴺ p q x y)

pairᵖ≡ : {A B : Set} {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → pairᵖ a b ≡ pairᵖ a′ b′
pairᵖ≡ refl refl = refl

atMost-antisym : (τ : Ty) (p q : Part τ) → AtMost τ p q → AtMost τ q p → p ≡ q
atMost-antisym nat     p           q           x y = antisymᴺ p q x y
atMost-antisym (σ ⊗ τ) none        none        x y = refl
atMost-antisym (σ ⊗ τ) (pairᵖ a b) (pairᵖ c d) (x , x′) (y , y′) =
  pairᵖ≡ (atMost-antisym σ a c x y) (atMost-antisym τ b d x′ y′)

------------------------------------------------------------------------
-- The joint demand of two parts of one value is their least upper bound. For two
-- parts of different values nothing is claimed.

joinᴺ-least : (p q r : Natᵖ) → p ⊑ᴺ r → q ⊑ᴺ r → joinᴺ p q ⊑ᴺ r
joinᴺ-least ⊥ᵖ       q        r        x y = y
joinᴺ-least zeroᵖ    q        r        x y = x
joinᴺ-least (sucᵖ p) ⊥ᵖ       r        x y = x
joinᴺ-least (sucᵖ p) zeroᵖ    r        x y = x
joinᴺ-least (sucᵖ p) (sucᵖ q) (sucᵖ r) x y = joinᴺ-least p q r x y

joinᴺ-left : (p q r : Natᵖ) → p ⊑ᴺ r → q ⊑ᴺ r → p ⊑ᴺ joinᴺ p q
joinᴺ-left ⊥ᵖ       q        r        x y = tt
joinᴺ-left zeroᵖ    q        r        x y = tt
joinᴺ-left (sucᵖ p) ⊥ᵖ       r        x y = reflᴺ p
joinᴺ-left (sucᵖ p) zeroᵖ    r        x y = reflᴺ p
joinᴺ-left (sucᵖ p) (sucᵖ q) (sucᵖ r) x y = joinᴺ-left p q r x y

joinᴺ-right : (p q r : Natᵖ) → p ⊑ᴺ r → q ⊑ᴺ r → q ⊑ᴺ joinᴺ p q
joinᴺ-right ⊥ᵖ       q        r        x y = reflᴺ q
joinᴺ-right zeroᵖ    ⊥ᵖ       r        x y = tt
joinᴺ-right zeroᵖ    zeroᵖ    r        x y = tt
joinᴺ-right zeroᵖ    (sucᵖ q) zeroᵖ    x ()
joinᴺ-right (sucᵖ p) ⊥ᵖ       r        x y = tt
joinᴺ-right (sucᵖ p) zeroᵖ    (sucᵖ r) x ()
joinᴺ-right (sucᵖ p) (sucᵖ q) (sucᵖ r) x y = joinᴺ-right p q r x y

join-least : (τ : Ty) (p q r : Part τ) → AtMost τ p r → AtMost τ q r → AtMost τ (joinᵖ τ p q) r
join-least nat     p           q           r           x y = joinᴺ-least p q r x y
join-least (σ ⊗ τ) none        q           r           x y = y
join-least (σ ⊗ τ) (pairᵖ a b) none        r           x y = x
join-least (σ ⊗ τ) (pairᵖ a b) (pairᵖ c d) (pairᵖ e f) (x , x′) (y , y′) =
  join-least σ a c e x y , join-least τ b d f x′ y′

join-left : (τ : Ty) (p q r : Part τ) → AtMost τ p r → AtMost τ q r → AtMost τ p (joinᵖ τ p q)
join-left nat     p           q           r           x y = joinᴺ-left p q r x y
join-left (σ ⊗ τ) none        q           r           x y = tt
join-left (σ ⊗ τ) (pairᵖ a b) none        r           x y = atMost-refl σ a , atMost-refl τ b
join-left (σ ⊗ τ) (pairᵖ a b) (pairᵖ c d) (pairᵖ e f) (x , x′) (y , y′) =
  join-left σ a c e x y , join-left τ b d f x′ y′

join-right : (τ : Ty) (p q r : Part τ) → AtMost τ p r → AtMost τ q r → AtMost τ q (joinᵖ τ p q)
join-right nat     p           q           r           x y = joinᴺ-right p q r x y
join-right (σ ⊗ τ) none        q           r           x y = atMost-refl (σ ⊗ τ) q
join-right (σ ⊗ τ) (pairᵖ a b) none        r           x y = tt
join-right (σ ⊗ τ) (pairᵖ a b) (pairᵖ c d) (pairᵖ e f) (x , x′) (y , y′) =
  join-right σ a c e x y , join-right τ b d f x′ y′

------------------------------------------------------------------------
-- `parts` holds each part that demands something, once and nothing else

Σ-prop : {A : Set} {B : A → Set} → ({a a′ : A} → B a → B a′ → a ≡ a′) → ({a : A} → Prop (B a)) → Prop (Σ A B)
Σ-prop {A} {B} same once (a , b) (a′ , b′) = go (same b b′) b b′
  where
  go : {a a′ : A} → a ≡ a′ → (b : B a) (b′ : B a′) → (a , b) ≡ (a′ , b′)
  go refl b b′ = cong (_ ,_) (once b b′)

by-prop : {A B : Set} → Prop A → Prop B → (A → B) → (B → A) → A ≅ B
by-prop a b f g = iso f g (λ x → a (g (f x)) x) (λ y → b (f (g y)) y)

prop-by : {A B : Set} → A ≅ B → Prop B → Prop A
prop-by c b x y = trans (sym (from-to c x)) (trans (cong (from c) (b (to c x) (to c y))) (from-to c y))

part-unique : (τ : Ty) {p q : Part τ} → Prop (p ≡ q)
part-unique τ = unique (_≟ᵖ_ {τ})

the-one : {A : Set} {v a : A} → v ∈ one a → a ≡ v
the-one = to ∈-one

one-prop : {A : Set} → ({x y : A} → Prop (x ≡ y)) → {v a : A} → Prop (v ∈ one a)
one-prop u = prop-by ∈-one u

toᴺ : (p q : Natᵖ) → p ∈ partsᴺ q → Some nat p × (p ⊑ᴺ q)
toᴺ p zeroᵖ    (inl refl) = tt , tt
toᴺ p (sucᵖ q) (inl refl) = tt , tt
toᴺ p (sucᵖ q) (inr m) with to (∈-each (partsᴺ q) _) m
... | x , n , inl refl = tt , snd (toᴺ x q n)

fromᴺ : (p q : Natᵖ) → Some nat p → p ⊑ᴺ q → p ∈ partsᴺ q
fromᴺ zeroᵖ            zeroᵖ    s b = inl refl
fromᴺ (sucᵖ ⊥ᵖ)        (sucᵖ q) s b = inl refl
fromᴺ (sucᵖ zeroᵖ)     (sucᵖ q) s b = inr (from (∈-each (partsᴺ q) _) (zeroᵖ , fromᴺ zeroᵖ q tt b , inl refl))
fromᴺ (sucᵖ (sucᵖ p))  (sucᵖ q) s b = inr (from (∈-each (partsᴺ q) _) (sucᵖ p , fromᴺ (sucᵖ p) q tt b , inl refl))

-- Two disjoint propositions, or a proposition twice, in a sum.
⊎-prop : {A B : Set} → Prop A → Prop B → (A → B → ⊥) → Prop (A ⊎ B)
⊎-prop a b apart (inl x) (inl y) = cong inl (a x y)
⊎-prop a b apart (inl x) (inr y) = ⊥-elim (apart x y)
⊎-prop a b apart (inr x) (inl y) = ⊥-elim (apart y x)
⊎-prop a b apart (inr x) (inr y) = cong inr (b x y)

onceᴺ : (p q : Natᵖ) → Prop (p ∈ partsᴺ q)
onceᴺ p zeroᵖ    = one-prop (part-unique nat)
onceᴺ p (sucᵖ q) = ⊎-prop (part-unique nat)
  (prop-by (∈-each (partsᴺ q) _) (Σ-prop
    (λ a b → cong pred (trans (the-one (snd a)) (sym (the-one (snd b)))))
    (λ a b → pair≡ (onceᴺ _ q (fst a) (fst b)) (one-prop (part-unique nat) (snd a) (snd b)))))
  λ e m → let (x , n , f) = to (∈-each (partsᴺ q) _) m in
    subst (Some nat) (cong pred (trans (the-one f) (sym e))) (fst (toᴺ x q n))

-- The parts of a pair: any part of each field, also none of it.
Field : (τ : Ty) → Part τ → Part τ → Set
Field τ q p = p ∈ (nothingOf τ ∷ parts τ q)

pair-parts : (σ τ : Ty) (a : Part σ) (b : Part τ) (p : Part (σ ⊗ τ))
           → p ∈ parts (σ ⊗ τ) (pairᵖ a b)
           ≅ Σ (Part σ) λ x → Field σ a x × Σ (Part τ) λ y → Field τ b y × (pairᵖ x y ≡ p)
pair-parts σ τ a b p =
  ∈-each (nothingOf σ ∷ parts σ a) (λ x → each (nothingOf τ ∷ parts τ b) λ y → one (pairᵖ x y)) ∘≅
  Σ≅ λ x → ×≅ id≅ (∈-each (nothingOf τ ∷ parts τ b) (λ y → one (pairᵖ x y)) ∘≅ Σ≅ λ y → ×≅ id≅ ∈-one)

parts-to : (τ : Ty) (p q : Part τ) → p ∈ parts τ q → Some τ p × AtMost τ p q
-- A field that nobody looks at, or a part of it.
field-to : (τ : Ty) (p q : Part τ) → p ∈ (nothingOf τ ∷ parts τ q) → AtMost τ p q
parts-to nat     p q           m = toᴺ p q m
parts-to (σ ⊗ τ) p (pairᵖ a b) m with to (pair-parts σ τ a b p) m
... | x , n , y , n′ , refl = tt , field-to σ x a n , field-to τ y b n′
field-to τ p q (inl refl) = nothing-atMost τ q
field-to τ p q (inr m)    = snd (parts-to τ p q m)

some? : (τ : Ty) (p : Part τ) → (nothingOf τ ≡ p) ⊎ Some τ p
some? nat     ⊥ᵖ          = inl refl
some? nat     zeroᵖ       = inr tt
some? nat     (sucᵖ _)    = inr tt
some? (σ ⊗ τ) none        = inl refl
some? (σ ⊗ τ) (pairᵖ _ _) = inr tt

parts-from : (τ : Ty) (p q : Part τ) → Some τ p → AtMost τ p q → p ∈ parts τ q
field-from : (τ : Ty) (p q : Part τ) → AtMost τ p q → p ∈ (nothingOf τ ∷ parts τ q)
parts-from nat     p           q           s b       = fromᴺ p q s b
parts-from (σ ⊗ τ) (pairᵖ x y) (pairᵖ a b) s (c , d) =
  from (pair-parts σ τ a b (pairᵖ x y)) (x , field-from σ x a c , y , field-from τ y b d , refl)
field-from τ p q b with some? τ p
... | inl e = inl e
... | inr s = inr (parts-from τ p q s b)

parts-once : (τ : Ty) (p q : Part τ) → Prop (p ∈ parts τ q)
field-once : (τ : Ty) (p q : Part τ) → Prop (p ∈ (nothingOf τ ∷ parts τ q))
parts-once nat     p q           = onceᴺ p q
parts-once (σ ⊗ τ) p (pairᵖ a b) = prop-by (pair-parts σ τ a b p) (Σ-prop
  (λ { (_ , _ , _ , e) (_ , _ , _ , f) → cong (firstOr (nothingOf σ)) (trans e (sym f)) })
  λ { (m , r) (m′ , r′) → pair≡ (field-once σ _ a m m′) (Σ-prop
    (λ { (_ , e) (_ , f) → cong (secondOr (nothingOf τ)) (trans e (sym f)) })
    (λ { (n , e) (n′ , f) → pair≡ (field-once τ _ b n n′) (part-unique (σ ⊗ τ) e f) }) r r′) })
field-once τ p q = ⊎-prop (part-unique τ) (parts-once τ p q)
  λ e m → nothing-not-some τ (subst (Some τ) (sym e) (fst (parts-to τ p q m)))

-- Also for a `q` that is itself a part of a value.
parts-exact : (τ : Ty) (p q : Part τ) → p ∈ parts τ q ≅ Some τ p × AtMost τ p q
parts-exact τ p q = by-prop (parts-once τ p q)
  (λ { (s , b) (s′ , b′) → pair≡ (some-prop τ p s s′) (atMost-prop τ p q b b′) })
  (parts-to τ p q) (λ { (s , b) → parts-from τ p q s b })
