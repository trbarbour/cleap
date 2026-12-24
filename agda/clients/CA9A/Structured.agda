{-# OPTIONS --safe --cubical --guardedness #-}

-- Step CA9A, part 4. The labelled choice by way of the Structure Identity Principle, about the same explicit maps. No
-- result of the core depends on this module, and it is experimental evidence (doc/TASK-CA8.md, section 4).
--
-- Three uniqueness statements are kept apart: of the underlying function, of the structured equivalence, and of the
-- path between the structured types. The second and third need the codes to form a set.
module CA9A.Structured where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.SIP
open import Cubical.Foundations.Univalence
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Equality using (eqToPath; pathToEq)
open import Cubical.Data.Int using (ℤ; pos; injPos)
open import Cubical.Data.Nat using (ℕ; zero; suc; znots; snotz)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.S1 using (S¹; base; loop; rotLoop; winding)
open import Cubical.Structures.Auto
open import Cubical.Structures.Pointed
open import Cubical.Structures.Product

open import Interface.Choice
open import Univalence.Bridge using (asEquiv)
open import CA9A.Labels using (KeepsMap; one-question; keeps→straight)
import CA9A.Naturals as N

------------------------------------------------------------------------
-- The carrier is a type, the structure two labels, and a morphism an equivalence that keeps both.

LabelStructure : Type → Type
LabelStructure = ProductStructure PointedStructure PointedStructure

KeepsLabels : StrEquiv LabelStructure ℓ-zero
KeepsLabels = ProductEquivStr PointedEquivStr PointedEquivStr

labels-univalent : UnivalentStr LabelStructure KeepsLabels
labels-univalent = productUnivalentStr PointedEquivStr pointedUnivalentStr PointedEquivStr pointedUnivalentStr

Labelled : Type₁
Labelled = TypeWithStr ℓ-zero LabelStructure

sideᴸ codeᴸ : Labelled
sideᴸ = Side , left , right
codeᴸ = Code , c0 , c1

-- The hypothesis on law fields: equality of codes is a proposition.
isSetCode : isSet Code
isSetCode = isSetRetract (from) (to) back (isSetBool)
  where
  open import Cubical.Data.Bool using (Bool; true; false; isSetBool)
  from : Code → Bool
  from c0 = false
  from c1 = true
  to : Bool → Code
  to false = c0
  to true  = c1
  back : (c : Code) → to (from c) ≡ c
  back c0 = refl
  back c1 = refl

------------------------------------------------------------------------
-- 1. The function. It is the core's theorem, and needs no inverse.

function-unique : isContr (Σ[ f ∈ (Side → Code) ] ((s : Side) → pickCode (f s) c0 c1 ≡ pickSide s c0 c1))
function-unique = (straightTo , λ { left → refl ; right → refl }) , λ (f , law) →
  Σ≡Prop (λ f → isPropΠ λ s → isSetCode _ _)
    (funExt λ s → sym (eqToPath (one-question f (λ s → pathToEq (law s)) s)))

-- 2. The structured equivalence, with its proofs.
labelled-equiv : sideᴸ ≃[ KeepsLabels ] codeᴸ
labelled-equiv = asEquiv straight , refl , refl

equivalence-unique : isContr (sideᴸ ≃[ KeepsLabels ] codeᴸ)
equivalence-unique = labelled-equiv , λ (e , p , q) →
  Σ≡Prop (λ e → isProp× (isSetCode _ _) (isSetCode _ _))
    (equivEq (funExt λ { left → sym p ; right → sym q }))

-- 3. The path between the structured types, by the Structure Identity Principle.
labelled-path : sideᴸ ≡ codeᴸ
labelled-path = sip labels-univalent sideᴸ codeᴸ labelled-equiv

path-unique : isContr (sideᴸ ≡ codeᴸ)
path-unique = isOfHLevelRespectEquiv 0 (SIP labels-univalent sideᴸ codeᴸ) equivalence-unique

-- Without the labels the third statement is false: a bijection of carriers doesn't give a unique path.
c0≢c1 : c0 ≡ c1 → ⊥
c0≢c1 p = subst (λ { c0 → Unit ; c1 → ⊥ }) p tt

bare-paths-differ : isProp (Side ≡ Code) → ⊥
bare-paths-differ same =
  c0≢c1 (cong (λ p → transport p left) (same (ua (asEquiv straight)) (ua (asEquiv crossed))))

crossed-excluded : KeepsLabels sideᴸ codeᴸ (asEquiv crossed) → ⊥
crossed-excluded (p , _) = c0≢c1 (sym p)

------------------------------------------------------------------------
-- The branch law as the structure. For results in sets it is a proposition, and again leaves one equivalence.

KeepsInSets : (Side → Code) → Type₁
KeepsInSets f = (B : hSet ℓ-zero) (s : Side) (l r : ⟨ B ⟩) → pickCode (f s) l r ≡ pickSide s l r

isPropKeepsInSets : (f : Side → Code) → isProp (KeepsInSets f)
isPropKeepsInSets f = isPropΠ4 λ B s l r → str B _ _

straight-in-sets : KeepsInSets straightTo
straight-in-sets B s l r = eqToPath (straight-keeps s l r)

branch-equivalence-unique : isContr (Σ[ e ∈ (Side ≃ Code) ] KeepsInSets (equivFun e))
branch-equivalence-unique = (asEquiv straight , straight-in-sets) , λ (e , law) →
  Σ≡Prop (λ e → isPropKeepsInSets (equivFun e)) (equivEq (funExt λ s →
    sym (eqToPath (one-question (equivFun e) (λ s → pathToEq (law (Code , isSetCode) s c0 c1)) s))))

-- With results in a type that isn't a set, the law has more than one proof, even for one map. So the unrestricted law
-- can't simply be treated as a proposition. (Nothing is claimed about proofs uniform in all types.)
KeepsInCircle : Type
KeepsInCircle = (s : Side) (l r : S¹) → pickCode (straightTo s) l r ≡ pickSide s l r

circle-law-varies : isProp KeepsInCircle → ⊥
circle-law-varies same = znots (injPos (cong (λ law → winding (law left base base)) (same still turned)))
  where
  still turned : KeepsInCircle
  still  left  l r = refl
  still  right l r = refl
  turned left  l r = rotLoop l
  turned right l r = rotLoop r

------------------------------------------------------------------------
-- A dependent client: an operation on a labelled type, with laws about the labels. It moves with its laws, and an
-- equation says what the moved operation does in terms of the explicit map.

moved : (F : Labelled → Type) → F sideᴸ → F codeᴸ
moved F = subst F labelled-path

-- Since the path is unique, no other structured path moves a client elsewhere.
moved-unique : (F : Labelled → Type) (p : sideᴸ ≡ codeᴸ) (x : F sideᴸ) → subst F p x ≡ moved F x
moved-unique F p x = cong (λ q → subst F q x) (isContr→isProp path-unique p labelled-path)

Weight : Labelled → Type
Weight (X , l , r) = Σ[ w ∈ (X → ℕ) ] (w l ≡ 0) × (w r ≡ 1)

side-weight : Weight sideᴸ
side-weight = (λ s → pickSide s 0 1) , refl , refl

code-weight : Weight codeᴸ
code-weight = moved Weight side-weight

-- Whatever the weight and its laws.
weight-observed : (x : Weight sideᴸ) (s : Side) → fst (moved Weight x) (straightTo s) ≡ fst x s
weight-observed x left  = refl
weight-observed x right = refl

-- The second client: a swap of the labels. Only its type, its instance and its equation are new.
Swap : Labelled → Type
Swap (X , l , r) = Σ[ n ∈ (X → X) ] (n l ≡ r) × (n r ≡ l) × ((x : X) → n (n x) ≡ x)

side-swap : Swap sideᴸ
side-swap = (λ s → pickSide s right left) , refl , refl , λ { left → refl ; right → refl }

code-swap : Swap codeᴸ
code-swap = moved Swap side-swap

swap-observed : (x : Swap sideᴸ) (s : Side) → fst (moved Swap x) (straightTo s) ≡ straightTo (fst x s)
swap-observed x left  = refl
swap-observed x right = refl

------------------------------------------------------------------------
-- Initiality, for sets and for all types

AlgebraStructure = AutoStructure λ (X : Type) → X × (X → X)
KeepsAlgebra = AutoEquivStr λ (X : Type) → X × (X → X)

algebra-univalent : UnivalentStr AlgebraStructure KeepsAlgebra
algebra-univalent = autoUnivalentStr λ (X : Type) → X × (X → X)

Algebraᵀ : Type₁
Algebraᵀ = TypeWithStr ℓ-zero AlgebraStructure

Homᵀ : Algebraᵀ → Algebraᵀ → Type
Homᵀ (X , z , s) (T , t , k) = Σ[ h ∈ (X → T) ] (h z ≡ t) × ((n : X) → h (s n) ≡ k (h n))

natᵀ binᵀ : Algebraᵀ
natᵀ = ℕ , zero , suc
binᵀ = N.Bin , N.e , N.inc

-- The core's initiality is about functions. For a target that is a set it gives a contractible type of homomorphisms.
asAlgebra : Algebraᵀ → N.Algebra
asAlgebra (X , z , s) = N.algebra X z s

initial-in-sets : (A : Algebraᵀ) → N.Initial (asAlgebra A)
                → (T : Algebraᵀ) → isSet (typ T) → isContr (Homᵀ A T)
initial-in-sets A init T set = centre , λ (h , p , q) →
  Σ≡Prop (λ h → isProp× (set _ _) (isPropΠ λ _ → set _ _))
    (funExt λ n → sym (eqToPath (N.only init (asAlgebra T) h (N.hom (pathToEq p) (λ n → pathToEq (q n))) n)))
  where
  it = N.iterate-hom init (asAlgebra T)
  centre : Homᵀ A T
  centre = N.iterate init (asAlgebra T) , eqToPath (N.at-point it) , λ n → eqToPath (N.at-step it n)

-- For a target with higher paths the evidence has to be matched as well. That is a further theorem, proved here for
-- Peano numbers directly.
HigherInitial : Algebraᵀ → Type₁
HigherInitial A = (T : Algebraᵀ) → isContr (Homᵀ A T)

corner : {T : Type} {x y z : T} (q : x ≡ y) (r : y ≡ z) → PathP (λ i → (q ∙ r) i ≡ r i) q refl
corner q = J (λ _ r → PathP (λ i → (q ∙ r) i ≡ r i) q refl)
  (subst (λ q′ → PathP (λ i → q′ i ≡ _) q refl) (compPath-filler q refl) (λ i j → q (i ∨ j)))

nat-higher : HigherInitial natᵀ
nat-higher (T , t , k) = (it , refl , λ _ → refl) , λ (h , p , q) → sym (toCentre h p q)
  where
  it : ℕ → T
  it zero    = t
  it (suc n) = k (it n)
  module _ (h : ℕ → T) (p : h zero ≡ t) (q : (n : ℕ) → h (suc n) ≡ k (h n)) where
    same : (n : ℕ) → h n ≡ it n
    same zero    = p
    same (suc n) = q n ∙ cong k (same n)
    toCentre : (h , p , q) ≡ (it , refl , λ _ → refl)
    toCentre i = (λ n → same n i) , (λ j → p (i ∨ j)) , λ n → corner (q n) (cong k (same n)) i

-- The binary numerals get it by the second use of the Structure Identity Principle, along the core's comparison.
algebra-path : natᵀ ≡ binᵀ
algebra-path = sip algebra-univalent natᵀ binᵀ (asEquiv N.nat≅bin , refl , λ _ → refl)

bin-higher : HigherInitial binᵀ
bin-higher = subst HigherInitial algebra-path nat-higher

-- What uniqueness of the function leaves open: here one function has two different proofs that it keeps the point.
circleᵀ : Algebraᵀ
circleᵀ = S¹ , base , λ x → x

evidence-varies : isProp ((λ (_ : ℕ) → base) zero ≡ base) → ⊥
evidence-varies same = znots (injPos (cong winding (same refl loop)))
