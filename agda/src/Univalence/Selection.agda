{-# OPTIONS --safe --cubical --guardedness #-}

-- `--guardedness` is only there because the cubical library is built with it.

-- What computational univalence contributes: a client of branch selection is
-- moved from a two-constructor tag to a two-element index.
module Univalence.Selection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence
open import Cubical.Data.Nat using (isSetℕ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Data.Equality using (eqToPath; pathToEq; pathToEq-eqToPath)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List

open import Kics.Runtime
import Kics.Base as K
open import Kics.Examples using (coinᴸ; observeNat)

data Tag : Type where
  first second : Tag

data Index : Type where
  #0 #1 : Index

------------------------------------------------------------------------
-- The client: an operation and the laws that make it correct. The type of
-- branches is a parameter, so nothing below depends on trees.

record Selector (B : Type) (T : Type) : Type where
  constructor selector
  field
    left-tag right-tag : T
    select             : T → B → B → B
    selects-left       : (l r : B) → select left-tag  l r ≡ l
    selects-right      : (l r : B) → select right-tag l r ≡ r
open Selector

pick : {B : Type} → Tag → B → B → B
pick first  l r = l
pick second l r = r

onTags : (B : Type) → Selector B Tag
onTags B = selector first second pick (λ _ _ → refl) (λ _ _ → refl)

------------------------------------------------------------------------
-- The equivalence, needed by both routes

toIndex : Tag → Index
toIndex first  = #0
toIndex second = #1

toTag : Index → Tag
toTag #0 = first
toTag #1 = second

index-tag : (i : Index) → toIndex (toTag i) ≡ i
index-tag #0 = refl
index-tag #1 = refl

tag-index : (t : Tag) → toTag (toIndex t) ≡ t
tag-index first  = refl
tag-index second = refl

Tag≃Index : Tag ≃ Index
Tag≃Index = isoToEquiv (iso toIndex toTag index-tag tag-index)

------------------------------------------------------------------------
-- Route 1, univalence: one line, and it would be the same line for any other
-- structure on tags.

transported : (B : Type) → Selector B Index
transported B = subst (Selector B) (ua Tag≃Index) (onTags B)

-- Route 2, by hand: the operation and every law are restated.
direct : (B : Type) → Selector B Index
direct B = selector (toIndex first) (toIndex second) (λ i → pick (toTag i))
  (λ l r → cong (λ t → pick t l r) (tag-index first))
  (λ l r → cong (λ t → pick t l r) (tag-index second))

------------------------------------------------------------------------
-- The transported value, on both tags

-- The tags compute.
left-is-#0 : (B : Type) → left-tag (transported B) ≡ #0
left-is-#0 B = refl

right-is-#1 : (B : Type) → right-tag (transported B) ≡ #1
right-is-#1 B = refl

-- On closed data the operation computes as well: `refl` runs the transport.
computes-#0 : select (transported Nat) #0 3 5 ≡ 3
computes-#0 = refl

computes-#1 : select (transported Nat) #1 3 5 ≡ 5
computes-#1 = refl

coins : Tree Nat
coins = observeNat (coinᴸ [])

search-computes : search 1 [] (select (transported (Tree Nat)) #0 coins fail)
                ≡ outcome (0 ∷ 1 ∷ []) exhausted
search-computes = refl

-- On variables it does not: a transport along a constant line is left behind,
-- so this `refl` is refused (refused/Transport.agda) and the law is needed.
selects-#0 : {B : Type} (l r : B) → select (transported B) #0 l r ≡ l
selects-#0 {B} = selects-left (transported B)

selects-#1 : {B : Type} (l r : B) → select (transported B) #1 l r ≡ r
selects-#1 {B} = selects-right (transported B)

-- By hand it reduces on variables.
direct-search-computes : search 1 [] (select (direct (Tree Nat)) #0 coins fail)
                       ≡ outcome (0 ∷ 1 ∷ []) exhausted
direct-search-computes = refl

direct-computes : {B : Type} (l r : B) → select (direct B) #0 l r ≡ l
direct-computes l r = refl

-- The two routes give the same operation.
agree : {B : Type} (i : Index) (l r : B) → select (transported B) i l r ≡ select (direct B) i l r
agree #0 = selects-#0
agree #1 = selects-#1

------------------------------------------------------------------------
-- What univalence does not contribute: the choice of the right equivalence.
-- The swap transports to a lawful selector whose left tag is `#1`.

swapped : Tag ≃ Index
swapped = isoToEquiv (iso to from to-from from-to)
  where
  to : Tag → Index
  to first  = #1
  to second = #0
  from : Index → Tag
  from #0 = second
  from #1 = first
  to-from : ∀ i → to (from i) ≡ i
  to-from #0 = refl
  to-from #1 = refl
  from-to : ∀ t → from (to t) ≡ t
  from-to first  = refl
  from-to second = refl

swapped-selector : (B : Type) → Selector B Index
swapped-selector B = subst (Selector B) (ua swapped) (onTags B)

swapped-picks-right : select (swapped-selector Nat) #0 3 5 ≡ 5
swapped-picks-right = refl

------------------------------------------------------------------------
-- Equal answers do not make derivations equivalent: `0 ⁇ 0` and `0` have the
-- same answer, reached in two ways and in one.

twoWays oneWay : Tree Nat
twoWays = choice [] (ret 0) (ret 0)
oneWay  = ret 0

Reaches : Tree Nat → Nat → Type
Reaches t v = Derivation [] t v

same-answers : (v : Nat) → (Reaches twoWays v → Reaches oneWay v)
                         × (Reaches oneWay v → Reaches twoWays v)
same-answers v = (λ { (K.inl p) → p ; (K.inr p) → p }) , K.inl

one-derivation : isProp (Reaches oneWay 0)
one-derivation p q = sym (pathToEq-eqToPath p) ∙ cong pathToEq (isSetℕ 0 0 (eqToPath p) (eqToPath q)) ∙ pathToEq-eqToPath q

not-equivalent : Reaches twoWays 0 ≃ Reaches oneWay 0 → ⊥
not-equivalent e = distinct (isOfHLevelRespectEquiv 1 (invEquiv e) one-derivation (K.inl K.refl) (K.inr K.refl))
  where
  Side : Reaches twoWays 0 → Type
  Side (K.inl _) = K.⊤
  Side (K.inr _) = ⊥
  distinct : K.inl K.refl ≡ K.inr K.refl → ⊥
  distinct p = subst Side p K.tt
