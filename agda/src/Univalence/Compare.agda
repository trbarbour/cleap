{-# OPTIONS --safe --cubical --guardedness #-}

-- The three routes give the same maps, for every correspondence and every family.
-- And what is left to compute on each route, on variables and on closed data.
module Univalence.Compare where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Transport using (transport⁻; transport⁻Transport)
open import Cubical.Foundations.Univalence
open import Cubical.Core.Glue using (glue)

import Kics.Base as K
import Kics.Bag as K
open import Kics.Runtime using (Decisions; ID; Tree; Derivation)
open import Link.Follow using (Corresponds)
import Link.Along as Hand
open import Orders
open import Univalence.Bridge
import Univalence.ByLibrary as Library
import Univalence.ByTransport as Transport

------------------------------------------------------------------------
-- `along`, on variables

module _ {A B : Type} (c : A K.≅ B) (P : A → Type) where
  private
    S = Σ B (P ∘ K.from c)
    T = Σ A P
    byHand : S K.≅ T
    byHand = Hand.along c P
    byLibrary : Iso S T
    byLibrary = Library.along c P
    byTransport : S ≡ T
    byTransport = Transport.along c P

  -- By hand and with the library the forward map reduces to the same thing.
  forward-library : (x : S) → K.to byHand x ≡ Iso.fun byLibrary x
  forward-library x = refl

  -- Transport has to be shown equal to it.
  forward-transport : (x : S) → transport byTransport x ≡ K.to byHand x
  forward-transport (b , p) = fromPathP λ n → ua-gluePt e n b , p
    where e = invEquiv (asEquiv c)

  -- With the forward maps the inverses agree as well.
  backward-library : (y : T) → K.from byHand y ≡ Iso.inv byLibrary y
  backward-library y = sym (Iso.leftInv byLibrary (K.from byHand y)) ∙ cong (Iso.inv byLibrary) (Iso.rightInv (asIso byHand) y)

  backward-transport : (y : T) → transport⁻ byTransport y ≡ K.from byHand y
  backward-transport y = cong (transport⁻ byTransport) (sym (forward-transport _ ∙ Iso.rightInv (asIso byHand) y))
                       ∙ transport⁻Transport byTransport (K.from byHand y)

  -- What a caller sees first, the new base, reduces by hand and with the library.
  base-by-hand : (y : T) → fst (K.from byHand y) ≡ K.to c (fst y)
  base-by-hand y = refl
  base-by-library : (y : T) → fst (Iso.inv byLibrary y) ≡ K.to c (fst y)
  base-by-library y = refl

------------------------------------------------------------------------
-- The two clients, on variables

module _ {A B : Type} (δ : Decisions) (t : Tree A) {v : A} (u : Tree B) {w : B} (c : Corresponds δ t v u w) (k : ID) where
  private
    D = Derivation δ t v
    E = Derivation δ u w
    F = WentLeft δ t {v} k
    module H = ByHand δ t u c k

  located-library : (x : Located D F) → K.to H.located x ≡ Iso.fun (Library.located δ t u c k) x
  located-library x = refl

  located-transport : (x : Located D F) → Transport.located δ t u c k x ≡ K.to H.located x
  located-transport (d , l) = fromPathP λ n → ua-gluePt e n d , glue (λ { (n = i0) → l ; (n = i1) → K.to (H.same-left d) l }) (K.to (H.same-left d) l)
    where e = asEquiv (fst c)

  decide-transport : (x : Test D F) (d : E) → Test.decide (Transport.tested δ t u c k x) d ≡ Test.decide (H.tested x) d
  decide-transport x d = cong (Test.decide x) (~uaβ (asEquiv (fst c)) d)

------------------------------------------------------------------------
-- On closed data: the two orders of demand

moved-by-transport : ID → K.Bool
moved-by-transport k = Test.decide (Transport.tested K.[] left-first right-first two-orders k (leftTest K.[] left-first k)) other-order

_ : moved-by-transport i ≡ K.true
_ = refl
_ : moved-by-transport j ≡ K.false
_ = refl

-- With the library the forward map computes to the literal answer.
_ : Iso.fun (Library.located K.[] left-first right-first two-orders i) (one-order , i-left) ≡ (other-order , K.refl)
_ = refl

-- Its inverse map gives the derivation, and a proof beside it that is stuck
-- (test/refused/LibraryInverse.agda).
_ : fst (Iso.inv (Library.located K.[] left-first right-first two-orders i) (other-order , K.refl)) ≡ one-order
_ = refl

-- With transport the tag is that of the other derivation, and the equality inside
-- it is stuck (test/refused/TransportedDerivation.agda). So a lemma is needed even
-- for closed data.
located-closed : Transport.located K.[] left-first right-first two-orders i (one-order , i-left) ≡ (other-order , K.refl)
located-closed = located-transport K.[] left-first right-first two-orders i (one-order , i-left)
