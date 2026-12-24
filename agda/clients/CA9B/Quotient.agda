{-# OPTIONS --safe --cubical --guardedness #-}

-- Step CA9B, the third route: lists up to agreement of lookups, as a set quotient.
-- The values must form a set. That the keys do follows from their decision.
module CA9B.Quotient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence
open import Cubical.Data.Equality using (eqToPath; pathToEq)
open import Cubical.Data.Nat.Properties using (isSetℕ)
import Cubical.Data.Maybe as M
open import Cubical.Data.List.Properties using (isOfHLevelList)
open import Cubical.HITs.SetQuotients
import Cubical.Relation.Nullary as N
open import Cubical.Relation.Binary.Base using (module BinaryRelation)

import Kics.Base as B
open B using (Maybe; just; nothing; List; []; _∷_; _,_; Nat)
open import CA9B.Keys
open import CA9B.Contract
open import CA9B.Stores
open import CA9B.Laws
open import CA9B.Clients renaming (sym to symᴮ)
open import CA9B.Normal
open import CA9B.Enumerations using (length)
open import CA9B.Controls using (pop; bare; hidden; hidden-agrees)

-- Optional values form a set if the values do. The library has a `Maybe` of its own.
isSetMaybe : {A : Type} → isSet A → isSet (Maybe A)
isSetMaybe {A} setA = isOfHLevelRetract 2 there back again (M.isOfHLevelMaybe 0 setA)
  where
  there : Maybe A → M.Maybe A
  there nothing  = M.nothing
  there (just a) = M.just a
  back : M.Maybe A → Maybe A
  back M.nothing  = nothing
  back (M.just a) = just a
  again : ∀ m → back (there m) ≡ m
  again nothing  = refl
  again (just _) = refl

-- Keys form a set because they can be decided (Hedberg).
isSetKeys : {K : Type} → Decides K → isSet K
isSetKeys _≟_ = N.Discrete→isSet λ j k → convert (j ≟ k)
  where
  convert : ∀ {j k} → Dec (j B.≡ k) → N.Dec (j ≡ k)
  convert (yes p) = N.yes (eqToPath p)
  convert (no ¬p) = N.no λ p → absurd (¬p (pathToEq p))
    where
    absurd : B.⊥ → _
    absurd ()

module _ {K V : Type} (_≟_ : Decides K) where

  -- The relation is the core's, on lists on both sides.
  _~_ : Bindings K V → Bindings K V → Type
  _~_ = Agree (lists _≟_ V) (lists _≟_ V)

  ~-equivalence : BinaryRelation.isEquivRel _~_
  ~-equivalence = BinaryRelation.equivRel
    (λ s k → B.refl) (λ s s' a k → symᴮ (a k)) (λ s s' s'' a b k → a k then b k)

  Quotient : Type
  Quotient = Bindings K V / _~_

  -- Update needs the congruence law alone, since the quotient itself is a set.
  updateQ : K → V → Quotient → Quotient
  updateQ k v = rec squash/ (λ s → [ (k , v) ∷ s ])
    (λ s s' a → eq/ _ _ (agree-update (lists _≟_ V) (lists _≟_ V) _≟_ (lists-lawful _≟_) (lists-lawful _≟_) k v s s' a))

  -- To leave the quotient for a type, that type must be a set.
  module Observed (setV : isSet V) where

    setTable : isSet (Table K V)
    setTable = isSetΠ λ _ → isSetMaybe setV

    toTable : Quotient → Table K V
    toTable = rec setTable (find _≟_) (λ s s' a → funExt λ k → eqToPath (a k))

    -- The relation is exactly equality in the quotient.
    exactly : (s s' : Bindings K V) → [ s ] ≡ [ s' ] → s ~ s'
    exactly s s' p k = pathToEq (λ i → toTable (p i) k)

    quotients : Store K V
    quotients = record { State = Quotient ; empty = [ [] ] ; lookup = toTable ; update = updateQ }

    -- The laws are propositions, so it is enough to have them for lists. The core
    -- states them with builtin equality.
    private
      law : {A : Type} → isSet A → (f g : Quotient → A) → ((s : Bindings K V) → f [ s ] B.≡ g [ s ]) → (q : Quotient) → f q B.≡ g q
      law setA f g h q = pathToEq (elimProp {P = λ q → f q ≡ g q} (λ _ → setA _ _) (λ s → eqToPath (h s)) q)

    quotients-lawful : Lawful quotients
    quotients-lawful = record
      { empties = λ _ → B.refl
      ; same    = λ k v → law setMaybe (λ q → toTable (updateQ k v q) k) (λ _ → just v) (L.same k v)
      ; others  = λ k v q j k≢j → law setMaybe (λ q → toTable (updateQ k v q) j) (λ q → toTable q j) (λ s → L.others k v s j k≢j) q
      }
      where
      module L = Lawful (lists-lawful {V = V} _≟_)
      setMaybe = isSetMaybe setV

    --------------------------------------------------------------------
    -- With an enumeration of the keys, the quotient is the type of tables

    module Compared (e : Enumeration K) where
      open Enumeration e

      fromTable : Table K V → Quotient
      fromTable t = [ entries keys t ]

      to-from : (t : Table K V) → toTable (fromTable t) ≡ t
      to-from t = funExt λ k → eqToPath (table-round-trip _≟_ e t k)

      from-to : (q : Quotient) → fromTable (toTable q) ≡ q
      from-to = elimProp (λ _ → squash/ _ _) (λ s → eq/ _ _ (normal-agrees _≟_ e s))

      quotient≃table : Quotient ≃ Table K V
      quotient≃table = isoToEquiv (iso toTable fromTable to-from from-to)

      -- A representative, computed and not chosen: the enumeration decides it. The
      -- lists are a set because the keys and the values are.
      representative : Quotient → Bindings K V
      representative = rec (isOfHLevelList 0 (isSetΣ (isSetKeys _≟_) (λ _ → setV)))
                           (normal _≟_ e) (λ s s' a → eqToPath (normal-cong _≟_ e s s' a))

      represents : (q : Quotient) → [ representative q ] ≡ q
      represents = elimProp (λ _ → squash/ _ _) (λ s → eq/ _ _ (normal-agrees _≟_ e s))

      ------------------------------------------------------------------
      -- By univalence the two stores are one, with their operations.

      update-commutes : (k : K) (v : V) (q : Quotient) → toTable (updateQ k v q) ≡ Store.update (tables _≟_ V) k v (toTable q)
      update-commutes k v = elimProp (λ _ → setTable _ _) (λ _ → refl)

      stores-equal : quotients ≡ tables _≟_ V
      stores-equal i = record
        { State  = ua quotient≃table i
        ; empty  = ua-gluePath quotient≃table {x = [ [] ]} {y = λ _ → nothing} refl i
        ; lookup = ua→ {e = quotient≃table} {B = λ _ → Table K V} {f₀ = toTable} {f₁ = λ t → t} (λ _ → refl) i
        ; update = λ k v → ua→ {e = quotient≃table} {B = λ i → ua quotient≃table i} {f₀ = updateQ k v} {f₁ = Store.update (tables _≟_ V) k v}
                             (λ q → ua-gluePath quotient≃table (update-commutes k v q)) i
        }

      -- The client theorem from empty states, for these two stores alone.
      clients-equal : {A : Type} (c : Client K V A) → B.fst (run quotients c [ [] ]) ≡ B.fst (run (tables _≟_ V) c (λ _ → nothing))
      clients-equal c i = B.fst (run (stores-equal i) c (Store.empty (stores-equal i)))

  -- The hypothesis on the values can't be dropped: if the quotient, which is a set
  -- whatever the values are, is the type of tables, they form a set.
  values-form-a-set : K → Quotient ≃ Table K V → isSet V
  values-form-a-set k q≃t v w p q = cong (cong (value v)) same-maybe
    where
    setTable : isSet (Table K V)
    setTable = isOfHLevelRespectEquiv 2 q≃t squash/
    value : V → Maybe V → V
    value d (just u) = u
    value d nothing  = d
    same-maybe : cong just p ≡ cong just q
    same-maybe i j = setTable (λ _ → just v) (λ _ → just w) (λ j _ → just (p j)) (λ j _ → just (q j)) i j k

  -- With values that form a set this is the core's theorem again, on a store that
  -- can't be compiled.
  any-client : (setV : isSet V) {A : Type} (c : Client K V A) (q : Quotient) (t : Table K V)
             → Agree (Observed.quotients setV) (tables _≟_ V) q t
             → B._×_ (B.fst (run (Observed.quotients setV) c q) B.≡ B.fst (run (tables _≟_ V) c t))
                     (Agree (Observed.quotients setV) (tables _≟_ V) (B.snd (run (Observed.quotients setV) c q)) (B.snd (run (tables _≟_ V) c t)))
  any-client setV = same-run _ _ _≟_ (Observed.quotients-lawful setV) (tables-lawful _≟_)

------------------------------------------------------------------------
-- What doesn't descend. The hidden binding is lost in the quotient, so neither the
-- raw length nor `pop` is an operation on it.

one-class : [_] {R = _~_ {V = Nat} _≟_} bare ≡ [ hidden ]
one-class = eq/ _ _ hidden-agrees

no-length : (f : Quotient {V = Nat} _≟_ → Nat) → ((s : Bindings Key Nat) → f [ s ] ≡ length s) → B.⊥
no-length f f-is = absurd (pathToEq (sym (f-is bare) ∙ cong f one-class ∙ f-is hidden))
  where
  absurd : 1 B.≡ 2 → B.⊥
  absurd ()

no-pop : (f : Quotient {V = Nat} _≟_ → Quotient {V = Nat} _≟_)
       → ((s : Bindings Key Nat) → f [ s ] ≡ [ pop _≟_ x s ]) → B.⊥
no-pop f f-is = absurd (Observed.exactly _≟_ isSetℕ _ _ (sym (f-is bare) ∙ cong f one-class ∙ f-is hidden) x)
  where
  absurd : nothing B.≡ just 7 → B.⊥
  absurd ()

-- The representative of a closed class reduces, and depends on the enumeration.
module _ where
  open Observed {V = Nat} _≟_ isSetℕ

  closed : Compared.representative x-first [ hidden ] ≡ bare
  closed = refl

  other-representative : Compared.representative y-first [ (x , 1) ∷ (y , 2) ∷ [] ] ≡ (y , 2) ∷ (x , 1) ∷ []
  other-representative = refl
