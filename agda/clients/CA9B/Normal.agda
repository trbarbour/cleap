{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA9B, the second route: one list for each table, with the present entries
-- in the order of an enumeration.
module CA9B.Normal where

open import Kics.Base
open import CA9B.Keys
open import CA9B.Contract
open import CA9B.Stores
open import CA9B.Laws
open import CA9B.Clients

-- The invariant, with no mention of `entries`: the bindings' keys are among `ks`,
-- in that order.
InOrder : {K V : Set} → List K → Bindings K V → Set
InOrder _        []            = ⊤
InOrder []       (_ ∷ _)       = ⊥
InOrder (k ∷ ks) ((j , v) ∷ s) = ((j ≡ k) × InOrder ks s) ⊎ InOrder ks ((j , v) ∷ s)

entries-in-order : {K V : Set} (ks : List K) (t : Table K V) → InOrder ks (entries ks t)
entries-in-order []       t = tt
entries-in-order (k ∷ ks) t with t k
... | just v  = inl (refl , entries-in-order ks t)
... | nothing = later (entries ks t) (entries-in-order ks t)
  where
  later : ∀ s → InOrder ks s → InOrder (k ∷ ks) s
  later []      _ = tt
  later (_ ∷ _) o = inr o

-- Only the values at the listed keys matter.
entries-cong : {K V : Set} (ks : List K) {t u : Table K V} → ((k : K) → k ∈ ks → t k ≡ u k) → entries ks t ≡ entries ks u
entries-cong []       a = refl
entries-cong (k ∷ ks) a rewrite a k (inl refl) | entries-cong ks (λ j j∈ → a j (inr j∈)) = refl

module _ {K V : Set} (_≟_ : Decides K) where

  -- Decoding a table and looking up gives the table back, at each listed key.
  -- Duplicates among the keys would do no harm here.
  absent-stays : (ks : List K) (t : Table K V) (k : K) → t k ≡ nothing → find _≟_ (entries ks t) k ≡ nothing
  absent-stays []       t k none = refl
  absent-stays (j ∷ ks) t k none with t j in eq
  ... | nothing = absent-stays ks t k none
  ... | just v with j ≟ k
  ...   | no _ = absent-stays ks t k none
  ...   | yes refl with () ← sym eq then none

  find-entries : (ks : List K) (t : Table K V) (k : K) → k ∈ ks → find _≟_ (entries ks t) k ≡ t k
  find-entries (j ∷ ks) t k (inl refl) with t j in eq
  ... | just v  = pick-yes (j ≟ j) refl
  ... | nothing = absent-stays ks t j eq
  find-entries (j ∷ ks) t k (inr k∈) with t j in eq
  ... | nothing = find-entries ks t k k∈
  ... | just v with j ≟ k
  ...   | yes refl = sym eq
  ...   | no _     = find-entries ks t k k∈

  not-listed : (ks : List K) (s : Bindings K V) (k : K) → InOrder ks s → (k ∈ ks → ⊥) → find _≟_ s k ≡ nothing
  not-listed _        []            k o          k∉ = refl
  not-listed (i ∷ ks) ((j , v) ∷ s) k (inl (refl , o)) k∉ =
    pick-no (j ≟ k) (λ p → k∉ (inl p)) then not-listed ks s k o (λ m → k∉ (inr m))
  not-listed (i ∷ ks) ((j , v) ∷ s) k (inr o)    k∉ = not-listed ks ((j , v) ∷ s) k o (λ m → k∉ (inr m))

  -- On the invariant the other round trip is an equality of lists. Here
  -- duplicates among the keys would do harm.
  entries-find : (ks : List K) → Distinct ks → (s : Bindings K V) → InOrder ks s → entries ks (find _≟_ s) ≡ s
  entries-find []       _         []            o = refl
  entries-find (k ∷ ks) (_ , ds)  []            o = entries-find ks ds [] (nil ks)
    where
    nil : (ks : List K) → InOrder {V = V} ks []
    nil []      = tt
    nil (_ ∷ _) = tt
  entries-find (k ∷ ks) (k∉ , ds) ((j , v) ∷ s) (inl (refl , o))
    rewrite pick-yes (j ≟ j) {just v} {find _≟_ s j} refl
          | entries-cong ks {find _≟_ ((j , v) ∷ s)} {find _≟_ s} (λ i i∈ → pick-no (j ≟ i) λ { refl → k∉ i∈ })
          | entries-find ks ds s o = refl
  entries-find (k ∷ ks) (k∉ , ds) ((j , v) ∷ s) (inr o)
    rewrite not-listed ks ((j , v) ∷ s) k o k∉ = entries-find ks ds ((j , v) ∷ s) o

  ----------------------------------------------------------------------
  -- With a complete enumeration

  module _ (e : Enumeration K) where
    open Enumeration e

    normal : Bindings K V → Bindings K V
    normal s = entries keys (find _≟_ s)

    IsNormal : Bindings K V → Set
    IsNormal = InOrder keys

    normal-is-normal : ∀ s → IsNormal (normal s)
    normal-is-normal s = entries-in-order keys (find _≟_ s)

    -- Table to list to table: equal at every key.
    table-round-trip : (t : Table K V) (k : K) → find _≟_ (entries keys t) k ≡ t k
    table-round-trip t k = find-entries keys t k (covers k)

    -- List to table to list: the same lookups for every list, the same list on
    -- the invariant.
    normal-agrees : ∀ s → Agree (lists _≟_ V) (lists _≟_ V) (normal s) s
    normal-agrees s = table-round-trip (find _≟_ s)

    normal-fixes : ∀ s → IsNormal s → normal s ≡ s
    normal-fixes = entries-find keys distinct

    normal-idempotent : ∀ s → normal (normal s) ≡ normal s
    normal-idempotent s = normal-fixes (normal s) (normal-is-normal s)

    normal-cong : ∀ s s' → Agree (lists _≟_ V) (lists _≟_ V) s s' → normal s ≡ normal s'
    normal-cong s s' a = entries-cong keys (λ k _ → a k)

    normal-unique : ∀ s s' → IsNormal s → IsNormal s' → Agree (lists _≟_ V) (lists _≟_ V) s s' → s ≡ s'
    normal-unique s s' n n' a = sym (normal-fixes s n) then normal-cong s s' a then normal-fixes s' n'

    -- The store that keeps the invariant after each update
    normals-lawful : Lawful (normals _≟_ keys V)
    normals-lawful = record
      { empties = λ _ → refl
      ; same    = λ k v s → normal-agrees ((k , v) ∷ s) k then pick-yes (k ≟ k) refl
      ; others  = λ k v s j k≢j → normal-agrees ((k , v) ∷ s) j then pick-no (k ≟ j) k≢j
      }

  -- Another enumeration gives another list, with the same lookups.
  other-order-agrees : (e e' : Enumeration K) (s : Bindings K V)
                     → Agree (lists _≟_ V) (lists _≟_ V) (normal e s) (normal e' s)
  other-order-agrees e e' s k = normal-agrees e s k then sym (normal-agrees e' s k)

  -- Rows are normal forms too: equal cells, equal rows. No extensionality of
  -- functions is involved.
  rows-equal : (ks : List K) → Distinct ks → (r r' : Row V ks) → ((k : K) → k ∈ ks → cell _≟_ ks r k ≡ cell _≟_ ks r' k) → r ≡ r'
  rows-equal []       _         tt      tt        a = refl
  rows-equal (k ∷ ks) (k∉ , ds) (m , r) (m' , r') a
    with sym (pick-yes (k ≟ k) refl) then a k (inl refl) then pick-yes (k ≟ k) refl
       | rows-equal ks ds r r' (λ j j∈ → sym (pick-no (k ≟ j) λ { refl → k∉ j∈ }) then a j (inr j∈) then pick-no (k ≟ j) λ { refl → k∉ j∈ })
  ... | refl | refl = refl
