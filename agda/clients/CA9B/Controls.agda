{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA9B. The four controls of the brief, and that none of the three laws can
-- be left out.
module CA9B.Controls where

open import Kics.Base
open import CA9B.Keys
open import CA9B.Contract
open import CA9B.Stores
open import CA9B.Laws
open import CA9B.Clients
open import CA9B.Normal
open import CA9B.Enumerations using (length)

L : Store Key Nat
L = lists _≟_ Nat

_≈_ : Bindings Key Nat → Bindings Key Nat → Set
_≈_ = Agree L L

------------------------------------------------------------------------
-- 1. Permutations. Neighbours with different keys may change places, whatever
-- else is in the list. If all keys are distinct, any two may.

data Permuted {K V : Set} (Apart : K → K → Set) : Bindings K V → Bindings K V → Set where
  nil   : Permuted Apart [] []
  keep  : ∀ {b s s'} → Permuted Apart s s' → Permuted Apart (b ∷ s) (b ∷ s')
  swap  : ∀ {j k v w s} → Apart j k → Permuted Apart ((j , v) ∷ (k , w) ∷ s) ((k , w) ∷ (j , v) ∷ s)
  trans : ∀ {s s' s''} → Permuted Apart s s' → Permuted Apart s' s'' → Permuted Apart s s''

module _ {K V : Set} (_≟_ : Decides K) where

  permuted-agrees : {s s' : Bindings K V} → Permuted (λ j k → j ≡ k → ⊥) s s' → Agree (lists _≟_ V) (lists _≟_ V) s s'
  permuted-agrees nil              i = refl
  permuted-agrees (keep {j , _} p) i with j ≟ i
  ... | yes _ = refl
  ... | no _  = permuted-agrees p i
  permuted-agrees (swap {j} {k} j≢k) i with j ≟ i | k ≟ i
  ... | yes refl | yes refl = ⊥-elim (j≢k refl)
  ... | yes _    | no _     = refl
  ... | no _     | yes _    = refl
  ... | no _     | no _     = refl
  permuted-agrees (trans p q)      i = permuted-agrees p i then permuted-agrees q i

keysOf : {K V : Set} → Bindings K V → List K
keysOf []            = []
keysOf ((k , _) ∷ s) = k ∷ keysOf s

Any : {K : Set} → K → K → Set
Any _ _ = ⊤

module _ {K V : Set} where

  same-keys : {s s' : Bindings K V} → Permuted Any s s' → (k : K) → k ∈ keysOf s' → k ∈ keysOf s
  same-keys nil         k m             = m
  same-keys (keep p)    k (inl q)       = inl q
  same-keys (keep p)    k (inr m)       = inr (same-keys p k m)
  same-keys (swap _)    k (inl q)       = inr (inl q)
  same-keys (swap _)    k (inr (inl q)) = inl q
  same-keys (swap _)    k (inr (inr m)) = inr (inr m)
  same-keys (trans p q) k m             = same-keys p k (same-keys q k m)

  still-distinct : {s s' : Bindings K V} → Permuted Any s s' → Distinct (keysOf s) → Distinct (keysOf s')
  still-distinct nil         d              = d
  still-distinct (keep p)    (k∉ , d)       = (λ m → k∉ (same-keys p _ m)) , still-distinct p d
  still-distinct (swap _)    (j∉ , k∉ , d)  = (λ { (inl refl) → j∉ (inl refl) ; (inr m) → k∉ m }) , (λ m → j∉ (inr m)) , d
  still-distinct (trans p q) d              = still-distinct q (still-distinct p d)

  apart : {s s' : Bindings K V} → Distinct (keysOf s) → Permuted Any s s' → Permuted (λ j k → j ≡ k → ⊥) s s'
  apart d        nil         = nil
  apart (_ , d)  (keep p)    = keep (apart d p)
  apart (j∉ , _) (swap _)    = swap λ { refl → j∉ (inl refl) }
  apart d        (trans p q) = trans (apart d p) (apart (still-distinct p d) q)

  distinct-permuted : (_≟_ : Decides K) {s s' : Bindings K V} → Distinct (keysOf s) → Permuted Any s s'
                    → Agree (lists _≟_ V) (lists _≟_ V) s s'
  distinct-permuted _≟_ d p = permuted-agrees _≟_ (apart d p)

-- Two bindings of one key are a permutation of each other, and disagree.
duplicates-permuted : Permuted Any ((x , 1) ∷ (x , 7) ∷ []) ((x , 7) ∷ (x , 1) ∷ [])
duplicates-permuted = swap tt

duplicates-differ : ((x , 1) ∷ (x , 7) ∷ []) ≈ ((x , 7) ∷ (x , 1) ∷ []) → ⊥
duplicates-differ a with a x
... | ()

------------------------------------------------------------------------
-- 2. A hidden binding

bare hidden : Bindings Key Nat
bare   = (x , 1) ∷ []
hidden = (x , 1) ∷ (x , 7) ∷ []

hidden-agrees : bare ≈ hidden
hidden-agrees x = refl
hidden-agrees y = refl

-- So no client separates them.
hidden-from-clients : {A : Set} (c : Client Key Nat A) → fst (run L c bare) ≡ fst (run L c hidden)
hidden-from-clients c = fst (same-run L L _≟_ (lists-lawful _≟_) (lists-lawful _≟_) c bare hidden hidden-agrees)

-- Decoding to a table forgets the difference. So no map back, however it is
-- defined, is a raw inverse, provided it treats equal lookups equally.
NoRawInverse : (Table Key Nat → Bindings Key Nat) → Set
NoRawInverse encode = ((t u : Table Key Nat) → ((k : Key) → t k ≡ u k) → encode t ≡ encode u)
                    → ((s : Bindings Key Nat) → encode (find _≟_ s) ≡ s) → ⊥

no-raw-inverse : (encode : Table Key Nat → Bindings Key Nat) → NoRawInverse encode
no-raw-inverse encode respects back
  with sym (back bare) then respects (find _≟_ bare) (find _≟_ hidden) hidden-agrees then back hidden
... | ()

-- What holds instead, for the encoding by entries
observed-inverse : (s : Bindings Key Nat) → normal _≟_ x-first s ≈ s
observed-inverse = normal-agrees _≟_ x-first

------------------------------------------------------------------------
-- 3. Appending behind an old binding

module _ {K V : Set} (_≟_ : Decides K) where

  appending-others : (k : K) (v : V) (s : Bindings K V) (j : K) → (k ≡ j → ⊥) → find _≟_ (s ++ (k , v) ∷ []) j ≡ find _≟_ s j
  appending-others k v []            j k≢j = pick-no (k ≟ j) k≢j
  appending-others k v ((i , _) ∷ s) j k≢j with i ≟ j
  ... | yes _ = refl
  ... | no _  = appending-others k v s j k≢j

  -- On a key without a binding the fault doesn't show.
  appending-new : (k : K) (v : V) (s : Bindings K V) → find _≟_ s k ≡ nothing → find _≟_ (s ++ (k , v) ∷ []) k ≡ just v
  appending-new k v []            _    = pick-yes (k ≟ k) refl
  appending-new k v ((i , _) ∷ s) none with i ≟ k
  appending-new k v ((i , _) ∷ s) ()   | yes _
  ... | no _ = appending-new k v s none

rewrites : Client Key Nat (Maybe Nat)
rewrites = put x 1 (put x 2 (ask x done))

working-sees-new : fst (run L rewrites []) ≡ just 2
working-sees-new = refl

appending-sees-old : fst (run (appending _≟_ Nat) rewrites []) ≡ just 1
appending-sees-old = refl

SameLaw : Store Key Nat → Set
SameLaw S = ∀ k v s → Store.lookup S (Store.update S k v s) k ≡ just v

working-same : SameLaw L
working-same = Lawful.same (lists-lawful _≟_)

appending-breaks-same : SameLaw (appending _≟_ Nat) → ⊥
appending-breaks-same law with law x 2 ((x , 1) ∷ [])
... | ()

------------------------------------------------------------------------
-- No law can be left out: each store below keeps two of them, and a client tells
-- it from the lists. The third such store is `appending`.

-- Without `empties`: a store that starts with a binding.
primed : Store Key Nat
primed = record L { empty = bare }

primed-keeps : SameLaw primed × (∀ k v s j → (k ≡ j → ⊥) → Store.lookup primed (Store.update primed k v s) j ≡ Store.lookup primed s j)
primed-keeps = Lawful.same (lists-lawful _≟_) , Lawful.others (lists-lawful _≟_)

primed-differs : fst (run primed (ask x done) bare) ≡ fst (run L (ask x done) []) → ⊥
primed-differs ()

-- Without `others`: an update that drops every other binding.
wiping : Store Key Nat
wiping = record L { update = λ k v _ → (k , v) ∷ [] }

wiping-keeps : ((k : Key) → Store.lookup wiping [] k ≡ nothing) × SameLaw wiping
wiping-keeps = (λ _ → refl) , λ k v _ → pick-yes (k ≟ k) refl

two-writes : Client Key Nat (Maybe Nat)
two-writes = put x 1 (put y 2 (ask x done))

wiping-differs : fst (run wiping two-writes []) ≡ fst (run L two-writes []) → ⊥
wiping-differs ()

-- Without `same`: `appending`, by `rewrites`.
appending-keeps : ((k : Key) → Store.lookup (appending _≟_ Nat) [] k ≡ nothing)
                × ((k : Key) (v : Nat) (s : Bindings Key Nat) (j : Key) → (k ≡ j → ⊥) → find _≟_ (s ++ (k , v) ∷ []) j ≡ find _≟_ s j)
appending-keeps = (λ _ → refl) , appending-others _≟_

appending-differs : fst (run (appending _≟_ Nat) rewrites []) ≡ fst (run L rewrites []) → ⊥
appending-differs ()

------------------------------------------------------------------------
-- 4. One more observation. `bare` and `hidden` agree, and each extension of the
-- interface tells them apart.

Respects : {A : Set} → (Bindings Key Nat → A) → Set
Respects f = ∀ s s' → s ≈ s' → f s ≡ f s'

length-breaks : Respects length → ⊥
length-breaks r with r bare hidden hidden-agrees
... | ()

-- The number of keys that are present is no such extension.
size-respects : Respects (λ s → length (normal _≟_ x-first s))
size-respects s s' a rewrite normal-cong _≟_ x-first s s' a = refl

-- Remove the first binding of a key.
pop : {K V : Set} → Decides K → K → Bindings K V → Bindings K V
pop _≟_ k []            = []
pop _≟_ k ((j , v) ∷ s) = pick (j ≟ k) s ((j , v) ∷ pop _≟_ k s)

pop-breaks : (∀ s s' → s ≈ s' → pop _≟_ x s ≈ pop _≟_ x s') → ⊥
pop-breaks r with r bare hidden hidden-agrees x
... | ()
