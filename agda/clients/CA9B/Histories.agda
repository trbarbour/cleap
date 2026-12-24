{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA9B. What an interface with `pop` or a length must observe instead of
-- lookup: for `pop` all values of each key, in order; for the length a number.
module CA9B.Histories where

open import Kics.Base
open import CA9B.Keys
open import CA9B.Stores
open import CA9B.Laws
open import CA9B.Clients using (sym; _then_)
open import CA9B.Enumerations using (length)
open import CA9B.Controls using (pop; bare; hidden)

head : {A : Set} → List A → Maybe A
head []      = nothing
head (v ∷ _) = just v

tail : {A : Set} → List A → List A
tail []       = []
tail (_ ∷ vs) = vs

module _ {K V : Set} (_≟_ : Decides K) where

  history : Bindings K V → K → List V
  history []            k = []
  history ((j , v) ∷ s) k = pick (j ≟ k) (v ∷ history s k) (history s k)

  lookup-is-head : (s : Bindings K V) (k : K) → find _≟_ s k ≡ head (history s k)
  lookup-is-head []            k = refl
  lookup-is-head ((j , v) ∷ s) k with j ≟ k
  ... | yes _ = refl
  ... | no _  = lookup-is-head s k

  pop-is-tail : (k : K) (s : Bindings K V) → history (pop _≟_ k s) k ≡ tail (history s k)
  pop-is-tail k []            = refl
  pop-is-tail k ((j , v) ∷ s) with j ≟ k in eq
  ... | yes _ = refl
  ... | no _ rewrite eq = pop-is-tail k s

  pop-elsewhere : (k i : K) (s : Bindings K V) → (k ≡ i → ⊥) → history (pop _≟_ k s) i ≡ history s i
  pop-elsewhere k i []            k≢i = refl
  pop-elsewhere k i ((j , v) ∷ s) k≢i with j ≟ k
  ... | yes refl = sym (pick-no (j ≟ i) k≢i)
  ... | no _ with j ≟ i
  ...   | yes _ rewrite pop-elsewhere k i s k≢i = refl
  ...   | no _  = pop-elsewhere k i s k≢i

  -- Agreement of histories is finer than agreement of lookups, and all three
  -- operations respect it.
  SameHistory : Bindings K V → Bindings K V → Set
  SameHistory s s' = (k : K) → history s k ≡ history s' k

  history-lookup : ∀ s s' → SameHistory s s' → (k : K) → find _≟_ s k ≡ find _≟_ s' k
  history-lookup s s' h k rewrite lookup-is-head s k | lookup-is-head s' k | h k = refl

  history-update : ∀ k v s s' → SameHistory s s' → SameHistory ((k , v) ∷ s) ((k , v) ∷ s')
  history-update k v s s' h i rewrite h i = refl

  history-pop : ∀ k s s' → SameHistory s s' → SameHistory (pop _≟_ k s) (pop _≟_ k s')
  history-pop k s s' h i with k ≟ i
  ... | yes refl rewrite pop-is-tail k s | pop-is-tail k s' | h k = refl
  ... | no k≢i   rewrite pop-elsewhere k i s k≢i | pop-elsewhere k i s' k≢i = h i

-- For the length, lookup agreement and equal lengths together are respected by
-- `update`: it adds one binding each time.
length-update : {K V : Set} (k : K) (v : V) (s s' : Bindings K V) → length s ≡ length s' → length ((k , v) ∷ s) ≡ length ((k , v) ∷ s')
length-update k v s s' p rewrite p = refl

-- The two states that lookup confuses have different histories.
histories-differ : SameHistory _≟_ bare hidden → ⊥
histories-differ h with h x
... | ()
