{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10D. The trie keeps CA9B's contract, for values of any type, so CA9B's
-- client theorem holds for it. Then the argument of `JointStores`
-- (doc/REVIEW-CA8-CAF1.md, appendix), checked here with the trie.
module CA10D.Store where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime using (ID; Decisions; decided; sameID)
open import Link.States using (sameID-refl; sameID-true; false≢true)
open import CA9B.Keys using (yes; no; Decides)
open import CA9B.Contract
open import CA9B.Stores using (lists; find; appending)
open import CA9B.Laws using (lists-lawful; pick-yes; pick-no)
open import CA9B.Clients using (Client; run; Agree; same-run; from-empty)
open import CA10D.Trie
open import CA10D.Agreement

tries : (V : Set) → Store ID V
tries V = record { State = Trie V ; empty = leaf ; lookup = at ; update = put }

other-key : (k j : ID) → (k ≡ j → ⊥) → sameID j k ≡ false
other-key k j k≢j with sameID j k in e
... | true  = ⊥-elim (k≢j (sym (sameID-true j k e)))
... | false = refl

tries-lawful : {V : Set} → Lawful (tries V)
tries-lawful = record
  { empties = λ _ → refl
  ; same    = λ k v t → trans (at-put k v t k) (cong (λ b → newest b v (at t k)) (sameID-refl k))
  ; others  = λ k v t j k≢j → trans (at-put k v t j) (cong (λ b → newest b v (at t j)) (other-key k j k≢j))
  }

ids : Decides ID
ids i j with sameID i j in e
... | true  = yes (sameID-true i j e)
... | false = no λ { refl → false≢true (trans (sym e) (sameID-refl i)) }

-- CA9B's result, for every sequential client. It has one state at a time, so it says
-- nothing about the two sides of a choice: that is in CA10D.Agreement.
as-lists : {V A : Set} (c : Client ID V A) → fst (run (tries V) c leaf) ≡ fst (run (lists ids V) c [])
as-lists = from-empty _ _ ids tries-lawful (lists-lawful ids)

------------------------------------------------------------------------
-- The runtime's decisions are CA9B's lists. `find` compares the keys the other way
-- round.

decisions : Store ID Bool
decisions = lists ids Bool

same-lookup : (δ : Decisions) (i : ID) → find ids δ i ≡ decided i δ
same-lookup [] i = refl
same-lookup ((j , b) ∷ δ) i with sameID i j in e
... | true  = pick-yes (ids j i) (sym (sameID-true i j e))
... | false = trans (pick-no (ids j i) λ { refl → false≢true (trans (sym e) (sameID-refl i)) }) (same-lookup δ i)

-- So the relation of the search is CA9B's relation.
≃→agree : (t : Trie Bool) (δ : Decisions) → t ≃ δ → Agree (tries Bool) decisions t δ
≃→agree t δ s i = trans (s i) (sym (same-lookup δ i))

agree→≃ : (t : Trie Bool) (δ : Decisions) → Agree (tries Bool) decisions t δ → t ≃ δ
agree→≃ t δ a i = trans (a i) (same-lookup δ i)

------------------------------------------------------------------------
-- Unions. The left side counts where both have a value. That is so for any two
-- tries. Only a change of sides needs them to be compatible.

first : {V : Set} → Maybe V → Maybe V → Maybe V
first (just v) _ = just v
first nothing  m = m

union : {V : Set} → Trie V → Trie V → Trie V
union leaf         u               = u
union (node m l r) leaf            = node m l r
union (node m l r) (node m′ l′ r′) = node (first m m′) (union l l′) (union r r′)

first-nothing : {V : Set} (m : Maybe V) → m ≡ first m nothing
first-nothing nothing  = refl
first-nothing (just _) = refl

at-union : {V : Set} (t u : Trie V) (i : ID) → at (union t u) i ≡ first (at t i) (at u i)
at-union leaf         u               i           = refl
at-union (node m l r) leaf            i           = first-nothing (at (node m l r) i)
at-union (node m l r) (node m′ l′ r′) []          = refl
at-union (node m l r) (node m′ l′ r′) (false ∷ i) = at-union l l′ i
at-union (node m l r) (node m′ l′ r′) (true ∷ i)  = at-union r r′ i

-- Equal wherever both have a value.
Fits : {V : Set} → Trie V → Trie V → Set
Fits {V} t u = (i : ID) (v w : V) → at t i ≡ just v → at u i ≡ just w → v ≡ w

first-comm : {V : Set} (m n : Maybe V) → ((v w : V) → m ≡ just v → n ≡ just w → v ≡ w) → first m n ≡ first n m
first-comm nothing  nothing  f = refl
first-comm nothing  (just _) f = refl
first-comm (just _) nothing  f = refl
first-comm (just v) (just w) f = cong just (f v w refl refl)

union-comm : {V : Set} (t u : Trie V) → Fits t u → Agree (tries V) (tries V) (union t u) (union u t)
union-comm t u f i = trans (at-union t u i) (trans (first-comm (at t i) (at u i) (f i)) (sym (at-union u t i)))

-- `JointStores.either-side`, on tries: one sequential client, from either union.
either-side : {V A : Set} (c : Client ID V A) (t u : Trie V) → Fits t u
            → fst (run (tries V) c (union t u)) ≡ fst (run (tries V) c (union u t))
either-side c t u f = fst (same-run _ _ ids tries-lawful tries-lawful c _ _ (union-comm t u f))

-- `JointStores.behind-is-fine`: a decision put behind the others does as well if the
-- others don't contradict it.
behind-is-fine : {V : Set} (i : ID) (v : V) (t : Trie V) → Fits t (put i v leaf)
               → Agree (tries V) (tries V) (union t (put i v leaf)) (put i v t)
behind-is-fine i v t f j =
  trans (union-comm t (put i v leaf) f j) (trans (at-union (put i v leaf) t j) (trans (cong (λ m → first m (at t j)) (at-put i v leaf j)) (trans (by-test (sameID j i)) (sym (at-put i v t j)))))
  where
  by-test : (b : Bool) → first (newest b v nothing) (at t j) ≡ newest b v (at t j)
  by-test true  = refl
  by-test false = refl
