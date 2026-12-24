{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11C. The compressed trie keeps CA9B's contract, for values of any type, so
-- CA9B's client theorem holds for it, against lists and against CA10D's trie.
module CA11C.Store where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime using (ID; Decisions; decided; sameID)
open import Link.States using (sameID-refl; sameID-true; false≢true)
open import CA9B.Keys using (yes; no; Decides)
open import CA9B.Contract
open import CA9B.Stores using (lists; find)
open import CA9B.Laws using (lists-lawful; pick-yes; pick-no)
open import CA9B.Clients using (Client; run; Agree; from-empty)
open import CA10D.Agreement using (newest)
module Plain where          -- CA10D's trie
  open import CA10D.Trie using (leaf) public
  open import CA10D.Store using (tries; tries-lawful) public
open import CA11C.Compressed
open import CA11C.Agreement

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
-- nothing about the two sides of a choice: that is in CA11C.Agreement.
as-lists : {V A : Set} (c : Client ID V A) → fst (run (tries V) c leaf) ≡ fst (run (lists ids V) c [])
as-lists = from-empty _ _ ids tries-lawful (lists-lawful ids)

as-plain : {V A : Set} (c : Client ID V A) → fst (run (tries V) c leaf) ≡ fst (run (Plain.tries V) c Plain.leaf)
as-plain = from-empty _ _ ids tries-lawful Plain.tries-lawful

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
