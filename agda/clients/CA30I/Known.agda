{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30I, the index of what is decided. It is made once for the caller's decisions, and each
-- side of a split adds one name to the index of its parent. Its type says which decisions it is
-- about, so the index of one side can't be used on the other. A block gives it CA27D's kind of
-- values and asks for its own names in one pass, which makes the conditions and the price together.
module CA30I.Known where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime using (ID ; Decisions ; mapMaybe)
open import CA11C.Compressed using (Trie ; leaf ; node ; at ; put)
open import CA14C.Program using (Keys ; Guards ; Term ; Var ; bit)
open import CA27D.Index using (Index ; learn ; tell)

private variable
  A B : Set
  δ : Decisions

------------------------------------------------------------------------
-- 1. The index of a history

-- The newest decision for a name counts, so it goes in last.
known : Decisions → Trie Bool
known []            = leaf
known ((i , b) ∷ δ) = put i b (known δ)

-- An index together with the evidence that it is the one of these decisions
record Kept (δ : Decisions) : Set where
  constructor kept
  field
    trie  : Trie Bool
    right : trie ≡ known δ
open Kept public

start : (δ : Decisions) → Kept δ
start δ = kept (known δ) refl

extend : Kept δ → (i : ID) (b : Bool) → Kept ((i , b) ∷ δ)
extend (kept T e) i b = kept (put i b T) (cong (put i b) e)

------------------------------------------------------------------------
-- 2. One block

-- The same trie with other values. A lazy program makes only the nodes that a question passes.
retyped : (A → B) → Trie A → Trie B
retyped f leaf           = leaf
retyped f (node w m l r) = node w (mapMaybe f m) (retyped f l) (retyped f r)

in-block : {m : Nat} → Kept δ → Index m
in-block K = retyped bit (trie K)

-- CA27D's pass, which also counts the names that it writes
counted : {m : Nat} → Maybe (Term m) → Nat → Nat
counted (just _) k = k
counted nothing  k = suc k

joined : {m : Nat} → Maybe (Term m) → Var m → Guards m × Nat → Guards m × Nat
joined r x gk = tell r x (fst gk) , counted r (snd gk)

pass⁺  : {m : Nat} (n : Nat) → (Var n → Var m) → Index m → Keys n → Guards m × Nat
pass⁺C : {m : Nat} → Maybe (Term m) → (n : Nat) → (Var (suc n) → Var m) → Index m → ID → Keys n → Guards m × Nat
pass⁺ zero    to T _        = [] , 0
pass⁺ (suc n) to T (i , is) = pass⁺C (at T i) n to T i is
pass⁺C r n to T i is = joined r (to (inl tt)) (pass⁺ n (λ x → to (inr x)) (learn r i (to (inl tt)) T) is)

-- The conditions, and the price of the draws
told-and-priced : (n : Nat) → Kept δ → Keys n → Guards n × Nat
told-and-priced n K ks = pass⁺ n (λ x → x) (in-block K) ks
