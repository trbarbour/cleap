{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29C, what CA19B's `told` looks through. There a meaning of the keys is a function that is
-- made from others: a question goes from the newest meaning to the older ones and stops at its key.
-- Here the same meanings stand in a list, and the conditions made with the list are `told`'s. So the
-- names that a question passes can be counted.
module CA29C.Told where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime using (ID ; Decisions ; sameID ; decided)
open import CA10D.Agreement using (newest)
open import CA11C.Agreement using (at-put)
open import CA11C.Compressed using (at)
open import CA14C.Program using (Keys ; Guards ; Atom ; Term ; Var ; var ; bit ; _≐_)
open import CA19A.Compile using (Meaning ; _↦_,,_ ; pick ; link ; linkC ; constant)
open import CA19B.Told using (told)
open import CA27D.Index using (Index ; indexed ; pass ; passC ; learn)

private variable
  n : Nat

Entries : Nat → Set
Entries n = List (ID × Term n)

means : Entries n → Meaning n
means []             i = nothing
means ((j , t) ∷ es) = j ↦ t ,, means es

-- The entries before the first position, and after the position `x` with the key `i`
begun : Decisions → Entries n
begun []            = []
begun ((i , b) ∷ δ) = (i , bit b) ∷ begun δ

grown : Maybe (Term n) → ID → Var n → Entries n → Entries n
grown (just (var _)) i x es = es
grown (just (bit _)) i x es = (i , var x) ∷ es
grown nothing        i x es = (i , var x) ∷ es

-- What the position says
said : Maybe (Term n) → Var n → Guards n → Guards n
said (just (var y)) x gs = (var y ≐ var x) ∷ gs
said (just (bit b)) x gs = (var x ≐ bit b) ∷ gs
said nothing        x gs = gs

listed : (n m : Nat) → (Var m → Var n) → Entries n → Keys m → Guards n
listed n zero    to es _        = []
listed n (suc m) to es (i , is) = said (means es i) (to (inl tt)) (listed n m (λ x → to (inr x)) (grown (means es i) i (to (inl tt)) es) is)

------------------------------------------------------------------------
-- These are `told`'s conditions.

private
  link-cong  : (n m : Nat) (to : Var m → Var n) (E F : Meaning n) → ((i : ID) → E i ≡ F i) → (ks : Keys m) → link n m to E ks ≡ link n m to F ks
  linkC-cong : (r : Maybe (Term n)) (m : Nat) (to : Var (suc m) → Var n) (E F : Meaning n) → ((i : ID) → E i ≡ F i) → (i : ID) (is : Keys m) → linkC r m to E i is ≡ linkC r m to F i is
  link-cong n zero    to E F h _        = refl
  link-cong n (suc m) to E F h (i , is) = trans (cong (λ r → linkC r m to E i is) (h i)) (linkC-cong (F i) m to E F h i is)
  linkC-cong nothing        m to E F h i is = link-cong _ m _ _ _ (λ j → cong (pick (sameID j i) _) (h j)) is
  linkC-cong (just (bit b)) m to E F h i is = cong (_ ∷_) (link-cong _ m _ _ _ (λ j → cong (pick (sameID j i) _) (h j)) is)
  linkC-cong (just (var y)) m to E F h i is = cong (_ ∷_) (link-cong _ m _ E F h is)

  begun-right : (δ : Decisions) (i : ID) → constant {n} (decided i δ) ≡ means (begun δ) i
  begun-right []            i = refl
  begun-right ((j , b) ∷ δ) i with sameID i j
  ... | true  = refl
  ... | false = begun-right δ i

  link-listed : (n m : Nat) (to : Var m → Var n) (es : Entries n) (ks : Keys m) → link n m to (means es) ks ≡ listed n m to es ks
  link-listed n zero    to es _        = refl
  link-listed n (suc m) to es (i , is) = by (means es i)
    where
    by : (r : Maybe (Term n)) → linkC r m to (means es) i is ≡ said r (to (inl tt)) (listed n m (λ x → to (inr x)) (grown r i (to (inl tt)) es) is)
    by nothing        = link-listed n m _ ((i , var (to (inl tt))) ∷ es) is
    by (just (bit b)) = cong (_ ∷_) (link-listed n m _ ((i , var (to (inl tt))) ∷ es) is)
    by (just (var y)) = cong (_ ∷_) (link-listed n m _ es is)

told-listed : (n : Nat) (δ : Decisions) (ks : Keys n) → told n δ ks ≡ listed n n (λ x → x) (begun δ) ks
told-listed n δ ks = trans (link-cong n n (λ x → x) _ _ (begun-right δ) ks) (link-listed n n (λ x → x) (begun δ) ks)

------------------------------------------------------------------------
-- Without decisions the index gives the very same conditions, so their variables cost the same.

private
  Variable : Maybe (Term n) → Set
  Variable (just (bit _)) = ⊥
  Variable _              = ⊤

  pass-listed : (m : Nat) (to : Var m → Var n) (T : Index n) (es : Entries n) → ((j : ID) → at T j ≡ means es j) → ((j : ID) → Variable (means es j)) → (ks : Keys m)
              → listed n m to es ks ≡ fst (pass m to T ks)
  pass-listed zero    to T es h v _        = refl
  pass-listed {n} (suc m) to T es h v (i , is) = trans (by (means es i) (v i)) (cong (λ r → fst (passC r m to T i is)) (sym (h i)))
    where
    x = to (inl tt)
    after : (j : ID) → at (learn {n} nothing i x T) j ≡ means ((i , var x) ∷ es) j
    after j = trans (at-put i (var x) T j) (stored (sameID j i))
      where
      stored : (b : Bool) → newest b (var x) (at T j) ≡ pick b (var x) (means es j)
      stored true  = refl
      stored false = h j
    still : (j : ID) → Variable (means ((i , var x) ∷ es) j)
    still j with sameID j i
    ... | true  = tt
    ... | false = v j
    by : (r : Maybe (Term n)) → Variable r → said r x (listed n m (λ y → to (inr y)) (grown r i x es) is) ≡ fst (passC r m to T i is)
    by nothing        _ = pass-listed m _ _ _ after still is
    by (just (var y)) _ = cong (_ ∷_) (pass-listed m _ T es h v is)

same-conditions : (n : Nat) (ks : Keys n) → told n [] ks ≡ indexed n [] ks
same-conditions n ks = trans (told-listed n [] ks) (pass-listed n (λ x → x) _ [] (λ j → refl) (λ j → tt) ks)
