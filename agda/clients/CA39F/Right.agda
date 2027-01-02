{-# OPTIONS --safe --cubical-compatible #-}

module CA39F.Right where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; subst ; cong)
open import CA13H.Language using (Var ; Val ; look)
open import CA27F.Exact using (Shows)
open import CA27F.Union using (Block)
open import CA29D.Forest using (Family ; at)
open import CA32E.Apart using (Marks ; Fit ; Fits ; marks ; marks-fit)
open import CA39F.Select

private variable
  j n : Nat

unpack : {A : Set} {x y : A} → just x ≡ just y → x ≡ y
unpack {A} {x} = cong get
  where
  get : Maybe A → A
  get nothing = x
  get (just a) = a

coordinate : (i : Var j) (ms : Marks j) (v : Val j) → Fit ms v → Fits (at ms i) (look j v i)
coordinate {suc j} (inl _) (ms , m) (v , b) (p , q) = q
coordinate {suc j} (inr i) (ms , m) (v , b) (p , q) = coordinate i ms v p

module _ {j : Nat} (i : Var j) where
  Has : Block j → Bool → Set
  Has x b = (v : Val j) → Shows x v → look j v i ≡ b

  fixed : (x : Item j) (b : Bool) → at (bits x) i ≡ just b → Has (source x) b
  fixed (item x _ refl) b e v p = subst (λ m → Fits m (look j v i)) e (coordinate i (CA32E.Apart.marks x) v (marks-fit x v p))

  -- Exactly one constructor per occurrence, in original order on each side.
  data Partition : List (Item j) → Sides j → Set where
    empty : Partition [] ([] , [])
    left : {x : Item j} {xs : List (Item j)} {l r : List (Block j)} →
           Has (source x) false → Partition xs (l , r) → Partition (x ∷ xs) ((source x ∷ l) , r)
    right : {x : Item j} {xs : List (Item j)} {l r : List (Block j)} →
            Has (source x) true → Partition xs (l , r) → Partition (x ∷ xs) (l , source x ∷ r)

  divided : (xs : List (Item j)) (s : Sides j) → divide i xs ≡ just s → Partition xs s
  divided [] s h = subst (Partition []) (unpack h) empty
  divided (x ∷ xs) s h with at (bits x) i in e | divide i xs in p
  divided (x ∷ xs) s () | nothing | _
  divided (x ∷ xs) s () | just _ | nothing
  divided (x ∷ xs) s h | just false | just (l , r) =
    subst (Partition (x ∷ xs)) (unpack h) (left (fixed x false e) (divided xs (l , r) p))
  divided (x ∷ xs) s h | just true | just (l , r) =
    subst (Partition (x ∷ xs)) (unpack h) (right (fixed x true e) (divided xs (l , r) p))

  all-have : {xs : List (Item j)} {s : Sides j} → Partition xs s →
             ((x : Block j) → x ∈ fst s → Has x false) × ((y : Block j) → y ∈ snd s → Has y true)
  all-have empty = (λ x ()) , (λ y ())
  all-have (left h p) = (λ { _ (inl refl) → h ; x (inr k) → fst (all-have p) x k }) , snd (all-have p)
  all-have (right h p) = fst (all-have p) , (λ { _ (inl refl) → h ; y (inr k) → snd (all-have p) y k })

  apart : {xs : List (Item j)} {l r : List (Block j)} → Partition xs (l , r) →
          (x y : Block j) → x ∈ l → y ∈ r → (v : Val j) → Shows x v → Shows y v → ⊥
  apart p x y a b v u w = impossible (trans (sym (fst (all-have p) x a v u)) (snd (all-have p) y b v w))
    where
    impossible : false ≡ true → ⊥
    impossible ()

chosen : (is′ : List (Var j)) (xs : List (Item j)) (i : Var j) (s : Sides j) →
         find is′ xs ≡ just (i , s) → Partition i xs s
chosen [] xs i s ()
chosen (k ∷ ks) xs i s h with divide k xs in e
... | nothing = chosen ks xs i s h
... | just ([] , r) = chosen ks xs i s h
... | just (x ∷ l , []) = chosen ks xs i s h
chosen (k ∷ ks) xs i s h | just (x ∷ l , y ∷ r) =
  subst (λ z → Partition (fst z) xs (snd z)) (unpack h) (divided k xs _ e)

selected : (as : Family (Block j) n) (i : Var j) (s : Sides j) →
           select as ≡ just (i , s) → Partition i (prepare as) s
selected {j} as = chosen (positions j) (prepare as)

module _ {j : Nat} (i : Var j) where
  classified : {xs : List (Item j)} {s : Sides j} → Partition i xs s →
               (a : Item j) → a ∈ xs → Has i (source a) false ⊎ Has i (source a) true
  classified empty a ()
  classified (left h p) _ (inl refl) = inl h
  classified (right h p) _ (inl refl) = inr h
  classified (left h p) a (inr k) = classified p a k
  classified (right h p) a (inr k) = classified p a k

  -- A candidate fails even when the two witnesses use different hidden names.
  spans : (xs : List (Item j)) (a : Item j) → a ∈ xs →
          (u v : Val j) → Shows (source a) u → Shows (source a) v →
          look j u i ≡ false → look j v i ≡ true → divide i xs ≡ nothing
  spans xs a member u v p q lo hi with divide i xs in e
  ... | nothing = refl
  ... | just s = ⊥-elim (bad (classified (divided i xs s e) a member))
    where
    no : false ≡ true → ⊥
    no ()
    bad : Has i (source a) false ⊎ Has i (source a) true → ⊥
    bad (inl h) = no (trans (sym (h v q)) hi)
    bad (inr h) = no (trans (sym lo) (h u p))
