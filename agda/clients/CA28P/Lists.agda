{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28P, about any lists without repeats: the union and the intersection are together as
-- long as the two lists. CA27F has this for the tuples of two blocks. Here the first list may
-- already be a union, which no block shows.
module CA28P.Lists where

open import Kics.Base
open import Kics.Bag using (Dec ; yes ; no ; Discrete ; unique ; sym ; trans ; cong ; subst)
open import CA13H.Language using (_⇔_)
open import CA15C.Finite using (Once ; size ; size-same ; inl≢inr ; inr-same)

module _ {A : Set} (d : Discrete A) where

  -- The list has exactly the elements with `P`, each once.
  Listing : (A → Set) → List A → Set
  Listing P xs = Once xs × ((a : A) → a ∈ xs ⇔ P a)

  private
    member? : (a : A) (xs : List A) → (a ∈ xs) ⊎ (a ∈ xs → ⊥)
    member? a []       = inr λ ()
    member? a (x ∷ xs) = by (d x a) (member? a xs)
      where
      by : Dec (x ≡ a) → (a ∈ xs) ⊎ (a ∈ xs → ⊥) → (a ∈ (x ∷ xs)) ⊎ (a ∈ (x ∷ xs) → ⊥)
      by (yes e) _       = inl (inl e)
      by (no _)  (inl m) = inl (inr m)
      by (no n)  (inr o) = inr λ { (inl e) → n e ; (inr m) → o m }

    more : (x : A) (xs : List A) → (x ∈ xs → ⊥) → Once xs → Once (x ∷ xs)
    more x xs n o a (inl p) (inl q) = cong inl (unique d p q)
    more x xs n o a (inl p) (inr m) = ⊥-elim (n (subst (_∈ xs) (sym p) m))
    more x xs n o a (inr m) (inl p) = ⊥-elim (n (subst (_∈ xs) (sym p) m))
    more x xs n o a (inr m) (inr k) = cong inr (o a m k)

    plus-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
    plus-suc zero    n = refl
    plus-suc (suc m) n = cong suc (plus-suc m n)

    -- The first list goes on growing by what is new, and what isn't new is put aside.
    record Merged (xs ys : List A) : Set where
      field
        either both  : List A
        either-lists : Listing (λ a → (a ∈ xs) ⊎ (a ∈ ys)) either
        both-lists   : Listing (λ a → (a ∈ xs) × (a ∈ ys)) both
        in-all       : size either + size both ≡ size xs + size ys
    open Merged

    plus-zero : (n : Nat) → n + 0 ≡ n
    plus-zero zero    = refl
    plus-zero (suc n) = cong suc (plus-zero n)

    merged : (xs ys : List A) → Once xs → Once ys → Merged xs ys
    merged xs []       o u = record
      { either = xs ; both = [] ; either-lists = o , (λ a → inl , λ { (inl m) → m ; (inr ()) })
      ; both-lists = (λ a ()) , (λ a → (λ ()) , λ { (_ , ()) }) ; in-all = refl }
    merged xs (y ∷ ys) o u = by (member? y xs)
      where
      p = merged xs ys o (λ a k l → inr-same (u a (inr k) (inr l)))
      E = either-lists p
      B = both-lists p
      fresh : y ∈ ys → ⊥
      fresh m = inl≢inr (u y (inl refl) (inr m))
      by : (y ∈ xs) ⊎ (y ∈ xs → ⊥) → Merged xs (y ∷ ys)
      by (inl i) = record
        { either = either p ; both = y ∷ both p
        ; either-lists = fst E , λ a → (λ m → wider (fst (snd E a) m)) , λ { (inl k) → snd (snd E a) (inl k) ; (inr (inl e)) → snd (snd E a) (inl (subst (_∈ xs) e i)) ; (inr (inr l)) → snd (snd E a) (inr l) }
        ; both-lists = more y (both p) (λ m → fresh (snd (fst (snd B y) m))) (fst B)
                     , λ a → (λ { (inl e) → subst (_∈ xs) e i , inl e ; (inr m) → let k , l = fst (snd B a) m in k , inr l }) , λ { (k , inl e) → inl e ; (k , inr l) → inr (snd (snd B a) (k , l)) }
        ; in-all = trans (plus-suc (size (either p)) (size (both p))) (trans (cong suc (in-all p)) (sym (plus-suc (size xs) (size ys)))) }
        where
        wider : {a : A} → (a ∈ xs) ⊎ (a ∈ ys) → (a ∈ xs) ⊎ (a ∈ (y ∷ ys))
        wider (inl k) = inl k
        wider (inr l) = inr (inr l)
      by (inr n) = record
        { either = y ∷ either p ; both = both p
        ; either-lists = more y (either p) (λ m → old (fst (snd E y) m)) (fst E)
                       , λ a → (λ { (inl e) → inr (inl e) ; (inr m) → wider (fst (snd E a) m) }) , λ { (inl k) → inr (snd (snd E a) (inl k)) ; (inr (inl e)) → inl e ; (inr (inr l)) → inr (snd (snd E a) (inr l)) }
        ; both-lists = fst B , λ a → (λ m → let k , l = fst (snd B a) m in k , inr l) , λ { (k , inl e) → ⊥-elim (n (subst (_∈ xs) (sym e) k)) ; (k , inr l) → snd (snd B a) (k , l) }
        ; in-all = trans (cong suc (in-all p)) (sym (plus-suc (size xs) (size ys))) }
        where
        old : (y ∈ xs) ⊎ (y ∈ ys) → ⊥
        old (inl k) = n k
        old (inr l) = fresh l
        wider : {a : A} → (a ∈ xs) ⊎ (a ∈ ys) → (a ∈ xs) ⊎ (a ∈ (y ∷ ys))
        wider (inl k) = inl k
        wider (inr l) = inr (inr l)

  -- Two listings of the same elements are equally long.
  as-long : {P Q : A → Set} (xs ys : List A) → Listing P xs → Listing Q ys → ((a : A) → P a ⇔ Q a) → size xs ≡ size ys
  as-long xs ys (o , h) (u , k) e = size-same xs ys o u (λ a m → snd (k a) (fst (e a) (fst (h a) m))) λ a m → snd (h a) (snd (e a) (fst (k a) m))

  either-and-both : {P Q : A → Set} (xs ys us ms : List A) → Listing P xs → Listing Q ys → Listing (λ a → P a ⊎ Q a) us → Listing (λ a → P a × Q a) ms
                  → size us + size ms ≡ size xs + size ys
  either-and-both {P} {Q} xs ys us ms (o , h) (u , k) U M = trans (sums (as-long us (either p) U (either-lists p) one) (as-long ms (both p) M (both-lists p) two)) (in-all p)
    where
    p = merged xs ys o u
    sums : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → a + b ≡ a′ + b′
    sums refl refl = refl
    one : (a : A) → (P a ⊎ Q a) ⇔ ((a ∈ xs) ⊎ (a ∈ ys))
    one a = (λ { (inl m) → inl (snd (h a) m) ; (inr m) → inr (snd (k a) m) }) , λ { (inl m) → inl (fst (h a) m) ; (inr m) → inr (fst (k a) m) }
    two : (a : A) → (P a × Q a) ⇔ ((a ∈ xs) × (a ∈ ys))
    two a = (λ (m , n) → snd (h a) m , snd (k a) n) , λ (m , n) → fst (h a) m , fst (k a) n

  -- There is always such a list of the union.
  united : {P Q : A → Set} (xs ys : List A) → Listing P xs → Listing Q ys → Σ (List A) (Listing (λ a → P a ⊎ Q a))
  united xs ys (o , h) (u , k) = either p , fst (either-lists p) , λ a →
      (λ m → to (fst (snd (either-lists p) a) m)) , λ { (inl m) → snd (snd (either-lists p) a) (inl (snd (h a) m)) ; (inr m) → snd (snd (either-lists p) a) (inr (snd (k a) m)) }
    where
    p = merged xs ys o u
    to : {a : A} → (a ∈ xs) ⊎ (a ∈ ys) → _
    to (inl m) = inl (fst (h _) m)
    to (inr m) = inr (fst (k _) m)
