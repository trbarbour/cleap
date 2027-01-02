{-# OPTIONS --safe --cubical-compatible #-}

module CA39M.Spare where

open import Kics.Base
open import Kics.Bag using (cong ; sym ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl ; ≤-suc)
open import CA11F.Machine using (length)
open import CA19J.Runs using (≤-trans ; ≤-both)
open import CA35M.Traces using (Trace)
open import CA37M.Places
open import CA37M.Runs
open import CA38M.Shorter using (one-waits)

Last : Places → Trace → Set
Last P bs = Σ Nat λ n → Run P bs (places (n ∷ []) 0)

-- A step removes at most one place from the current round.
width : Places → Nat
width (places ns _) = length ns

drop-one : (P Q : Places) (b : Bool) → Q ∈ moves P b → width P ≤ suc (width Q)
drop-one (places [] _) Q b i = tt
drop-one (places (_ ∷ ns) w) Q true (inl refl) = ≤-refl (length ns)
drop-one (places (_ ∷ ns) w) Q true (inr ())
drop-one (places (0 ∷ ns) w) Q false (inl refl) = ≤-refl (length ns)
drop-one (places (0 ∷ ns) w) Q false (inr (inl refl)) = ≤-suc (length ns) (length ns) (≤-refl (length ns))
drop-one (places (0 ∷ ns) w) Q false (inr (inr (inl refl))) = ≤-refl (length ns)
drop-one (places (0 ∷ ns) w) Q false (inr (inr (inr ())))
drop-one (places (suc n ∷ ns) w) Q false (inl refl) = ≤-refl (length ns)
drop-one (places (suc n ∷ ns) w) Q false (inr (inl refl)) = ≤-suc (length ns) (length ns) (≤-refl (length ns))
drop-one (places (suc n ∷ ns) w) Q false (inr (inr (inl refl))) =
  ≤-suc (length ns) (suc (length ns)) (≤-suc (length ns) (length ns) (≤-refl (length ns)))
drop-one (places (suc n ∷ ns) w) Q false (inr (inr (inr ())))

enough : (bs : Trace) (P : Places) → Run P bs one-waits → width P ≤ length bs
enough [] P refl = tt
enough (b ∷ bs) P (Q , i , r) = ≤-trans (width P) (suc (width Q)) (suc (length bs)) (drop-one P Q b i) (enough bs Q r)

take : (n : Nat) (ns : List Nat) (b : Bool) → places ns 0 ∈ moves (places (n ∷ ns) 0) b
take n ns true = inl refl
take zero ns false = inl refl
take (suc n) ns false = inl refl

stay : (n : Nat) (ns : List Nat) → places (n ∷ ns) 0 ∈ moves (places (n ∷ ns) 0) false
stay zero ns = inr (inl refl)
stay (suc n) ns = inr (inl refl)

down : Nat → Nat
down zero = 0
down (suc k) = k

drain : (bs : Trace) (n : Nat) (ns : List Nat) → length bs ≡ length ns → Last (places (n ∷ ns) 0) bs
drain [] n [] e = n , refl
drain (b ∷ bs) n (m ∷ ns) e with drain bs m ns (cong down e)
... | z , r = z , places (m ∷ ns) 0 , take n (m ∷ ns) b , r

either : (k d : Nat) → k ≤ d → d ≤ suc k → (k ≡ d) ⊎ (suc k ≡ d)
either zero zero l h = inl refl
either zero 1 l h = inr refl
either (suc k) (suc d) l h with either k d l h
... | inl e = inl (cong suc e)
... | inr e = inr (cong suc e)

-- With at most one extra transition, carry a spare place instead
-- of deferring the choice. Consume the extra silence if it exists.
spare : (bs : Trace) (n : Nat) (ns : List Nat) → Run (places ns 1) bs one-waits →
        length bs ≤ suc (length ns) → Last (places (n ∷ ns) 0) bs
spare [] n [] r h = n , refl
spare (true ∷ bs) n [] (_ , () , _) h
spare (true ∷ bs) n (m ∷ ns) (_ , inr () , _) h
spare (true ∷ bs) n (m ∷ ns) (_ , inl refl , r) h with spare bs m ns r h
... | z , s = z , places (m ∷ ns) 0 , inl refl , s
spare (false ∷ bs) n ns r h with either (length bs) (length ns) h (enough (false ∷ bs) (places ns 1) r)
... | inr e = drain (false ∷ bs) n ns e
... | inl e with drain bs n ns e
...   | z , s = z , places (n ∷ ns) 0 , stay n ns , s
