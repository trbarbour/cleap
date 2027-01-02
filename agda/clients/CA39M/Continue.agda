{-# OPTIONS --safe --cubical-compatible #-}

module CA39M.Continue where

open import Kics.Base
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA11F.Machine using (length)
open import CA35M.Traces using (Trace)
open import CA37M.Places
open import CA37M.Runs
open import CA39M.Spare using (stay)
open import CA39M.Window
open import CA38M.Shorter using (one-waits)

yes : Trace → Nat
yes [] = 0
yes (true ∷ bs) = suc (yes bs)
yes (false ∷ bs) = yes bs

Near : List Places → Set
Near ps = Σ Places λ Q → (Q ∈ ps) × ((1 ≤ at-least Q) × (at-least Q ≤ 2))

private
  Short : Places → Trace → Set
  Short P bs = Σ Places λ Q → Run P bs Q × ((1 ≤ at-least Q) × (at-least Q ≤ 2))

  -- A silence can keep the same front place for the next transition.
  follow : (bs : Trace) (ns : List Nat) → fits (yes bs) ns ≡ true → Short (places ns 0) bs
  follow [] (n ∷ []) e = places (n ∷ []) 0 , refl , tt , tt
  follow [] (n ∷ m ∷ []) e = places (n ∷ m ∷ []) 0 , refl , tt , tt
  follow (true ∷ bs) (n ∷ ns) e with follow bs ns e
  ... | Q , r , h = Q , (places ns 0 , inl refl , r) , h
  follow (false ∷ bs) [] e with yes bs
  ... | zero = ⊥-elim (bad e)
    where
    bad : false ≡ true → ⊥
    bad ()
  ... | suc k = ⊥-elim (bad e)
    where
    bad : false ≡ true → ⊥
    bad ()
  follow (false ∷ bs) (n ∷ ns) e with follow bs (n ∷ ns) e
  ... | Q , r , h = Q , (places (n ∷ ns) 0 , stay n ns , r) , h

  pick : (bs : Trace) (ps : List Places) → has (yes bs) ps ≡ true →
         Σ Places λ P → (P ∈ ps) × Short P bs
  pick bs (places ns (suc w) ∷ ps) e with pick bs ps e
  ... | P , i , s = P , inr i , s
  pick bs (places ns 0 ∷ ps) e = by (fits (yes bs) ns) refl e
    where
    by : (b : Bool) → fits (yes bs) ns ≡ b → _||_ b (has (yes bs) ps) ≡ true →
         Σ Places λ P → (P ∈ (places ns 0 ∷ ps)) × Short P bs
    by true f h = places ns 0 , inl refl , follow bs ns f
    by false f h with pick bs ps h
    ... | P , i , s = P , inr i , s

  both : (p q : Bool) → _&&_ p q ≡ true → (p ≡ true) × (q ≡ true)
  both true q e = refl , e
  both false q ()

  split : (a b : Nat) → a ≤ suc b → (a ≡ suc b) ⊎ (a ≤ b)
  split zero b p = inr tt
  split 1 zero p = inl refl
  split (suc a) (suc b) p with split a b p
  ... | inl refl = inl refl
  ... | inr h = inr h

  includes : (i k : Nat) (ps : List Places) → i ≤ k → range k ps ≡ true → has i ps ≡ true
  includes zero zero ps l e = e
  includes i (suc k) ps l e with both (has (suc k) ps) (range k ps) e | split i k l
  ... | top , rest | inl refl = top
  ... | top , rest | inr h = includes i k ps h rest

continue : (d k : Nat) (ps : List Places) (bs : Trace) → d ≤ length bs → yes bs ≤ k →
           window d k ps ≡ true → one-waits ∈ explore ps bs → Near (explore ps bs)
continue zero k [] bs l h e i with only-explored bs [] one-waits i
... | P , () , r
continue zero k ps@(_ ∷ _) bs l h e i with pick bs ps (includes (yes bs) k ps h e)
... | P , j , Q , r , q = Q , explored-if bs ps P Q j r , q
continue (suc d) zero ps (false ∷ bs) l h e i = continue d zero (from-each false ps) bs l h e i
continue (suc d) (suc k) ps (b ∷ bs) l h e i with both (window d (suc k) (from-each false ps)) (window d k (from-each true ps)) e
... | f , t = by b h i
  where
  by : (a : Bool) → yes (a ∷ bs) ≤ suc k → one-waits ∈ explore (from-each a ps) bs → Near (explore (from-each a ps) bs)
  by false u j = continue d (suc k) (from-each false ps) bs l u f j
  by true u j = continue d k (from-each true ps) bs l u t j
