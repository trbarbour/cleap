{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30D, the theorems for CA27F's blocks, whose names are kept apart when they are joined.
module CA30D.OfBlocks where

open import Kics.Base
open import Kics.Bag using (sym ; trans)
open import Kics.Runtime using (_≤_)
open import CA13H.Language using (Var ; Val ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Exact using (Any ; any-right)
open import CA28P.Three using (triple ; in-any)
open import CA29D.Exact using (listing-as)
open import CA29D.Forest using (Family ; at ; Forest ; module Sums) renaming (module Blocks to Pairs)
open import CA29D.OfBlocks using (Some ; Connected ; union-of)
open import CA30D.Exact using (module General ; Fewer)
open import CA30D.Triples

private variable
  j : Nat

module Limits {j : Nat} = General (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right

open Limits public using (Linked)

-- Each term is one count of CA28P's triple block: the names of all three side by side.
term : {n : Nat} (as : Family (Block j) n) (i : Var n) (b c : Block j) → Blocks.with-edge (just i) as b c ≡ tuples (triple (at as i) b c)
term as i b c = refl

module _ {j n : Nat} (as : Family (Block j) n) (us : List (Val j)) (U : Lists (Some as) us) where
  open Pairs {j}
  open Blocks {j}

  -- For every plan: blocks + triples ≤ union + pairs
  triple-inequality : (P : Plan n) → singles as + triples P as ≤ size us + pairs as
  triple-inequality P = Limits.lower-corrected P as us U

  between-corrected : (P : Plan n) → (at-least as ≤ corrected P as) × (corrected P as ≤ size us)
  between-corrected P = Limits.corrected-between P as us U

  -- Equal just when the earlier blocks that show a tuple of a later one are connected, for each tuple
  triple-equality : (P : Plan n) → (singles as + triples P as ≡ size us + pairs as) ⇔ ((v : Val j) → Linked P as v)
  triple-equality P = Limits.corrected-exact P as us U

  corrected-is : (P : Plan n) → ((v : Val j) → Linked P as v) → corrected P as ≡ size us
  corrected-is P = Limits.corrected-right P as us U

  -- With one forest for both, the two limits meet just when CA29D's upper limit is the number.
  meet-exactly : (F : Forest n) → (corrected (prefixes F) as ≡ at-most F as) ⇔ ((v : Val j) → Connected F as v)
  meet-exactly F = Limits.limits-meet F as us U

fewer-safe : {n : Nat} (P Q : Plan n) (as : Family (Block j) n) → Fewer P Q → Blocks.corrected P as ≤ Blocks.corrected Q as
fewer-safe P Q as = Limits.fewer-lower P Q as

-- For three blocks, with an edge between the first two, it is always the number, and so CA28P's.
module _ (a b c : Block j) where
  private
    as : Family (Block j) 3
    as = ((tt , a) , b) , c

    P : Plan 3
    P = prefixes (((tt , nothing) , just (inl tt)) , nothing)

    linked : (v : Val j) → Linked P as v
    linked v = ((tt , λ _ colour e ()) , λ _ → one) , λ _ → two
      where
      one : Connected (tt , nothing) (tt , a) v
      one colour e (inl _) (inl _) p q = refl
      two : Connected ((tt , nothing) , just (inl tt)) ((tt , a) , b) v
      two colour e (inl _)       (inl _)       p q = refl
      two colour e (inl _)       (inr (inl _)) p q = e (inl tt) (inr (inl tt)) refl p q
      two colour e (inr (inl _)) (inl _)       p q = sym (e (inl tt) (inr (inl tt)) refl q p)
      two colour e (inr (inl _)) (inr (inl _)) p q = refl

  three-blocks : Blocks.corrected P as ≡ in-any a b c
  three-blocks = trans (corrected-is as us (snd U) P linked) (any-right a b c us (listing-as (val-discrete j) us same (snd U)))
    where
    U = union-of as
    us = fst U
    same : (v : Val j) → Some as v ⇔ Any a b c v
    same v = (λ { (inl (inl (inr p))) → inl (inl p) ; (inl (inr p)) → inl (inr p) ; (inr p) → inr p })
           , λ { (inl (inl p)) → inl (inl (inr p)) ; (inl (inr p)) → inl (inr p) ; (inr p) → inr p }
