{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31E, theorems with CA30R's proof about ledgers, for any members that each show finitely
-- many things, and then for CA27F's blocks. After any parts the best limits are around the
-- number. So are the limits for what is known at the moment. If they meet, they are the number.
module CA31E.Right where

open import Kics.Base
open import Kics.Bag using (Discrete ; subst ; sym)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; smaller-greatest)
open import CA13H.Language using (Val ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Lists using (Listing)
import CA29D.OfBlocks as D
open import CA29D.Exact using () renaming (module General to Pairs)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Right using (module Enclosed)
open import CA30R.Spend using (Question ; module Solve)
open import CA31E.Resume
open import CA31E.Splits

private
  larger-least : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
  larger-least a b z p q = by (a ≤ᵇ b)
    where
    by : (d : Bool) → choose d b a ≤ z
    by true  = q
    by false = p

module Around {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
              (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
              (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Enclosed d Shows listed meet meet-exact number number-right using (Right ; fresh-right ; enclosed ; solved-right ; limits-meet)
  open Pairs d Shows listed meet meet-exact number number-right using (Some)

  module _ {n : Nat} (xs : Family X n) (us : List A) (U : Listing d (Some xs) us) (ask : Ledger n → Question n → Bool) (period : Maybe Nat) where

    open Solve meet number xs (each number xs) using (narrower)
    open Client meet number xs (each number xs) ask period

    Holds-number : Limits → Set
    Holds-number k = (lowest k ≤ size us) × (size us ≤ highest k)

    Good : Ledger n → Limits → Set
    Good t k = Right xs t × Holds-number k

    checked : (t : Ledger n) (k : Limits) → Good t k → Good t (narrower k (limits (each number xs) t))
    checked t k (h , l , m) = h , larger-least (lowest k) (lowest k′) (size us) l (fst e) , smaller-greatest (highest k) (highest k′) (size us) m (snd e)
      where
      k′ = limits (each number xs) t
      e = enclosed xs t h (planned t) us U

    open Keeps meet number xs (each number xs) ask period Good checked

    opened-good : Holds opened
    opened-good = next-keeps rounds (fresh (each number xs)) (limits (each number xs) (fresh (each number xs)))
      (fresh-right xs , enclosed xs (fresh (each number xs)) (fresh-right xs) (planned (fresh (each number xs))) us U)

    after-parts-good : (as : List Nat) → Holds (fst (add-all as (opened , 0)))
    after-parts-good as = add-all-keeps (λ { t k q _ (h , e) → solved-right xs t q h , e }) as (opened , 0) opened-good

    around : (as : List Nat) → Holds-number (best (fst (add-all as (opened , 0))))
    around as = snd (after-parts-good as)

    around-now : (as : List Nat) → Holds-number (now (fst (add-all as (opened , 0))))
    around-now as = snd (checked (ledger-of c) (best c) (after-parts-good as))
      where
      c = fst (add-all as (opened , 0))

    -- The limits meet only if they are the number. A waiting client's limits don't meet.
    known-number : (as : List Nat) → highest (best (fst (add-all as (opened , 0)))) ≤ lowest (best (fst (add-all as (opened , 0)))) → size us ≡ highest (best (fst (add-all as (opened , 0))))
    known-number as = limits-meet xs (best (fst (add-all as (opened , 0)))) us (around as)

------------------------------------------------------------------------
-- CA27F's blocks

module _ {j n : Nat} (as : Family (Block j) n) (us : List (Val j)) (U : Lists (D.Some as) us) (period : Maybe Nat) where

  union-around : (parts : List Nat) → (lowest (Blocks.after-parts period parts as) ≤ size us) × (size us ≤ highest (Blocks.after-parts period parts as))
  union-around = Around.around (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right as us U (unasked (each tuples as)) period

  union-known : (parts : List Nat) → highest (Blocks.after-parts period parts as) ≤ lowest (Blocks.after-parts period parts as) → size us ≡ highest (Blocks.after-parts period parts as)
  union-known = Around.known-number (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right as us U (unasked (each tuples as)) period
