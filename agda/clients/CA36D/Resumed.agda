{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36D, the theorems for the resumable client.
--
-- * The number of the union is between the limits by region, for any credit, any parts of it and any budget.
-- * They are never wider than CA35S's limits at the same state, and the credit may come in any parts.

module CA36D.Resumed where

open import Kics.Base
open import Kics.Bag using (Discrete ; sym ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; smaller-greatest)
open import CA13H.Language using (Val ; Var ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Lists using (Listing)
open import CA29D.Exact using () renaming (module General to Pairs)
open import CA29D.Forest using (Family)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Ledger ; Limits ; lowest ; highest ; larger ; fresh)
open import CA31D.Right using () renaming (module Tight to Two-tight)
open import CA31E.Resume using (meets)
open import CA31E.Splits using (sum ; _⊒_ ; ⊒-refl)
open import CA31P.Hints using (Hints)
open import CA31R.Splits using (narrower-is ; module Keeps)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA32E.Apart using (Way)
open import CA32E.Ready using (with-zeros ; module Zeros)
open import CA32E.Right using (Empty ; zeros-empty) renaming (module Around to Zero)
open import CA32P.Right using (module Finish)
open import CA33F.Right using (learns)
open import CA33F.Tail using (Known ; known ; ledger ; Asked ; question ; worth ; bounds-of ; in-round ; one-then-tail)
open import CA35K.Record as Record using (all-orders)
open import CA35S.Right using (any-parts) renaming (Between-at to Whole-at ; between to whole ; module Around to Whole)
open import CA35S.Spent using (module Kept)
open import CA35S.Triples using (look-for)
open import CA36D.Client
open import CA36D.Regions using (regions ; all-in)
open import CA36D.Right using () renaming (module Around to By-regions)

private variable
  j n : Nat

private
  larger-least : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
  larger-least a b z p q = by (a ≤ᵇ b)
    where
    by : (d : Bool) → choose d b a ≤ z
    by true  = q
    by false = p

------------------------------------------------------------------------
-- 1. For any ledger

module _ (which : {m : Nat} → Choice m) (ns : Family Nat n) (t : Ledger n) where

  -- The limits by region are at least as good.
  never-wider : (k : Limits) → k ⊒ by-region which ns t k
  never-wider k = by (meets k)
    where
    some : (gs : List (List (Var n))) → k ⊒ narrowed-by which ns t gs k
    some []           = ⊒-refl k
    some (g ∷ [])     = ⊒-refl k
    some (g ∷ h ∷ gs) = narrower-is k (all-in which ns t (g ∷ h ∷ gs))
    by : (b : Bool) → k ⊒ choose b k (narrowed-by which ns t (regions t) k)
    by true  = ⊒-refl k
    by false = some (regions t)

------------------------------------------------------------------------
-- 2. For any credit

module _ (which : {m : Nat} → Choice m) (group : Nat) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where
  open Regional which group meet number xs ns steps period

  -- The credit may be given in any parts. The state is the same, and the limits by region are read from the state alone.
  in-any-parts : (b : Nat) (zs : Hints n) (as : List Nat) → spend-all as (opening zs b , 0) ≡ spend (sum as) (opening zs b)
  in-any-parts = any-parts which group meet number xs ns steps period

-- This number is between the limits by region after so many solves. A record, for the reason given in CA35S.Right
module _ (which : {m : Nat} → Choice m) (group : Nat) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (steps : List Step) (period : Maybe Nat) where
  private
    module C = Regional which group meet number xs (each number xs) steps period

  record Between-at (w : C.State × Nat) (u : Nat) : Set where
    constructor between
    field
      at-least : lowest (C.regional (fst w)) ≤ u
      at-most  : u ≤ highest (C.regional (fst w))

  -- After these parts of the credit, with so many probes at most
  Between : Hints n → (budget : Nat) (parts : List Nat) → Nat → Set
  Between zs b parts = Between-at (C.spend-all parts (C.opening zs b , 0))

------------------------------------------------------------------------
-- 3. The number, for members that each show finitely many things

module Around {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
              (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
              (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Two-tight d Shows listed meet meet-exact number number-right using (Sound ; solved-sound)
  open Pairs d Shows listed meet meet-exact number number-right using (Some)
  open Zero d Shows listed meet meet-exact number number-right using (zeros-sound)
  open Finish d Shows listed meet meet-exact number number-right using (Inside)
  open Record.Around d Shows listed meet meet-exact number number-right using (each-answer)
  open By-regions d Shows listed meet meet-exact number number-right using (regions-right)

  module _ {n : Nat} (xs : Family X n) (us : List A) (U : Listing d (Some xs) us) (which : {m : Nat} → Choice m) where
    private
      N = each number xs

    by-region-right : (t : Ledger n) → Sound xs t → (k : Limits) → Inside k (size us) → Inside (by-region which N t k) (size us)
    by-region-right t s k h = by (meets k)
      where
      some : (gs : List (List (Var n))) → Inside (all-in which N t gs) (size us) → Inside (narrowed-by which N t gs k) (size us)
      some []           _ = h
      some (g ∷ [])     _ = h
      some (g ∷ f ∷ gs) i = larger-least (lowest k) (lowest r) (size us) (fst h) (fst i) , smaller-greatest (highest k) (highest r) (size us) (snd h) (snd i)
        where
        r = all-in which N t (g ∷ f ∷ gs)
      by : (b : Bool) → Inside (choose b k (narrowed-by which N t (regions t) k)) (size us)
      by true  = h
      by false = some (regions t) (regions-right xs t s which us U)

    module _ (zs : Hints n) (e : Empty meet number xs N zs) (steps : List Step) (period : Maybe Nat) (group b : Nat) where
      open Regional which group meet number xs N steps period

      private
        end : Nat → State
        end a = fst (spend a (opening zs b))

      -- The ledger is sound at any time.
      ledger-sound : (a : Nat) → Sound xs (its-ledger (end a))
      ledger-sound a = Kept.spend-keeps (worth N) (bounds-of which group N) (in-round which group N) (one-then-tail which group N) period learn keep (look-for N)
        Good (λ _ _ s → s) after-solve after-probe a (opening zs b)
        (Keeps.next-keeps (worth N) (bounds-of which group N) (in-round which group N) (one-then-tail which group N) period Good (λ _ _ s → s) steps first (bounds-of which group N first) (zeros-sound xs zs e))
        where
        first : Known n
        first = known (with-zeros zs (fresh N)) 0 0
        Good : Known n → Limits → Set
        Good t _ = Sound xs (ledger t)
        after-solve : (t : Known n) (k : Limits) (q : Asked n) → worth N t q ≡ true → Good t k → Good (learn t q) k
        after-solve t _ q _ s = subst (Sound xs) (sym (learns meet number xs N t q)) (solved-sound xs (ledger t) (question q) s)
        after-probe : (t : Known n) (k : Limits) (q : Asked n) → worth N t q ≡ true → Good t k → Good (keep t q) k
        after-probe t _ q _ s = each-answer all-orders xs (Sound xs) (λ l q s → solved-sound xs l q s) t q s

      private
        -- At any state, so that Agda needn't unfold this one
        at-state : (w : State × Nat) → Sound xs (its-ledger (fst w)) → Whole-at which group meet number xs steps period w (size us) → Between-at which group meet number xs steps period w (size us)
        at-state w s (whole l h) = let p , q = by-region-right (its-ledger (fst w)) s (limits (fst w)) (l , h) in between p q

        sound-after : (parts : List Nat) → Sound xs (its-ledger (fst (spend-all parts (opening zs b , 0))))
        sound-after parts = moved {spend-all parts (opening zs b , 0)} {spend (sum parts) (opening zs b)} (any-parts which group meet number xs N steps period b zs parts) (ledger-sound (sum parts))
          where
          moved : {w v : State × Nat} → w ≡ v → Sound xs (its-ledger (fst v)) → Sound xs (its-ledger (fst w))
          moved refl h = h

      number-between : (parts : List Nat) → Between which group meet number xs steps period zs b parts (size us)
      number-between parts = at-state (spend-all parts (opening zs b , 0)) (sound-after parts) (Whole.around-parts d Shows listed meet meet-exact number number-right xs us U zs e steps period which group b parts)

------------------------------------------------------------------------
-- 4. CA27F's blocks

module _ (which : {m : Nat} → Choice m) (group : Nat) (way : Way j) (as : Family (Block j) n) (tried : Hints n) (steps : List Step) (period : Maybe Nat) (b : Nat) where

  union-between : (us : List (Val j)) → Lists (D.Some as) us → (parts : List Nat) → Between which group joint tuples as steps period (Zeros.proved way as tried) b parts (size us)
  union-between us U = Around.number-between (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right as us U which (Zeros.proved way as tried) (zeros-empty way as tried) steps period group b
