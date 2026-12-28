{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31P, the theorems. The number is between the limits for all hints and every number of
-- solves. That is CA30R's proof for any questions, used as it is. The ledger has nothing but the
-- answers to questions that were solved. A pair that was solved is free from then on, in both
-- orders, so a hint that is given again or reversed costs nothing. With CA30R's own first
-- round as the hints, the run is CA30R's.
module CA31P.Right where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_)
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose)
open import CA13H.Language using (Val ; Var ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Lists using (Listing)
open import CA29D.Exact using () renaming (module General to Pairs)
open import CA29D.Forest using (Family ; at)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each)
open import CA30E.Plan using (Plan)
open import CA30R.Ledger
open import CA30R.Right using (change-cell-keeps ; module Enclosed)
open import CA30R.Spend hiding (module Blocks)
open import CA31P.Hints

private variable
  n : Nat
  Y : Set

------------------------------------------------------------------------
-- 1. A solved pair is free, now and later.

private
  not-less : (m : Nat) → (m < m) ≡ false
  not-less zero    = refl
  not-less (suc m) = not-less m

  changed : (f : Y → Y) (xs : Family Y n) (i : Var n) → at (change f xs i) i ≡ f (at xs i)
  changed {n = suc n} f (xs , x) (inl _) = refl
  changed {n = suc n} f (xs , x) (inr i) = changed f xs i

  cell-changed : (f : Cell n → Cell n) (t : Ledger n) (a b : Var n) → look (change-cell f t a b) a b ≡ f (look t a b)
  cell-changed f t a b = trans (cong (λ row → at row b) (changed (λ row → change f row b) t a)) (changed f (at t a) b)

Known : Ledger n → Var n → Var n → Set
Known t a b = (low (look t a b) ≡ high (look t a b)) × (low (look t b a) ≡ high (look t b a))

turned : {t : Ledger n} {a b : Var n} → Known t a b → Known t b a
turned (p , q) = q , p

known-free : (ns : Family Nat n) (t : Ledger n) (a b : Var n) → Known t a b → open-question ns t (pair a b) ≡ false
known-free ns t a b (e , _) = trans (cong (_< high (look t a b)) e) (not-less (high (look t a b)))

module _ {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) where

  open Solve meet number xs ns

  private
    keeps : (f : Cell n → Cell n) → ((c : Cell n) → low c ≡ high c → low (f c) ≡ high (f c)) → (t : Ledger n) (a b c d : Var n) → Known t c d → Known (change-cell f t a b) c d
    keeps f k t a b c d (p , q) = one c d p , one d c q
      where
      one : (c d : Var n) → low (look t c d) ≡ high (look t c d) → low (look (change-cell f t a b) c d) ≡ high (look (change-cell f t a b) c d)
      one c d = change-cell-keeps (λ i j x → low (look t i j) ≡ high (look t i j) → low x ≡ high x) f t a b (λ _ _ e → e) (k (look t a b)) c d

  known-now : (t : Ledger n) (a b : Var n) → Known (solved t (pair a b)) a b
  known-now t a b = change-cell-keeps (λ i j x → low (look t₁ i j) ≡ high (look t₁ i j) → low x ≡ high x) f t₁ b a (λ _ _ e → e) (λ _ → refl) a b
                      (subst (λ c → low c ≡ high c) (sym (cell-changed f t a b)) refl)
                  , subst (λ c → low c ≡ high c) (sym (cell-changed f t₁ b a)) refl
    where
    v = number (meet (at xs a) (at xs b))
    f : Cell n → Cell n
    f c = cell v v (thirds c)
    t₁ = change-cell f t a b

  known-still : (t : Ledger n) (q : Question n) (c d : Var n) → Known t c d → Known (solved t q) c d
  known-still t (pair a b) c d h = keeps f (λ _ _ → refl) (change-cell f t a b) b a c d (keeps f (λ _ _ → refl) t a b c d h)
    where
    f : Cell n → Cell n
    f x = cell (number (meet (at xs a) (at xs b))) (number (meet (at xs a) (at xs b))) (thirds x)
  known-still t (triple a b e) c d = keeps (λ p → cell (low p) (high p) ((a , number (meet (meet (at xs a) (at xs b)) (at xs e))) ∷ thirds p)) (λ _ e → e) t b e c d

  known-later : (qs : List (Question n)) (s : State n) (c d : Var n) → Known (ledger s) c d → Known (ledger (spend qs s)) c d
  known-later []       s                 c d h = h
  known-later (q ∷ qs) (state zero t)    c d h = h
  known-later (q ∷ qs) (state (suc k) t) c d h with open-question ns t q
  ... | true  = known-later qs (state k (solved t q)) c d (known-still t q c d h)
  ... | false = known-later qs (state (suc k) t) c d h

  -- A question that is free changes nothing: neither the ledger nor what is left.
  free-is-free : (q : Question n) (s : State n) → open-question ns (ledger s) q ≡ false → spend (q ∷ []) s ≡ s
  free-is-free q (state zero t)    e = refl
  free-is-free q (state (suc k) t) e with open-question ns t q
  free-is-free q (state (suc k) t) () | true
  ... | false = refl

  -- So once a pair is solved, the same hint costs nothing after any other questions, and reversed neither.
  again-free : (t : Ledger n) (k : Nat) (a b : Var n) (qs : List (Question n)) → let s = spend qs (state k (solved t (pair a b))) in
               (spend (pair a b ∷ []) s ≡ s) × (spend (pair b a ∷ []) s ≡ s)
  again-free t k a b qs = free-is-free (pair a b) s (known-free ns (ledger s) a b h) , free-is-free (pair b a) s (known-free ns (ledger s) b a (turned {t = ledger s} h))
    where
    s = spend qs (state k (solved t (pair a b)))
    h = known-later qs (state k (solved t (pair a b))) a b (known-now t a b)

  ----------------------------------------------------------------------
  -- 2. CA30R's first round as the hints

  open Hinted meet number xs ns

  star-is-CA30R : (allowed : Nat) → with-first (star ns (fresh ns)) allowed ≡ run allowed
  star-is-CA30R allowed = cong (λ r → round along-plan (round others r)) (first allowed)
    where
    first : (allowed : Nat) → round (λ _ _ → star ns (fresh ns)) (begin allowed) ≡ round star (begin allowed)
    first zero    = refl
    first (suc a) with highest (limits ns (fresh ns)) ≤ᵇ lowest (limits ns (fresh ns))
    ... | true  = refl
    ... | false = refl

------------------------------------------------------------------------
-- 3. The limits, for any members that each show finitely many things

module Around {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
              (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
              (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Enclosed d Shows listed meet meet-exact number number-right
  open Pairs d Shows listed meet meet-exact number number-right using (Some)

  module _ {n : Nat} (xs : Family X n) (us : List A) (U : Listing d (Some xs) us) where

    private
      counts : Family Nat n
      counts = each number xs
    open Solve meet number xs counts
    open Hinted meet number xs counts

    first-good : (qs : List (Question n)) (allowed : Nat) → Good xs us U (with-first qs allowed)
    first-good qs allowed = round-good xs us U along-plan (round others r₁) (round-good xs us U others r₁ (round-good xs us U (λ _ _ → qs) (begin allowed)
      (fresh-right xs , enclosed xs (fresh counts) (fresh-right xs) (planned (fresh counts)) us U)))
      where
      r₁ = round (λ _ _ → qs) (begin allowed)

    -- After the hints alone, for every plan: the ledger has the answers to those that were solved, and by CA30R's proof for any
    -- questions the number is between the limits.
    after-hints : (hs : Hints n) (allowed : Nat) (P : Plan 0 n) →
                  let k = limits-with counts (ledger (spend (asked-first hs) (state allowed (fresh counts)))) P in (lowest k ≤ size us) × (size us ≤ highest k)
    after-hints hs allowed P = subst (λ t → let k = limits-with counts t P in (lowest k ≤ size us) × (size us ≤ highest k))
      (sym (spend-is xs (asked-first hs) (state allowed (fresh counts)))) (after-any xs (asked xs (asked-first hs) (state allowed (fresh counts))) P us U)

------------------------------------------------------------------------
-- CA27F's blocks

module _ {j n : Nat} (as : Family (Block j) n) (us : List (Val j)) (U : Lists (D.Some as) us) (hs : Hints n) (allowed : Nat) where

  private
    module A = Around (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right
    module E = Enclosed (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right

  union-around : (lowest (Blocks.bounded hs allowed as) ≤ size us) × (size us ≤ highest (Blocks.bounded hs allowed as))
  union-around = snd (A.first-good as us U (asked-first hs) allowed)

  union-known : highest (Blocks.bounded hs allowed as) ≤ lowest (Blocks.bounded hs allowed as) → size us ≡ highest (Blocks.bounded hs allowed as)
  union-known = E.limits-meet as (Blocks.bounded hs allowed as) us union-around
