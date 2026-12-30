{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35S, the theorems for CA33F's client with CA35D's test.
--
-- * No two questions that are paid have the same members, whether the client or the test asks.
-- * The number of the union is between the limits, for any budget and any credit.
-- * If solves are left, the limits meet, or the budget is used up, or the test names four members of which each three
--   really share something. So if of any four members three share nothing, credit and budget left over mean that the number is known.

module CA35S.Right where

open import Kics.Base
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; smaller-greatest)
open import CA13H.Language using (Val ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Lists using (Listing)
open import CA29D.Exact using () renaming (module General to Pairs)
open import CA29D.Forest using (Family)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each ; everyone)
open import CA30R.Ledger hiding (limits)
open import CA30R.Spend using (triple)
open import CA31D.Right using () renaming (module Tight to Two-tight)
open import CA31E.Resume using (meets)
open import CA31E.Splits using (sum ; _⊒_)
open import CA31P.Hints using (Hints)
open import CA31R.Client using (narrower)
open import CA31R.Splits using (module Keeps)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA32D.Right using (module Upper)
open import CA32E.Apart using (Way)
open import CA32E.Ready using (with-zeros ; module Zeros)
open import CA32E.Right using (Empty ; zeros-empty) renaming (module Around to Zero)
open import CA32P.Escape using (answer)
open import CA32P.Right using (module Finish)
open import CA33F.Right using (learns)
open import CA33F.Tail using (Known ; known ; ledger ; Asked ; question ; worth ; module Answer ; bounds-of ; in-round ; one-then-tail)
open import CA34H.Cliques using (Four ; four ; names)
open import CA34K.Key using (key)
open import CA34K.Once using (Each ; Different ; Law)
open import CA34K.Right using (SameKey ; the-law)
open import CA35D.Right using (Picked ; module Covering)
open import CA35D.Triples using (verdict ; closed-by ; number-is)
open import CA35K.Record as Record using (all-orders ; module Keep ; keep-has ; keep-keeps)
open import CA35S.Client
open import CA35S.Spent using (parts-don't-matter′ ; without-budget ; never-wider ; paid-once ; ended ; module Kept)
open import CA35S.Triples using (look-for ; start ; counted ; open-four)

private variable
  j n : Nat

private
  larger-least : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
  larger-least a b z p q = by (a ≤ᵇ b)
    where
    by : (d : Bool) → choose d b a ≤ z
    by true  = q
    by false = p

  itself : (u : Nat) → (u ≤ᵇ u) ≡ true
  itself zero    = refl
  itself (suc u) = itself u

------------------------------------------------------------------------
-- 1. For any members and numbers

module _ (which : Choice n) (group : Nat) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where
  open Closing which group meet number xs ns steps period
  private
    asks    = worth ns
    limited = bounds-of which group ns
    rounds  = in-round which group ns
    latest  = one-then-tail which group ns

    law : Law asks learn SameKey
    law = the-law meet number xs ns

  after : Nat → Hints n → Nat → State
  after b zs a = fst (spend a (opening zs b))

  -- In whatever order the members are, and whoever asks
  no-repeat : (b : Nat) (zs : Hints n) (a : Nat) → Different SameKey (paid (after b zs a))
  no-repeat b zs a = turned _ (paid-once asks limited rounds latest period learn keep (look-for ns) law
      (λ t q → keep-has all-orders meet number xs ns t q) (λ t q p → keep-keeps all-orders meet number xs ns t q (question p)) a (Original.start zs) start b)
    where
    turned : (qs : List (Asked n)) → Different (λ earlier later → SameKey later earlier) qs → Different SameKey qs
    turned []       _        = tt
    turned (q ∷ qs) (d , ds) = flipped qs d , turned qs ds
      where
      flipped : (ps : List (Asked n)) → Each (λ p → key (question q) ≡ key (question p) → ⊥) ps → Each (λ p → key (question p) ≡ key (question q) → ⊥) ps
      flipped []       _        = tt
      flipped (_ ∷ ps) (h , hs) = (λ e → h (sym e)) , flipped ps hs

  -- The credit may be given in any parts.
  any-parts : (b : Nat) (zs : Hints n) (as : List Nat) → spend-all as (opening zs b , 0) ≡ spend (sum as) (opening zs b)
  any-parts b zs as = parts-don't-matter′ asks limited rounds latest period learn keep (look-for ns) as (opening zs b)

  -- CA33F's own client: with no budget it is this one, and with any budget the limits are never wider.
  original : (zs : Hints n) (a : Nat) → (client (after 0 zs a) , snd (spend a (opening zs 0))) ≡ Original.resume a (Original.start zs)
  original zs a = fst (without-budget asks limited rounds latest period learn keep (look-for ns) a (Original.start zs) start 0 [])

  not-wider : (b : Nat) (zs : Hints n) (a : Nat) → Original.best (fst (Original.resume a (Original.start zs))) ⊒ best (client (after b zs a))
  not-wider b zs a = never-wider asks limited rounds latest period learn keep (look-for ns) a (Original.start zs) start b 0 []

-- This number is between the limits, at a state and after these parts of the credit. It is a record, so that Agda compares states and not what the
-- limits unfold to. That takes a hundred times longer, since the state is in them many times.
module _ (which : Choice n) (group : Nat) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (steps : List Step) (period : Maybe Nat) where
  private
    module C = Closing which group meet number xs (each number xs) steps period

  record Between-at (w : C.State × Nat) (u : Nat) : Set where
    constructor between
    field
      at-least : lowest (fst (C.read-out w)) ≤ u
      at-most  : u ≤ highest (fst (C.read-out w))

  Between : Hints n → (budget : Nat) (parts : List Nat) → Nat → Set
  Between zs b parts = Between-at (C.spend-all parts (C.opening zs b , 0))

------------------------------------------------------------------------
-- 2. For members that each show finitely many things

module Around {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
              (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
              (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Two-tight d Shows listed meet meet-exact number number-right using (Sound ; solved-sound)
  open Pairs d Shows listed meet meet-exact number number-right using (Some)
  open Upper d Shows listed meet meet-exact number number-right using (many-enclosed)
  open Zero d Shows listed meet meet-exact number number-right using (zeros-sound)
  open Finish d Shows listed meet meet-exact number number-right using (Inside)
  open Record.Around d Shows listed meet meet-exact number number-right using (each-answer)
  open Covering d Shows listed meet meet-exact number number-right using (Covered ; Open ; closed-inside ; uncovered-right ; open-not-covered)

  module _ {n : Nat} (xs : Family X n) (us : List A) (U : Listing d (Some xs) us) (zs : Hints n) (e : Empty meet number xs (each number xs) zs)
           (steps : List Step) (period : Maybe Nat) (which : Choice n) (group : Nat) (b : Nat) where
    private
      N = each number xs
    open Closing which group meet number xs N steps period

    private
      Good : Known n → Limits → Set
      Good t k = Sound xs (ledger t) × Inside k (size us)

      enclosed : (t : Known n) → Sound xs (ledger t) → Inside (bounds-of which group N t) (size us)
      enclosed t s = many-enclosed xs which (ledger t) s (planned (ledger t)) us U

      checked : (t : Known n) (k : Limits) → Good t k → Good t (narrower k (bounds-of which group N t))
      checked t k (s , l , m) = s , larger-least (lowest k) (lowest (bounds-of which group N t)) (size us) l (fst i) , smaller-greatest (highest k) (highest (bounds-of which group N t)) (size us) m (snd i)
        where
        i = enclosed t s

      after-solve : (t : Known n) (k : Limits) (q : Asked n) → worth N t q ≡ true → Good t k → Good (learn t q) k
      after-solve t k q _ (s , i) = subst (Sound xs) (sym (learns meet number xs N t q)) (solved-sound xs (ledger t) (question q) s) , i

      after-probe : (t : Known n) (k : Limits) (q : Asked n) → worth N t q ≡ true → Good t k → Good (keep t q) k
      after-probe t k q _ (s , i) = each-answer all-orders xs (Sound xs) (λ l q s → solved-sound xs l q s) t q s , i

      end : Nat → State
      end a = fst (spend a (opening zs b))

      good : (a : Nat) → Good (ledger-of (client (end a))) (best (client (end a)))
      good a = Kept.spend-keeps (worth N) (bounds-of which group N) (in-round which group N) (one-then-tail which group N) period learn keep (look-for N) Good checked after-solve after-probe a (opening zs b)
        (Keeps.next-keeps (worth N) (bounds-of which group N) (in-round which group N) (one-then-tail which group N) period Good checked steps _ _ (zeros-sound xs zs e , enclosed (known (with-zeros zs (fresh N)) 0 0) (zeros-sound xs zs e)))

    -- The number is between the limits.
    around : (a : Nat) → Inside (limits (end a)) (size us)
    around a = by (meets (best (client (end a))))
      where
      t = ledger (ledger-of (client (end a)))
      k = best (client (end a))
      by : (m : Bool) → Inside (choose m k (closed-by (verdict N t) k)) (size us)
      by true  = snd (good a)
      by false = closed-inside xs t (fst (good a)) us U k (snd (good a))

    private
      in-one : (parts : List Nat) → spend-all parts (opening zs b , 0) ≡ spend (sum parts) (opening zs b)
      in-one = any-parts which group meet number xs N steps period b zs

      moved : {w v : State × Nat} → w ≡ v → Inside (limits (fst v)) (size us) → Between-at which group meet number xs steps period w (size us)
      moved refl (h , h′) = between h h′

    -- And however the credit is divided
    around-parts : (parts : List Nat) → Between which group meet number xs steps period zs b parts (size us)
    around-parts parts = moved {spend-all parts (opening zs b , 0)} {spend (sum parts) (opening zs b)} (in-one parts) (around (sum parts))

    -- Four different members, each three of which really share something
    Too-close : Set
    Too-close = Σ (Four n) λ (four m k j i) → Picked (i ∷ j ∷ k ∷ m ∷ []) (names (everyone n)) ×
      ((asked (triple k j i) ≡ 0 → ⊥) × ((asked (triple m j i) ≡ 0 → ⊥) × ((asked (triple m k i) ≡ 0 → ⊥) × (asked (triple m k j) ≡ 0 → ⊥))))
      where
      asked = answer meet number xs

    private
      counted-meets : (a u : Nat) → verdict N (ledger (ledger-of (client (end a)))) ≡ number-is u → meets (limits (end a)) ≡ true
      counted-meets a u e = by (meets k) refl
        where
        k = best (client (end a))
        by : (m : Bool) → meets k ≡ m → meets (choose m k (closed-by (verdict N (ledger (ledger-of (client (end a))))) k)) ≡ true
        by true  m = m
        by false _ = trans (cong (λ v → meets (closed-by v k)) e) (itself u)

      met : (a : Nat) → meets (best (client (end a))) ≡ true → meets (limits (end a)) ≡ true
      met a m = trans (cong (λ b → meets (choose b k (closed-by (verdict N (ledger (ledger-of (client (end a))))) k))) m) m
        where
        k = best (client (end a))

    when-left : (a l : Nat) → snd (spend a (opening zs b)) ≡ suc l → (meets (limits (end a)) ≡ true) ⊎ ((budget (end a) ≡ 0) ⊎ Too-close)
    when-left a l h = by (ended (worth N) (bounds-of which group N) (in-round which group N) (one-then-tail which group N) period learn keep (look-for N) a l (opening zs b) h)
      where
      by : _ → (meets (limits (end a)) ≡ true) ⊎ ((budget (end a) ≡ 0) ⊎ Too-close)
      by (inl m)                           = inl (met a m)
      by (inr (inl z))                     = inr (inl z)
      by (inr (inr (counted u e , _)))     = inl (counted-meets a u e)
      by (inr (inr (open-four f fs e , _))) = inr (inr (f , uncovered-right xs _ (fst (good a)) f fs e))

    -- If of any four members three share nothing, the number is known, unless the credit or the budget is used up.
    covered-known : Covered xs → (a l l′ : Nat) → snd (spend a (opening zs b)) ≡ suc l → budget (end a) ≡ suc l′ → meets (limits (end a)) ≡ true
    covered-known h a l l′ e e′ = by (when-left a l e)
      where
      by : _ → meets (limits (end a)) ≡ true
      by (inl m)             = m
      by (inr (inl z))       = no (trans (sym z) e′)
        where
        no : {A : Set} {l : Nat} → 0 ≡ suc l → A
        no ()
      by (inr (inr (f , o))) = ⊥-elim (open-not-covered xs _ (fst (good a)) f o h)

------------------------------------------------------------------------
-- 3. CA27F's blocks

module _ (which : Choice n) (group : Nat) (way : Way j) (as : Family (Block j) n) (tried : Hints n) (steps : List Step) (period : Maybe Nat) (b : Nat) where
  open Closing which group joint tuples as (each tuples as) steps period

  -- The number is between the limits, however the credit is divided.
  union-around : (us : List (Val j)) → Lists (D.Some as) us → (parts : List Nat) → Between which group joint tuples as steps period (Zeros.proved way as tried) b parts (size us)
  union-around us U parts = Around.around-parts (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right as us U (Zeros.proved way as tried) (zeros-empty way as tried) steps period which group b parts

  blocks-pay-once : (a : Nat) → Different SameKey (paid (after which group joint tuples as (each tuples as) steps period b (Zeros.proved way as tried) a))
  blocks-pay-once = no-repeat which group joint tuples as (each tuples as) steps period b (Zeros.proved way as tried)
