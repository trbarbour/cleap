{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35N, the part that runs: CA34T's text for rows by number, with an index of the places that were met. Each place gets a key, a
-- list of bits that no other place has. CA11C's trie says for a key which place it is, or that it is new. So a
-- place is looked up once, and not compared with every other one. One pass makes the different places in the
-- order of their first times and the references. The format, its version and its reader are CA34T's.
module CA35N.Indexed where

open import Kics.Base
open import Kics.Runtime using (ID ; Decisions)
open import CA11C.Compressed using (Trie ; leaf ; at ; put)
open import CA14C.Program using (Keys ; map)
open import CA19B.Plan using (Plan ; Route)
open import CA22B.Text using (Symbol)
open import CA29G.Route using (solved)
open import CA31I.Place using (Place ; place)
open import CA31T.Index using (Index ; made)
open import CA32H.Levels using (root)
open import CA32H.Pages using (All-blocks)
open import CA32I.Saved using (Code ; meaning)
open import CA33I.Together using (bundle ; header ; untyped)
open import CA33T.Many using (Rule ; selected ; placed-at)
open import CA34T.Once using (Reference ; Shared ; this-version ; encode ; signs)

------------------------------------------------------------------------
-- 1. The key of a place

-- A word in front of a key, so that its end can be seen: `true` stands before each bit, and `false` behind the last.
spell : List Bool → ID → ID
spell []       k = false ∷ k
spell (b ∷ bs) k = true ∷ b ∷ spell bs k

names : Route → ID
names []            = []
names ((i , _) ∷ π) = spell i (names π)

-- The bits of the row, then the choices, and the names last, in the order in which CA34T compares: places of one plan differ early.
key : {A : Set} {f : Nat} {δ : Decisions} {p : Plan A} → Place f δ p → ID
key (place π bs) = spell bs (spell (signs π) (names π))

------------------------------------------------------------------------
-- 2. One pass

module _ {P : Set} (key : P → ID) where

  -- The places that are new, and a reference for each position
  Listed : Set
  Listed = List P × List Reference

  missed : Listed → Listed
  missed r = fst r , nothing ∷ snd r

  earlier : Nat → Listed → Listed
  earlier i r = fst r , just i ∷ snd r

  new : Nat → P → Listed → Listed
  new n x r = x ∷ fst r , just n ∷ snd r

  -- `n` places were met, and `T` has the number of each at its key.
  pass  : Nat → Trie Nat → List (Maybe P) → Listed
  passK : Nat → Trie Nat → P → ID → List (Maybe P) → Listed
  passF : Maybe Nat → Nat → Trie Nat → P → ID → List (Maybe P) → Listed
  pass n T []             = [] , []
  pass n T (nothing ∷ xs) = missed (pass n T xs)
  pass n T (just x ∷ xs)  = passK n T x (key x) xs
  passK n T x k xs = passF (at T k) n T x k xs
  passF (just i) n T x k xs = earlier i (pass n T xs)
  passF nothing  n T x k xs = new n x (pass (suc n) (put k n T) xs)

------------------------------------------------------------------------
-- 3. Writing

module _ (c : Code) (f : Nat) (δ : Decisions) where

  private
    p = meaning c

  shared-from : List (Place f δ p) × List Reference → Shared
  shared-from r = bundle (header this-version c f δ) (map (untyped c f δ) (fst r)) , snd r

  as-indexed : List (Maybe (Place f δ p)) → Shared
  as-indexed xs = shared-from (pass key 0 leaf xs)

  -- `CA34T.Once.write-once` with the index
  write-indexed : (m : Nat) (ws : Keys m) → Rule → List Nat → List Symbol
  write-indexed m ws r ks = from (made m ws δ p) (root m zero (solved m ws δ f p))
    where
    from : Index m ws δ p → All-blocks m ws δ f p → List Symbol
    from I R = encode (as-indexed (map (placed-at c f δ m ws I) (selected c f δ m ws I R r ks)))
