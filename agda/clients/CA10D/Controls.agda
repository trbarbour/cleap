{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10D, the controls: keys that begin one another, repeated decisions, a
-- conflict, a store that leaks from one side of a choice to the other, and a store
-- that loses what is below a key.
module CA10D.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import Search.Programs using (up-to; tree)
open import CA9B.Contract
open import CA9B.Clients using (Client; put; ask; done; run; Agree)
open import CA10D.Trie renaming (put to insert)
open import CA10D.Store using (tries; union; Fits)

root short long : ID
root  = []
short = true ∷ []
long  = true ∷ false ∷ []

------------------------------------------------------------------------
-- The empty key, prefixes in both orders, and shadowing

at-root : at (insert root true leaf) root ≡ just true
at-root = refl

root-keeps-below : at (insert root true (insert long false leaf)) long ≡ just false
root-keeps-below = refl

short-then-long : Trie Bool
short-then-long = insert long false (insert short true leaf)

long-then-short : Trie Bool
long-then-short = insert short true (insert long false leaf)

both-there : (at short-then-long short ≡ just true) × (at short-then-long long ≡ just false)
           × (at long-then-short short ≡ just true) × (at long-then-short long ≡ just false)
both-there = refl , refl , refl , refl

-- In this case the two orders even build one trie.
one-trie : short-then-long ≡ long-then-short
one-trie = refl

not-between : at (insert (true ∷ false ∷ true ∷ []) true leaf) long ≡ nothing
not-between = refl

shadowed : at (insert short false (insert short true leaf)) short ≡ just false
shadowed = refl

------------------------------------------------------------------------
-- Repeated decisions. On each side of `short` the same choice comes again, and is
-- followed as it was decided on that side.

revisit : Tree Nat
revisit = choice short (choice short (ret 0) (ret 1)) (choice short (ret 2) (ret 3))

revisited : searchᵗ 1 revisit ≡ outcome (0 ∷ 3 ∷ []) exhausted
revisited = refl

-- One choice below both sides of another: each side has both its branches.
siblings : Tree Nat
siblings = choice short (choice long (ret 0) (ret 1)) (choice long (ret 2) (ret 3))

independent : searchᵗ 2 siblings ≡ outcome (0 ∷ 1 ∷ 2 ∷ 3 ∷ []) exhausted
independent = refl

-- A cut on one side only.
half-cut : searchᵗ 1 (choice short (ret 0) (choice long (ret 1) (ret 2))) ≡ outcome (0 ∷ []) cut
half-cut = refl

------------------------------------------------------------------------
-- A mutant that hands the state of the first side on to the second, as a table does
-- that is updated in place. It keeps every law of a store.

leakingFrom  : {A : Set} → Nat → Trie Bool → Tree A → Outcome A × Trie Bool
leakingFromC : {A : Set} → Maybe Bool → Nat → Trie Bool → ID → Tree A → Tree A → Outcome A × Trie Bool
leakingFrom n δ (ret v)        = outcome (v ∷ []) exhausted , δ
leakingFrom n δ (choice i l r) = leakingFromC (at δ i) n δ i l r
leakingFrom n δ fail           = outcome [] exhausted , δ
leakingFromC (just false) n       δ i l r = leakingFrom n δ l
leakingFromC (just true)  n       δ i l r = leakingFrom n δ r
leakingFromC nothing      zero    δ i l r = outcome [] cut , δ
leakingFromC nothing      (suc n) δ i l r =
  let one = leakingFrom n (insert i false δ) l
      two = leakingFrom n (insert i true (snd one)) r
  in  join (fst one) (fst two) , snd two

leaking : {A : Set} → Nat → Tree A → Outcome A
leaking n t = fst (leakingFrom n leaf t)

-- It loses an answer, and says that it is done.
leaking-loses : leaking 2 siblings ≡ outcome (0 ∷ 1 ∷ 3 ∷ []) exhausted
leaking-loses = refl

leaking-differs : leaking 2 siblings ≡ searchᵗ 2 siblings → ⊥
leaking-differs ()

-- `upTo` can't show the fault, since nothing is chosen on its left sides. Nor can a
-- choice that comes again.
leaking-unseen : (leaking 4 (tree (up-to 4)) ≡ searchᵗ 4 (tree (up-to 4))) × (leaking 1 revisit ≡ searchᵗ 1 revisit)
leaking-unseen = refl , refl

------------------------------------------------------------------------
-- A mutant that drops what is below the key

dropping : ID → Bool → Trie Bool → Trie Bool
dropping []          b _            = node (just b) leaf leaf
dropping (false ∷ i) b leaf         = node nothing (dropping i b leaf) leaf
dropping (false ∷ i) b (node m l r) = node m (dropping i b l) r
dropping (true ∷ i)  b leaf         = node nothing leaf (dropping i b leaf)
dropping (true ∷ i)  b (node m l r) = node m l (dropping i b r)

-- The shorter key first is no test; the longer one first is.
dropping-unseen : at (dropping long false (dropping short true leaf)) short ≡ just true
dropping-unseen = refl

dropping-loses : at (dropping short true (dropping long false leaf)) long ≡ just false → ⊥
dropping-loses ()

------------------------------------------------------------------------
-- A decision put behind one that contradicts it: the two orders differ, so
-- `union-comm`, `either-side` and `behind-is-fine` need their premise.

yes no : Trie Bool
yes = insert short true leaf
no  = insert short false leaf

conflict : Fits yes no → ⊥
conflict f with f short true false refl refl
... | ()

sides-differ : Agree (tries Bool) (tries Bool) (union yes no) (union no yes) → ⊥
sides-differ a with a short
... | ()

behind-differs : Agree (tries Bool) (tries Bool) (union yes (insert short false leaf)) (insert short false yes) → ⊥
behind-differs a with a short
... | ()

one-lookup-tells : fst (run (tries Bool) (ask short done) (union yes no)) ≡ fst (run (tries Bool) (ask short done) (union no yes)) → ⊥
one-lookup-tells ()
