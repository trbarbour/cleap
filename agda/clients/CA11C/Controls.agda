{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11C, the controls: the ways in which a key can meet a label, repeated
-- decisions, and four mutants. Three break an update or a lookup, and one hands the
-- state of the first side of a choice to the second.
module CA11C.Controls where

open import Kics.Base
open import Kics.Runtime
open import Search.Programs using (up-to; tree)
import CA10D.Trie as Plain
open import CA10D.Controls using (root; short; long; revisit; siblings)
import CA10F.Workload as W
open import CA11C.Compressed

-- Keys that part in the last bit, after a common prefix.
even odd : ID
even = true ∷ false ∷ false ∷ []
odd  = true ∷ false ∷ true ∷ []

------------------------------------------------------------------------
-- The empty key, a key inside a label in both orders, and shadowing

at-root : at (put root true leaf) root ≡ just true
at-root = refl

root-keeps-below : put root true (put long false leaf) ≡ node [] (just true) leaf (node (false ∷ []) (just false) leaf leaf)
root-keeps-below = refl

root-shadowed : at (put root false (put root true leaf)) root ≡ just false
root-shadowed = refl

short-then-long long-then-short : Trie Bool
short-then-long = put long false (put short true leaf)
long-then-short = put short true (put long false leaf)

-- The shorter key becomes a node with a value above the longer one, in either order.
one-trie : (short-then-long ≡ node short (just true) (node [] (just false) leaf leaf) leaf) × (long-then-short ≡ short-then-long)
one-trie = refl , refl

inside-a-label : (at (put even true leaf) long ≡ nothing) × (at (put long true leaf) even ≡ nothing)
inside-a-label = refl , refl

shadowed-below : at (put short false long-then-short) short ≡ just false
shadowed-below = refl

shadow-keeps-below : at (put short false long-then-short) long ≡ just false
shadow-keeps-below = refl

------------------------------------------------------------------------
-- A disagreement in the last bit: one split, and nothing at the split itself

last-bit : (put even true (put odd false leaf) ≡ node long nothing (node [] (just true) leaf leaf) (node [] (just false) leaf leaf))
         × (put odd false (put even true leaf) ≡ put even true (put odd false leaf))
last-bit = refl , refl

not-at-the-split : at (put even true (put odd false leaf)) long ≡ nothing
not-at-the-split = refl

-- A key at the split later takes its place there, without a new node.
split-filled : put long true (put even true (put odd false leaf))
             ≡ node long (just true) (node [] (just true) leaf leaf) (node [] (just false) leaf leaf)
split-filled = refl

-- Two at the first bit.
first-bit : at (put (false ∷ long) true (put (true ∷ long) false leaf)) (true ∷ long) ≡ just false
first-bit = refl

------------------------------------------------------------------------
-- Repeated decisions, and one choice below both sides of another

revisited : searchᶜ 1 revisit ≡ outcome (0 ∷ 3 ∷ []) exhausted
revisited = refl

independent : searchᶜ 2 siblings ≡ outcome (0 ∷ 1 ∷ 2 ∷ 3 ∷ []) exhausted
independent = refl

half-cut : searchᶜ 1 (choice short (ret 0) (choice long (ret 1) (ret 2))) ≡ outcome (0 ∷ []) cut
half-cut = refl

------------------------------------------------------------------------
-- A mutant that hands the state of the first side on to the second

leakingFrom  : {A : Set} → Nat → Trie Bool → Tree A → Outcome A × Trie Bool
leakingFromC : {A : Set} → Maybe Bool → Nat → Trie Bool → ID → Tree A → Tree A → Outcome A × Trie Bool
leakingFrom n δ (ret v)        = outcome (v ∷ []) exhausted , δ
leakingFrom n δ (choice i l r) = leakingFromC (at δ i) n δ i l r
leakingFrom n δ fail           = outcome [] exhausted , δ
leakingFromC (just false) n       δ i l r = leakingFrom n δ l
leakingFromC (just true)  n       δ i l r = leakingFrom n δ r
leakingFromC nothing      zero    δ i l r = outcome [] cut , δ
leakingFromC nothing      (suc n) δ i l r =
  let one = leakingFrom n (put i false δ) l
      two = leakingFrom n (put i true (snd one)) r
  in  join (fst one) (fst two) , snd two

leaking : {A : Set} → Nat → Tree A → Outcome A
leaking n t = fst (leakingFrom n leaf t)

-- Seen where a choice stands below both sides of another, and by the shared workload.
-- Not by `upTo`.
leaking-loses : leaking 2 siblings ≡ outcome (0 ∷ 1 ∷ 3 ∷ []) exhausted
leaking-loses = refl

leaking-seen : leaking 3 (W.tree W.full 2) ≡ searchᶜ 3 (W.tree W.full 2) → ⊥
leaking-seen ()

leaking-unseen : leaking 4 (tree (up-to 4)) ≡ searchᶜ 4 (tree (up-to 4))
leaking-unseen = refl

------------------------------------------------------------------------
-- A mutant that forgets the bits before a split: the label of the new node is empty

forgetful : ID → Bool → Trie Bool → Trie Bool
forgetful i v leaf = put i v leaf
forgetful i v (node w m l r) with meet w i
... | apart b u j = fork [] b (node u m l r) (node j (just v) leaf leaf)
... | _           = put i v (node w m l r)

-- Right when the keys differ in the first bit, and for prefixes in any order.
forgetful-unseen : (at (forgetful (false ∷ []) true (put (true ∷ []) false leaf)) (true ∷ []) ≡ just false)
                 × (at (forgetful short true (put long false leaf)) long ≡ just false)
forgetful-unseen = refl , refl

forgetful-loses : at (forgetful even true (put odd false leaf)) odd ≡ just false → ⊥
forgetful-loses ()

------------------------------------------------------------------------
-- A mutant that takes a key inside a label for the label's own node. It knows a key
-- that was never put in.

careless : Trie Bool → ID → Maybe Bool
careless leaf _ = nothing
careless (node w m l r) i with meet w i
... | inside _ _ = m
... | _          = at (node w m l r) i

careless-unseen : careless (put short true leaf) long ≡ nothing
careless-unseen = refl

careless-invents : careless (put long true leaf) short ≡ nothing → ⊥
careless-invents ()

------------------------------------------------------------------------
-- A mutant that puts a key inside a label at the label's own node

replacing : ID → Bool → Trie Bool → Trie Bool
replacing i v leaf = put i v leaf
replacing i v (node w m l r) with meet w i
... | inside _ _ = node i (just v) l r
... | _          = put i v (node w m l r)

-- The shorter key first is no test; the longer one first is.
replacing-unseen : at (replacing long false (put short true leaf)) short ≡ just true
replacing-unseen = refl

replacing-loses : at (replacing short true (put long false leaf)) long ≡ just false → ⊥
replacing-loses ()
