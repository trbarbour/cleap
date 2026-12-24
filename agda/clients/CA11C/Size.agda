{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11C, what compression means: a node without a value has two sides; an update
-- adds at most two nodes, whatever the length of its key; and all labels together are
-- no longer than the words that the list would hold.
module CA11C.Size where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (ID; Decisions; _≤_; ≤-refl; ≤-suc)
open import CA10C.Polynomials using (+-zero; +-suc; +-comm; +-assoc)
open import CA10E.Budgets using (≤-trans)
open import CA11C.Compressed
open import CA11C.Agreement using (under; put-under-false; put-under-true)

------------------------------------------------------------------------
-- No node is there for nothing

Full : {V : Set} → Trie V → Set
Full leaf           = ⊥
Full (node _ _ _ _) = ⊤

Needed : {V : Set} → Maybe V → Trie V → Trie V → Set
Needed (just _) l r = ⊤
Needed nothing  l r = Full l × Full r

Compact : {V : Set} → Trie V → Set
Compact leaf           = ⊤
Compact (node _ m l r) = Needed m l r × (Compact l × Compact r)

put-full : {V : Set} (i : ID) (v : V) (t : Trie V) → Full (put i v t)
put-full i v leaf = tt
put-full i v (node w m l r) with meet w i
... | same            = tt
... | beyond false _  = tt
... | beyond true  _  = tt
... | inside false _  = tt
... | inside true  _  = tt
... | apart false _ _ = tt
... | apart true  _ _ = tt

put-compact : {V : Set} (i : ID) (v : V) (t : Trie V) → Compact t → Compact (put i v t)
put-compact i v leaf           c = tt , tt , tt
put-compact i v (node w m l r) c with meet w i
... | same            = tt , snd c
... | inside false _  = tt , c , tt
... | inside true  _  = tt , tt , c
... | apart false _ _ = (tt , tt) , c , (tt , tt , tt)
... | apart true  _ _ = (tt , tt) , (tt , tt , tt) , c
put-compact i v (node w (just _) l r) (n , c , d)       | beyond false j = tt , put-compact j v l c , d
put-compact i v (node w (just _) l r) (n , c , d)       | beyond true  j = tt , c , put-compact j v r d
put-compact i v (node w nothing  l r) ((f , g) , c , d) | beyond false j = (put-full j v l , g) , put-compact j v l c , d
put-compact i v (node w nothing  l r) ((f , g) , c , d) | beyond true  j = (f , put-full j v r) , c , put-compact j v r d

------------------------------------------------------------------------
-- Sums

+-mono : (a b c d : Nat) → a ≤ b → c ≤ d → a + c ≤ b + d
+-mono zero    zero    c d p q = q
+-mono zero    (suc b) c d p q = ≤-suc c (b + d) (+-mono zero b c d tt q)
+-mono (suc a) (suc b) c d p q = +-mono a b c d p q

≤-by : {a b : Nat} → a ≡ b → a ≤ b
≤-by {a} refl = ≤-refl a

------------------------------------------------------------------------
-- Nodes

nodes : {V : Set} → Trie V → Nat
nodes leaf           = 0
nodes (node _ _ l r) = suc (nodes l + nodes r)

put-nodes : {V : Set} (i : ID) (v : V) (t : Trie V) → nodes (put i v t) ≤ 2 + nodes t
put-nodes i v leaf = tt
put-nodes i v (node w m l r) with meet w i
... | same            = ≤-suc n (suc n) (≤-suc n n (≤-refl n))
  where n = nodes l + nodes r
... | beyond false j  = +-mono (nodes (put j v l)) (2 + nodes l) (nodes r) (nodes r) (put-nodes j v l) (≤-refl (nodes r))
... | beyond true  j  = subst (nodes l + nodes (put j v r) ≤_) (trans (+-suc (nodes l) (suc (nodes r))) (cong suc (+-suc (nodes l) (nodes r))))
                              (+-mono (nodes l) (nodes l) (nodes (put j v r)) (2 + nodes r) (≤-refl (nodes l)) (put-nodes j v r))
... | inside false _  = ≤-suc (nodes l + nodes r + 0) (nodes l + nodes r) (≤-by (+-zero (nodes l + nodes r)))
... | inside true  _  = ≤-suc (nodes l + nodes r) (nodes l + nodes r) (≤-refl (nodes l + nodes r))
... | apart false _ _ = ≤-by (trans (+-suc (nodes l + nodes r) 0) (cong suc (+-zero (nodes l + nodes r))))
... | apart true  _ _ = ≤-refl (nodes l + nodes r)

------------------------------------------------------------------------
-- Bits in labels

length : ID → Nat
length []      = 0
length (_ ∷ i) = suc (length i)

bits : {V : Set} → Trie V → Nat
bits leaf           = 0
bits (node w _ l r) = length w + (bits l + bits r)

under-bits : {V : Set} (b : Bool) (t : Trie V) → bits (under b t) ≤ suc (bits t)
under-bits b leaf           = tt
under-bits b (node w _ l r) = ≤-refl (bits (node w nothing l r))

-- The two cases that aren't at once an induction step: a disagreement, which leaves out
-- both bits there, and a shared bit, which is counted twice on the right.
wider : (a b : Nat) → b + a ≤ b + suc a
wider a b = +-mono b b a (suc a) (≤-refl b) (≤-suc a a (≤-refl a))

parted : (a b c : Nat) → c ≡ b + a → c ≤ suc b + suc a
parted a b c e = ≤-suc c (b + suc a) (≤-trans c (b + a) (b + suc a) (≤-by e) (wider a b))

shared : {V : Set} (b : Bool) (t : Trie V) (a c : Nat) → bits t ≤ a + c → bits (under b t) ≤ suc a + suc c
shared b t a c p = ≤-trans (bits (under b t)) (suc (bits t)) (suc a + suc c) (under-bits b t)
  (≤-trans (bits t) (a + c) (a + suc c) p (wider c a))

put-bits  : {V : Set} (i : ID) (v : V) (t : Trie V) → bits (put i v t) ≤ length i + bits t
put-bitsᴺ : {V : Set} (w i : ID) (v : V) (m : Maybe V) (l r : Trie V) → bits (put i v (node w m l r)) ≤ length i + bits (node w m l r)
put-bits i v leaf           = ≤-refl (length i + 0)
put-bits i v (node w m l r) = put-bitsᴺ w i v m l r
put-bitsᴺ []          []          v m l r = ≤-refl (bits l + bits r)
put-bitsᴺ []          (false ∷ i) v m l r = ≤-suc (bits (put i v l) + bits r) (length i + (bits l + bits r))
  (subst (bits (put i v l) + bits r ≤_) (+-assoc (length i) (bits l) (bits r))
         (+-mono (bits (put i v l)) (length i + bits l) (bits r) (bits r) (put-bits i v l) (≤-refl (bits r))))
put-bitsᴺ []          (true ∷ i)  v m l r = ≤-suc (bits l + bits (put i v r)) (length i + (bits l + bits r))
  (subst (bits l + bits (put i v r) ≤_) (swap (bits l) (length i) (bits r))
         (+-mono (bits l) (bits l) (bits (put i v r)) (length i + bits r) (≤-refl (bits l)) (put-bits i v r)))
  where
  swap : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
  swap a b c = trans (sym (+-assoc a b c)) (trans (cong (_+ c) (+-comm a b)) (+-assoc b a c))
put-bitsᴺ (false ∷ w) []          v m l r =
  ≤-suc (length w + (bits l + bits r) + 0) (length w + (bits l + bits r)) (≤-by (+-zero (length w + (bits l + bits r))))
put-bitsᴺ (true ∷ w)  []          v m l r =
  ≤-suc (length w + (bits l + bits r)) (length w + (bits l + bits r)) (≤-refl (length w + (bits l + bits r)))
put-bitsᴺ (false ∷ w) (true ∷ i)  v m l r = parted (length w + (bits l + bits r)) (length i) (length w + (bits l + bits r) + (length i + 0))
  (trans (cong (length w + (bits l + bits r) +_) (+-zero (length i))) (+-comm (length w + (bits l + bits r)) (length i)))
put-bitsᴺ (true ∷ w)  (false ∷ i) v m l r = parted (length w + (bits l + bits r)) (length i) (length i + 0 + (length w + (bits l + bits r)))
  (cong (_+ (length w + (bits l + bits r))) (+-zero (length i)))
put-bitsᴺ (false ∷ w) (false ∷ i) v m l r = subst (λ t → bits t ≤ suc (length i) + suc (bits (node w m l r))) (sym (put-under-false i v w m l r))
  (shared false (put i v (node w m l r)) (length i) (bits (node w m l r)) (put-bitsᴺ w i v m l r))
put-bitsᴺ (true ∷ w)  (true ∷ i)  v m l r = subst (λ t → bits t ≤ suc (length i) + suc (bits (node w m l r))) (sym (put-under-true i v w m l r))
  (shared true (put i v (node w m l r)) (length i) (bits (node w m l r)) (put-bitsᴺ w i v m l r))

------------------------------------------------------------------------
-- After any decisions, in the order in which the search makes them

built : Decisions → Trie Bool
built []            = leaf
built ((i , b) ∷ δ) = put i b (built δ)

words : Decisions → Nat
words []            = 0
words ((i , _) ∷ δ) = length i + words δ

made : Decisions → Nat               -- how many updates
made []      = 0
made (_ ∷ δ) = suc (made δ)

twice : Nat → Nat
twice zero    = 0
twice (suc n) = suc (suc (twice n))

built-compact : (δ : Decisions) → Compact (built δ)
built-compact []            = tt
built-compact ((i , b) ∷ δ) = put-compact i b (built δ) (built-compact δ)

built-nodes : (δ : Decisions) → nodes (built δ) ≤ twice (made δ)
built-nodes []            = tt
built-nodes ((i , b) ∷ δ) = ≤-trans (nodes (put i b (built δ))) (2 + nodes (built δ)) (twice (made ((i , b) ∷ δ))) (put-nodes i b (built δ)) (built-nodes δ)

built-bits : (δ : Decisions) → bits (built δ) ≤ words δ
built-bits []            = tt
built-bits ((i , b) ∷ δ) = ≤-trans (bits (put i b (built δ))) (length i + bits (built δ)) (words ((i , b) ∷ δ)) (put-bits i b (built δ))
  (+-mono (length i) (length i) (bits (built δ)) (words δ) (≤-refl (length i)) (built-bits δ))
