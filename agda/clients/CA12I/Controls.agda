{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12I, the controls: the empty key, terminals inside the trie, a value put above
-- others, two sides that stay apart, and three wrong ways to keep a path.
module CA12I.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA10D.Trie
open import CA10D.Controls using (root; short; long; siblings; revisit; short-then-long)
open import CA10J.Searches using (strict; waiting)
open import CA12I.Descent
open import CA12I.Equations using (answer)

-- The state for `v`, if the key is open.
made : {V : Set} → Descent V → V → Trie V
made (found _) _ = leaf
made (open′ p) v = fill p v

------------------------------------------------------------------------
-- Keys

empty-key : (descend root (leaf {Bool}) ≡ open′ (beyond [])) × (made (descend root (leaf {Bool})) true ≡ node (just true) leaf leaf)
empty-key = refl , refl

empty-key-decided : descend root (put root true leaf) ≡ found true
empty-key-decided = refl

-- The key ends at a node that is there only because a longer key passes it. That is a
-- miss, and the longer key keeps its value below the new one.
passed-by : Trie Bool
passed-by = put long false leaf

inside : descend short passed-by ≡ open′ (under1 nothing leaf (here (node (just false) leaf leaf) leaf))
inside = refl

put-above : (at (made (descend short passed-by) true) short ≡ just true) × (at (made (descend short passed-by) true) long ≡ just false)
put-above = refl , refl

root-above : at (made (descend root passed-by) true) long ≡ just false
root-above = refl

-- The same place with a value: a hit, though the key goes on for another one.
inside-decided : (descend short short-then-long ≡ found true) × (descend long short-then-long ≡ found false)
inside-decided = refl , refl

-- Below a value: the path goes past it and keeps it.
put-below : (at (made (descend long (put short true leaf)) false) short ≡ just true) × (at (made (descend long (put short true leaf)) false) long ≡ just false)
put-below = refl , refl

------------------------------------------------------------------------
-- One path, used twice. The parent is what it was.

passed-short : Trie Bool
passed-short = put short true leaf

both-made : (at (made (descend long passed-short) false) long ≡ just false) × (at (made (descend long passed-short) true) long ≡ just true)
          × (at passed-short long ≡ nothing)
both-made = refl , refl , refl

independent : (searchBy path strict 2 siblings ≡ outcome (0 ∷ 1 ∷ 2 ∷ 3 ∷ []) exhausted)
            × (searchBy path waiting 2 siblings ≡ outcome (0 ∷ 1 ∷ 2 ∷ 3 ∷ []) exhausted)
            × (searchBy at-once strict 2 siblings ≡ outcome (0 ∷ 1 ∷ 2 ∷ 3 ∷ []) exhausted)
independent = refl , refl , refl

revisited : searchBy path strict 1 revisit ≡ outcome (0 ∷ 3 ∷ []) exhausted
revisited = refl

-- A cut on one side only.
half-cut : searchBy path strict 1 (choice short (ret 0) (choice long (ret 1) (ret 2))) ≡ outcome (0 ∷ []) cut
half-cut = refl

------------------------------------------------------------------------
-- A mutant that hands the state in which the first side ended on to the second. The key
-- itself is put right, so only what was decided BELOW the first side leaks.

leakingFrom  : {A : Set} → Nat → Trie Bool → Tree A → Outcome A × Trie Bool
leakingFromC : {A : Set} → Descent Bool → Nat → Trie Bool → ID → Tree A → Tree A → Outcome A × Trie Bool
leakingFrom n t (ret v)        = outcome (v ∷ []) exhausted , t
leakingFrom n t (choice i l r) = leakingFromC (descend i t) n t i l r
leakingFrom n t fail           = outcome [] exhausted , t
leakingFromC (found false) n       t i l r = leakingFrom n t l
leakingFromC (found true)  n       t i l r = leakingFrom n t r
leakingFromC (open′ p)     zero    t i l r = outcome [] cut , t
leakingFromC (open′ p)     (suc n) t i l r =
  let one = leakingFrom n (fill p false) l
      two = leakingFrom n (put i true (snd one)) r
  in  join (fst one) (fst two) , snd two

leaking : {A : Set} → Nat → Tree A → Outcome A
leaking n x = fst (leakingFrom n leaf x)

-- It loses an answer, and says that it is done.
leaking-loses : leaking 2 siblings ≡ outcome (0 ∷ 1 ∷ 3 ∷ []) exhausted
leaking-loses = refl

------------------------------------------------------------------------
-- A path that is kept too long. It belongs to the trie that was searched: used after
-- another decision has been made, it takes that decision back.

older : Trie Bool
older = made (descend long (leaf {Bool})) false

stale : (at (put short true leaf) short ≡ just true) × (at older short ≡ nothing)
stale = refl , refl

------------------------------------------------------------------------
-- A path that forgets what hangs beside it, and one that forgets what is below

forgetful : Path Bool → Path Bool
forgetful (here l r)     = here l r
forgetful (beyond i)     = beyond i
forgetful (under0 m p _) = under0 m (forgetful p) leaf
forgetful (under1 m _ p) = under1 m leaf (forgetful p)

shallow : Path Bool → Path Bool
shallow (here _ _)     = here leaf leaf
shallow (beyond i)     = beyond i
shallow (under0 m p r) = under0 m (shallow p) r
shallow (under1 m l p) = under1 m l (shallow p)

changed : (Path Bool → Path Bool) → Descent Bool → Descent Bool
changed f (found v) = found v
changed f (open′ p) = open′ (f p)

other : ID
other = false ∷ []

forgetful-loses : at (made (changed forgetful (descend short (put other true leaf))) false) other ≡ just true → ⊥
forgetful-loses ()

shallow-loses : at (made (changed shallow (descend short passed-by)) true) long ≡ just false → ⊥
shallow-loses ()

-- Neither can be seen in the lookup that made the path.
unseen : (answer (changed forgetful (descend short (put other true leaf))) ≡ at (put other true leaf) short)
       × (answer (changed shallow (descend short passed-by)) ≡ at passed-by short)
unseen = refl , refl
