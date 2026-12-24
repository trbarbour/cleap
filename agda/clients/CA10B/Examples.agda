{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10B: the outcomes predicted by hand, the generated queries of step CA8
-- searched right-first, and why such a run can't have CA8's whole certificate.
module CA10B.Examples where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Link.Statement using (SameBag)
open import Meaning.Demand using (Val; _yields_)
open import Meaning.Answers using (results)
open import Search.Certificate using (Certificate; this-run; source)
open import Search.Programs
open import Search.Sources using (source-of)
open import Search.UpTo using (translation-of; certified)
open import CA10B.Provider
open import CA10B.Reader
open import CA10B.Mirror
open import CA10B.Link

------------------------------------------------------------------------
-- Trees written by hand. Their identities are apart unless a test shares them.

i j k : ID
i = []
j = false ∷ []
k = true ∷ []

-- Failure, alone and as a child.
_ : searchᴿ {Nat} 0 [] fail ≡ outcome [] exhausted
_ = refl
_ : searchᴿ 1 [] (choice i (ret 0) fail) ≡ outcome (0 ∷ []) exhausted
_ = refl

-- A decision made before is followed at no cost, to the child that it names.
_ : searchᴿ 0 ((i , false) ∷ []) (choice i (ret 0) (ret 1)) ≡ outcome (0 ∷ []) exhausted
_ = refl
_ : searchᴿ 0 ((i , true) ∷ []) (choice i (ret 0) (ret 1)) ≡ outcome (1 ∷ []) exhausted
_ = refl

-- An open choice without fuel is cut.
_ : searchᴿ 0 [] (choice i (ret 0) (ret 1)) ≡ outcome [] cut
_ = refl
_ : searchᴿ 0 ((j , false) ∷ []) (choice i (ret 0) (ret 1)) ≡ outcome [] cut
_ = refl

-- Three levels on the left of the right child, one on the left child. With fuel 2
-- the deepest choice is cut and the answers on both sides of it are kept.
uneven : Tree Nat
uneven = choice i (choice j (ret 0) (ret 1)) (choice k (choice (false ∷ k) (ret 2) (ret 3)) (ret 4))

_ : searchᴿ 1 [] uneven ≡ outcome [] cut
_ = refl
_ : searchᴿ 2 [] uneven ≡ outcome (4 ∷ 1 ∷ 0 ∷ []) cut
_ = refl
_ : search 2 [] uneven ≡ outcome (0 ∷ 1 ∷ 4 ∷ []) cut
_ = refl
_ : searchᴿ 3 [] uneven ≡ outcome (4 ∷ 3 ∷ 2 ∷ 1 ∷ 0 ∷ []) exhausted
_ = refl

-- The labels on the cut run: 4 is right, right; 1 is left, right.
_ : readᴿ 2 [] uneven {- 4 -} (inl refl) ≡ inr (inr refl)
_ = refl
_ : readᴿ 2 [] uneven {- 1 -} (inr (inl refl)) ≡ inl (inr refl)
_ = refl
_ : to (mirror 2 [] uneven) {- 4, last -} (inr (inr (inl refl))) ≡ inl refl
_ = refl

-- One choice met again below itself follows the decision of its own path. Neither
-- child sees what the other one decided. The numbers are 2·first + second bit.
shared : Tree Nat
shared = choice i (choice i (ret 0) (ret 1)) (choice i (ret 2) (ret 3))

_ : searchᴿ 1 [] shared ≡ outcome (3 ∷ 0 ∷ []) exhausted
_ = refl

-- The same choice below another one is decided on each side for itself.
shared-below : Tree Nat
shared-below = choice j (choice i (ret 0) (ret 1)) (choice i (ret 2) (ret 3))

_ : searchᴿ 2 [] shared-below ≡ outcome (3 ∷ 2 ∷ 1 ∷ 0 ∷ []) exhausted
_ = refl
_ : searchᴿ 1 ((i , true) ∷ []) shared-below ≡ outcome (3 ∷ 1 ∷ []) exhausted
_ = refl

-- Equal values at distinct occurrences. The two lists are equal, and the front of
-- one is the left occurrence, that of the other the right one.
twice : Tree Nat
twice = choice i (ret 0) (ret 0)

twice-lists : answers (searchᴿ 1 [] twice) ≡ answers (search 1 [] twice)
twice-lists = refl

twice-front : (readᴿ 1 [] twice (inl refl) ≡ inr refl) × (sound 1 [] twice (inl refl) ≡ inl refl)
twice-front = refl , refl

------------------------------------------------------------------------
-- The generated queries of step CA8

resultᴿ : (q : Query) → Nat → Outcome (Val (type q))
resultᴿ q fuel = searchᴿ fuel [] (tree q)

_ : resultᴿ (up-to 0) 0 ≡ outcome (0 ∷ []) exhausted
_ = refl
_ : resultᴿ (up-to 2) 0 ≡ outcome [] cut
_ = refl
_ : resultᴿ (up-to 2) 1 ≡ outcome (2 ∷ []) cut
_ = refl
_ : resultᴿ (up-to 2) 2 ≡ outcome (0 ∷ 1 ∷ 2 ∷ []) exhausted
_ = refl
_ : resultᴿ two-zeros 1 ≡ outcome ((0 , 0) ∷ (0 , 0) ∷ []) exhausted
_ = refl

-- At every number, fuel and value: the source derivation behind a position, and
-- after exhaustion the bag of the source and that of CA8.
found : (q : Query) (n : Nat) {v : Val (type q)} → v ∈ answers (resultᴿ q n) → _yields_ {type q} (source-of q) v
found q n = foundᴿ {type q} {source-of q} {tree q} (translation-of q) n

as-source : (q : Query) (n : Nat) → Exhausted (status (resultᴿ q n)) → SameBag (answers (resultᴿ q n)) (results (source-of q))
as-source q n = bag-of-source {type q} {source-of q} {tree q} (translation-of q) n

as-ca8 : (q : Query) (n k : Nat) → Exhausted (status (resultᴿ q n)) → Exhausted (status (result q k))
       → SameBag (answers (resultᴿ q n)) (answers (result q k))
as-ca8 q n k = bag-of-ca8 {type q} {source-of q} {tree q} (translation-of q) n (certified q k)

------------------------------------------------------------------------
-- An exhausted run with another list. `this-run` asks that the result BE that of
-- the left-first search. At no fuel does that one list 0 first, so CA8's record is
-- empty here, although each of its other facts has a counterpart in CA10B.Link.

unequal : answers (resultᴿ (up-to 2) 2) ≡ answers (result (up-to 2) 2) → ⊥
unequal ()

never-this-run : (n : Nat) → resultᴿ (up-to 2) 2 ≡ search n [] (tree (up-to 2)) → ⊥
never-this-run zero          ()
never-this-run (suc zero)    ()
never-this-run (suc (suc n)) ()

no-certificate : (n : Nat) → Certificate {type (up-to 2)} (source-of (up-to 2)) (tree (up-to 2)) n (resultᴿ (up-to 2) 2) → ⊥
no-certificate n c = never-this-run n (this-run c)

-- Where the lists happen to be equal, `this-run` holds, and it says nothing about
-- occurrences: the reader of this step gives the front the other source derivation.
same-list : resultᴿ two-zeros 1 ≡ result two-zeros 1
same-list = refl

other-occurrence : found two-zeros 1 (inl refl) ≡ source (certified two-zeros 1) (inl refl) → ⊥
other-occurrence = other-sourceᴿ {type two-zeros} {source-of two-zeros} {tree two-zeros} (translation-of two-zeros) 1
  {0 , 0} (inl refl) (inl refl) λ ()
