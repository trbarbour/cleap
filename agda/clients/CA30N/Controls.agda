{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30N, closed cases with results written by hand. The second tree is CA27M's: `c`, then
-- `y` on its left. It has five nodes and three answers. Below `c` on the left four nodes are
-- visited and there are two answers.
module CA30N.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (Stream ; yield ; done)
open import CA20L.Priced using (priced)
open import CA23R.Routes using (going-on)
open import CA27M.Controls using (a ; b ; c ; d ; y ; second ; in-each-other ; all-eleven)
open import CA27M.Live using (waiting ; alive ; refused)
open import CA29M.Making
open import CA29M.Scoped using (Event ; found ; has-keys ; no-keys ; made ; no-place ; no-work ; released ; only)
open import CA29M.Tally using (highest ; spent)
open import CA30N.Balance using (first-notes)
open import CA30N.Both
open import CA30N.Session

on-each : Nat → Nat → Nat → Decisions → Tree Nat → Tree Nat → Stream (Event (Nat × Nat))
on-each l w n δ t u = Limited.limited (going-on ret) l w n δ t u

-- What happens to the accounts, and a mark where a pair comes
data Note : Set where
  pair-here : Note
  a-note    : Event ⊥ → Note

notes : {C : Set} → Stream (Event C) → List Note
notes (yield (found _) s)      = pair-here ∷ notes s
notes (yield (has-keys k) s)   = a-note (has-keys k) ∷ notes s
notes (yield (no-keys k) s)    = a-note (no-keys k) ∷ notes s
notes (yield (made k v) s)     = a-note (made k v) ∷ notes s
notes (yield (no-place k v) s) = a-note (no-place k v) ∷ notes s
notes (yield (no-work k v) s)  = a-note (no-work k v) ∷ notes s
notes (yield (released k) s)   = a-note (released k) ∷ notes s
notes (done _)                 = []

only-accounts : List Note → List (Event ⊥)
only-accounts []                = []
only-accounts (pair-here ∷ ns)  = only-accounts ns
only-accounts (a-note e ∷ ns)   = e ∷ only-accounts ns

in-list : {C : Set} → Stream C → List C × Status
in-list (yield x s) = x ∷ fst (in-list s) , snd (in-list s)
in-list (done p)    = [] , p

------------------------------------------------------------------------
-- 1. Both limits. The first success is outside `c`, the next two are below its left side, one is on its right side, and the last is
--    outside again.

of : (places work : Nat) → Stream (Event (Nat × Nat))
of l w = on-each l w 9 [] in-each-other second

accounts : (places work : Nat) → List (Event ⊥)
accounts l w = only-accounts (notes (of l w))

-- Three pairs come before anything is paid. The keys cost five visits, the record of `c` four, the one of its other side two and the
-- outer one five.
all-notes : notes (of 9 99) ≡
  pair-here ∷ pair-here ∷ pair-here ∷ a-note (has-keys 5) ∷ a-note (made 2 4) ∷ pair-here ∷ pair-here ∷ pair-here ∷ pair-here ∷ a-note (released 2)
  ∷ a-note (made 1 2) ∷ pair-here ∷ a-note (released 1) ∷ a-note (made 3 5) ∷ pair-here ∷ pair-here ∷ pair-here ∷ a-note (released 3) ∷ []
all-notes = refl

-- Three places are enough, because each record is gone before the next one is made. Sixteen visits are just enough.
just-enough : (accounts 3 16 ≡ accounts 9 99) × ((highest 0 (of 3 16) ≡ 3) × (spent (of 3 16) ≡ 16))
just-enough = refl , refl , refl

-- One place short: the last record is given up at its third answer, all five visits stay paid, and its places are free again.
one-place-short : (accounts 2 16 ≡ has-keys 5 ∷ made 2 4 ∷ released 2 ∷ made 1 2 ∷ released 1 ∷ no-place 2 5 ∷ []) × ((highest 0 (of 2 16) ≡ 2) × (spent (of 2 16) ≡ 16))
one-place-short = refl , refl , refl

-- One visit short: the last node isn't visited.
one-visit-short : (accounts 3 15 ≡ has-keys 5 ∷ made 2 4 ∷ released 2 ∷ made 1 2 ∷ released 1 ∷ no-work 2 4 ∷ []) × (spent (of 3 15) ≡ 15)
one-visit-short = refl , refl

-- No place: a record without places is given up at its first answer. Work isn't paid back.
no-places : accounts 0 99 ≡ has-keys 5 ∷ no-place 0 3 ∷ no-place 0 2 ∷ no-place 0 3 ∷ []
no-places = refl

keys-too-dear : (accounts 9 4 ≡ no-keys 4 ∷ []) × ((accounts 9 0 ≡ no-keys 0 ∷ []) × (accounts 9 5 ≡ has-keys 5 ∷ []))
keys-too-dear = refl , refl , refl

same-pairs : ((in-list (only (of 9 99)) ≡ (all-eleven , exhausted)) × (in-list (only (of 2 16)) ≡ (all-eleven , exhausted)))
           × ((in-list (only (of 3 15)) ≡ (all-eleven , exhausted)) × ((in-list (only (of 0 99)) ≡ (all-eleven , exhausted)) × (in-list (only (of 9 4)) ≡ (all-eleven , exhausted))))
same-pairs = (refl , refl) , refl , refl , refl

-- An outer record with an inner one: places for both, and a parent that fills them all
outer-first : Tree Nat
outer-first = choice a (ret 0) (choice b (ret 4) (choice c (choice d (ret 1) (ret 2)) (ret 3)))

nested : (only-accounts (notes (on-each 5 99 9 [] outer-first second)) ≡ has-keys 5 ∷ made 3 5 ∷ made 2 4 ∷ released 2 ∷ made 1 2 ∷ released 1 ∷ released 3 ∷ [])
       × ((highest 0 (on-each 5 99 9 [] outer-first second) ≡ 5) × (only-accounts (notes (on-each 3 99 9 [] outer-first second)) ≡ has-keys 5 ∷ made 3 5 ∷ no-place 0 3 ∷ no-place 0 2 ∷ released 3 ∷ []))
nested = refl , refl , refl

-- The caller's decisions and a cut
decided-before : in-list (only (on-each 9 99 9 ((c , true) ∷ []) in-each-other second)) ≡ ((0 , 12) ∷ (3 , 12) ∷ (9 , 12) ∷ [] , exhausted)
decided-before = refl

still-cut : in-list (only (on-each 9 99 2 [] in-each-other second)) ≡ ((9 , 12) ∷ [] , cut)
still-cut = refl

------------------------------------------------------------------------
-- 2. A reader who stops. After five notes or pairs the keys and one record are paid, and the record is alive.

stopped : (spent (first-notes 5 (of 9 99)) ≡ 9) × ((highest 0 (first-notes 5 (of 9 99)) ≡ 2) × (spent (first-notes 3 (of 9 99)) ≡ 0))
stopped = refl , refl , refl

------------------------------------------------------------------------
-- 3. CHARGING COMES FIRST. Without work no node is looked at, whatever the tree is, and without a place no answer is written down. `t` and `x` are
--    any tree and any value, and Agda computes the results without knowing them.

module _ {B X : Set} (f : Decisions → B → X) (n k : Nat) (own δ : Decisions) where

  no-node-looked-at : (p : Nat) (t : Tree B) → make f p 0 n k own δ t ≡ no-work p
  no-node-looked-at p t = refl

  no-answer-kept : (w : Nat) (x : B) → make f 0 (suc w) n k own δ (ret x) ≡ no-place w
  no-answer-kept w x = refl

  -- One unit pays for an open split, and neither side is looked at.
  split-only : (p : Nat) (i : ID) (l r : Tree B) → make f p 1 (suc n) k own [] (choice i l r) ≡ no-work p
  split-only p i l r = refl

------------------------------------------------------------------------
-- 4. The question isn't asked where the answer is of no use: `ks` is any list.

unasked : (ks : List ID) (i : ID) → (asked {B = Nat} 0 waiting ks i ≡ true) × (asked {B = Nat} 0 refused ks i ≡ true)
unasked ks i = refl , refl

-- With a record in scope it is, even without work: `b` is another key, and the record serves on.
asked-for-the-record : (asked 0 (alive 0 (priced {X = Decisions × Nat} [] 0)) (c ∷ []) b ≡ false) × (asked {B = Nat} 1 waiting (c ∷ []) b ≡ false)
asked-for-the-record = refl , refl

------------------------------------------------------------------------
-- 5. A CHANGED TREE UNDER THE SAME KEYS. `changed` has the keys of `second` in the same places, and other answers. `grown` has one key
--    more. The client is started by hand with what was found for `second`.

changed grown : Tree Nat
changed = choice c (choice y (ret 20) (ret 21)) (ret 22)
grown   = choice c (choice y (ret 10) (ret 11)) (choice d (ret 12) (ret 13))

keys-of-second : Known-keys 9 [] second
keys-of-second = known-keys second (y ∷ c ∷ []) refl refl

-- What a cache would hand over that goes by the keys, or by a name that didn't change
stale : Tree Nat → Tree Nat → List (Nat × Nat) × Status
stale u t = in-list (only (Limited.Run.run-from (going-on ret) 9 9 [] u (ready second (y ∷ c ∷ []) tt 99 9 waiting) t))

fresh : Tree Nat → Tree Nat → List (Nat × Nat) × Status
fresh u t = in-list (only (on-each 9 99 9 [] t u))

one-pair : Tree Nat
one-pair = choice c fail (ret 1)

old-answers : (stale changed one-pair ≡ ((1 , 12) ∷ [] , exhausted)) × (fresh changed one-pair ≡ ((1 , 22) ∷ [] , exhausted))
old-answers = refl , refl

lost-answer : (stale grown one-pair ≡ ((1 , 12) ∷ [] , exhausted)) × (fresh grown one-pair ≡ ((1 , 12) ∷ (1 , 13) ∷ [] , exhausted))
lost-answer = refl , refl

-- For the tree that they belong to the keys save their five visits, and the first success is served from a record.
carried : (only-accounts (notes (carried-on 9 99 9 [] second (going-on ret) (just keys-of-second) in-each-other)) ≡
            made 3 5 ∷ made 2 4 ∷ released 2 ∷ made 1 2 ∷ released 1 ∷ released 3 ∷ [])
        × (in-list (only (carried-on 9 99 9 [] second (going-on ret) (just keys-of-second) in-each-other)) ≡ (all-eleven , exhausted))
carried = refl , refl

-- By names: `false` is `second`, and `true` is `changed`.
same-bool : (x z : Bool) → Decided (x ≡ z)
same-bool false false = inl refl
same-bool false true  = inr λ ()
same-bool true  false = inr λ ()
same-bool true  true  = inl refl

by-name : Bool → Tree Nat
by-name false = second
by-name true  = changed

open Named same-bool by-name 9 []

memory : Remembered
memory = remembered false keys-of-second

used-or-not : (for-name false memory ≡ just keys-of-second) × (for-name true memory ≡ nothing)
used-or-not = refl , refl

-- After the mismatch the call finds its own keys, and its replies are those of the new tree.
found-again : (in-list (only (carried-on 9 99 9 [] (by-name true) (going-on ret) (for-name true memory) one-pair)) ≡ ((1 , 22) ∷ [] , exhausted))
            × (only-accounts (notes (carried-on 9 99 9 [] (by-name true) (going-on ret) (for-name true memory) in-each-other)) ≡ accounts 9 99)
found-again = refl , refl
