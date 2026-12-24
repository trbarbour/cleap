{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11C, the theorem: with compressed paths the search returns the same outcome as
-- with the list. The same answers in the same order, and the same status, for every
-- tree and every fuel, so also where it is cut.
module CA11C.Agreement where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import CA10D.Agreement using (newest; decided-newest)
open import CA11C.Compressed

------------------------------------------------------------------------
-- One bit more before the label of a trie's first node

under : {V : Set} → Bool → Trie V → Trie V
under b leaf           = leaf
under b (node w m l r) = node (b ∷ w) m l r

-- Such a trie knows nothing of the empty key and of keys that begin with the other bit,
-- and below its own bit it is as before.
under-empty : {V : Set} (b : Bool) (t : Trie V) → at (under b t) [] ≡ nothing
under-empty b     leaf           = refl
under-empty false (node _ _ _ _) = refl
under-empty true  (node _ _ _ _) = refl

under-false : {V : Set} (t : Trie V) (j : ID) → at (under false t) (false ∷ j) ≡ at t j
under-false leaf           j = refl
under-false (node _ _ _ _) j = refl

under-true : {V : Set} (t : Trie V) (j : ID) → at (under true t) (true ∷ j) ≡ at t j
under-true leaf           j = refl
under-true (node _ _ _ _) j = refl

under-false-other : {V : Set} (t : Trie V) (j : ID) → at (under false t) (true ∷ j) ≡ nothing
under-false-other leaf           j = refl
under-false-other (node _ _ _ _) j = refl

under-true-other : {V : Set} (t : Trie V) (j : ID) → at (under true t) (false ∷ j) ≡ nothing
under-true-other leaf           j = refl
under-true-other (node _ _ _ _) j = refl

-- An update passes a bit that the label and the key share, however they meet after it.
put-under-false : {V : Set} (i : ID) (v : V) (w : ID) (m : Maybe V) (l r : Trie V)
                → put (false ∷ i) v (node (false ∷ w) m l r) ≡ under false (put i v (node w m l r))
put-under-false i v w m l r with meet w i
... | same           = refl
... | beyond false _ = refl
... | beyond true  _ = refl
... | inside false _ = refl
... | inside true  _ = refl
... | apart false _ _ = refl
... | apart true  _ _ = refl

put-under-true : {V : Set} (i : ID) (v : V) (w : ID) (m : Maybe V) (l r : Trie V)
               → put (true ∷ i) v (node (true ∷ w) m l r) ≡ under true (put i v (node w m l r))
put-under-true i v w m l r with meet w i
... | same           = refl
... | beyond false _ = refl
... | beyond true  _ = refl
... | inside false _ = refl
... | inside true  _ = refl
... | apart false _ _ = refl
... | apart true  _ _ = refl

------------------------------------------------------------------------
-- What an update changes, by the runtime's own test of identities. No premise on the
-- keys: one may be empty, begin the other, or differ in the last bit only.

at-single : {V : Set} (i : ID) (v : V) (j : ID) → at (node i (just v) leaf leaf) j ≡ newest (sameID j i) v nothing
at-single []          v []          = refl
at-single []          v (false ∷ j) = refl
at-single []          v (true ∷ j)  = refl
at-single (false ∷ i) v []          = refl
at-single (true ∷ i)  v []          = refl
at-single (false ∷ i) v (false ∷ j) = at-single i v j
at-single (false ∷ i) v (true ∷ j)  = refl
at-single (true ∷ i)  v (false ∷ j) = refl
at-single (true ∷ i)  v (true ∷ j)  = at-single i v j

at-put  : {V : Set} (i : ID) (v : V) (t : Trie V) (j : ID) → at (put i v t) j ≡ newest (sameID j i) v (at t j)
at-putᴺ : {V : Set} (w i : ID) (v : V) (m : Maybe V) (l r : Trie V) (j : ID)
        → at (put i v (node w m l r)) j ≡ newest (sameID j i) v (at (node w m l r) j)
at-put i v leaf           j = at-single i v j
at-put i v (node w m l r) j = at-putᴺ w i v m l r j

-- The label ends here.
at-putᴺ []          []          v m l r []          = refl
at-putᴺ []          []          v m l r (false ∷ j) = refl
at-putᴺ []          []          v m l r (true ∷ j)  = refl
at-putᴺ []          (false ∷ i) v m l r []          = refl
at-putᴺ []          (false ∷ i) v m l r (false ∷ j) = at-put i v l j
at-putᴺ []          (false ∷ i) v m l r (true ∷ j)  = refl
at-putᴺ []          (true ∷ i)  v m l r []          = refl
at-putᴺ []          (true ∷ i)  v m l r (false ∷ j) = refl
at-putᴺ []          (true ∷ i)  v m l r (true ∷ j)  = at-put i v r j
-- The key ends inside the label.
at-putᴺ (false ∷ w) []          v m l r []          = refl
at-putᴺ (false ∷ w) []          v m l r (false ∷ j) = refl
at-putᴺ (false ∷ w) []          v m l r (true ∷ j)  = refl
at-putᴺ (true ∷ w)  []          v m l r []          = refl
at-putᴺ (true ∷ w)  []          v m l r (false ∷ j) = refl
at-putᴺ (true ∷ w)  []          v m l r (true ∷ j)  = refl
-- They disagree.
at-putᴺ (false ∷ w) (true ∷ i)  v m l r []          = refl
at-putᴺ (false ∷ w) (true ∷ i)  v m l r (false ∷ j) = refl
at-putᴺ (false ∷ w) (true ∷ i)  v m l r (true ∷ j)  = at-single i v j
at-putᴺ (true ∷ w)  (false ∷ i) v m l r []          = refl
at-putᴺ (true ∷ w)  (false ∷ i) v m l r (false ∷ j) = at-single i v j
at-putᴺ (true ∷ w)  (false ∷ i) v m l r (true ∷ j)  = refl
-- They share a bit.
at-putᴺ (false ∷ w) (false ∷ i) v m l r []          = trans (cong (λ t → at t []) (put-under-false i v w m l r)) (under-empty false (put i v (node w m l r)))
at-putᴺ (false ∷ w) (false ∷ i) v m l r (false ∷ j) =
  trans (cong (λ t → at t (false ∷ j)) (put-under-false i v w m l r)) (trans (under-false (put i v (node w m l r)) j) (at-putᴺ w i v m l r j))
at-putᴺ (false ∷ w) (false ∷ i) v m l r (true ∷ j)  =
  trans (cong (λ t → at t (true ∷ j)) (put-under-false i v w m l r)) (under-false-other (put i v (node w m l r)) j)
at-putᴺ (true ∷ w)  (true ∷ i)  v m l r []          = trans (cong (λ t → at t []) (put-under-true i v w m l r)) (under-empty true (put i v (node w m l r)))
at-putᴺ (true ∷ w)  (true ∷ i)  v m l r (false ∷ j) =
  trans (cong (λ t → at t (false ∷ j)) (put-under-true i v w m l r)) (under-true-other (put i v (node w m l r)) j)
at-putᴺ (true ∷ w)  (true ∷ i)  v m l r (true ∷ j)  =
  trans (cong (λ t → at t (true ∷ j)) (put-under-true i v w m l r)) (trans (under-true (put i v (node w m l r)) j) (at-putᴺ w i v m l r j))

------------------------------------------------------------------------
-- States are related when all lookups are equal

infix 4 _≃_
_≃_ : Trie Bool → Decisions → Set
t ≃ δ = (j : ID) → at t j ≡ decided j δ

start : leaf ≃ []
start j = refl

-- One update on both sides, at any key and with any value.
extend : (t : Trie Bool) (δ : Decisions) → t ≃ δ → (i : ID) (b : Bool) → put i b t ≃ ((i , b) ∷ δ)
extend t δ s i b j =
  trans (at-put i b t j) (trans (cong (newest (sameID j i) b) (s j)) (sym (decided-newest i b δ j)))

-- At a choice that is still open: each side has its own successor, related to the
-- list's for that side. Both come from the parent's relation, and neither from the other.
left-successor : (t : Trie Bool) (δ : Decisions) → t ≃ δ → (i : ID) → put i false t ≃ ((i , false) ∷ δ)
left-successor t δ s i = extend t δ s i false

right-successor : (t : Trie Bool) (δ : Decisions) → t ≃ δ → (i : ID) → put i true t ≃ ((i , true) ∷ δ)
right-successor t δ s i = extend t δ s i true

------------------------------------------------------------------------
-- Equal outcomes

private
  both-sides : {A : Set} {a b c d : Outcome A} → a ≡ b → c ≡ d → join a c ≡ join b d
  both-sides refl refl = refl

agrees  : {A : Set} (n : Nat) {t : Trie Bool} {δ : Decisions} → t ≃ δ → (x : Tree A) → searchFrom n t x ≡ search n δ x
agreesC : {A : Set} (m : Maybe Bool) (n : Nat) {t : Trie Bool} {δ : Decisions} → t ≃ δ → (i : ID) (l r : Tree A)
        → searchFromC m n t i l r ≡ searchC m n δ i l r
agrees n s (ret v) = refl
agrees n s fail    = refl
agrees n {t} {δ} s (choice i l r) =
  trans (cong (λ m → searchFromC m n t i l r) (s i)) (agreesC (decided i δ) n s i l r)
agreesC (just false) n       s i l r = agrees n s l
agreesC (just true)  n       s i l r = agrees n s r
agreesC nothing      zero    s i l r = refl
agreesC nothing      (suc n) {t} {δ} s i l r = both-sides (agrees n {put i false t} (left-successor t δ s i) l) (agrees n {put i true t} (right-successor t δ s i) r)

waits  : {A : Set} (n : Nat) {t : Trie Bool} {δ : Decisions} → t ≃ δ → (x : Tree A) → waitingFrom n t x ≡ search n δ x
waitsC : {A : Set} (m : Maybe Bool) (n : Nat) {t : Trie Bool} {δ : Decisions} → t ≃ δ → (i : ID) (l r : Tree A)
       → waitingFromC m n t i l r ≡ searchC m n δ i l r
waits n s (ret v) = refl
waits n s fail    = refl
waits n {t} {δ} s (choice i l r) = trans (cong (λ m → waitingFromC m n t i l r) (s i)) (waitsC (decided i δ) n s i l r)
waitsC (just false) n       s i l r = waits n s l
waitsC (just true)  n       s i l r = waits n s r
waitsC nothing      zero    s i l r = refl
waitsC nothing      (suc n) {t} {δ} s i l r = both-sides (waits n {put i false t} (left-successor t δ s i) l) (waits n {put i true t} (right-successor t δ s i) r)

same-outcome : {A : Set} (n : Nat) (x : Tree A) → searchᶜ n x ≡ search n [] x
same-outcome n = agrees n {leaf} start

same-waiting : {A : Set} (n : Nat) (x : Tree A) → waitingᶜ n x ≡ search n [] x
same-waiting n = waits n {leaf} start
