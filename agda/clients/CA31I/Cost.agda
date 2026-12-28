{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31I, the steps along names to make an index again, counted as in CA30I with every write made.
-- One way back from a place writes the first decisions and the choices, and no others. A state that was
-- kept writes nothing. So the price of a return grows with the history, and is paid at each one.
module CA31I.Cost where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Decisions ; sameID ; _≤_)
open import CA10C.Polynomials using (+-zero ; +-assoc ; +-comm)
open import CA11C.Compressed using (Trie ; at ; put)
open import CA11C.Size using (+-mono)
open import CA15E.Assignments using (same-key)
open import CA19B.Plan using (Plan ; block ; split ; Route)
open import CA27D.Cost using (written ; written-≤)
open import CA29C.Cost using (twice-long)
open import CA30I.Cost using (making)
open import CA30I.Known
open import CA30I.Reader using (Ready)
open import CA31I.Exact using (Whenever)
open import CA31I.Place

private variable
  A : Set
  δ : Decisions

------------------------------------------------------------------------
-- The writes of `down` for the side that is taken. Nothing where there is no block.

one-write : Nat → Maybe Nat → Maybe Nat
one-write w nothing  = nothing
one-write w (just k) = just (w + k)

along  : Trie Bool → Plan A → Route → Maybe Nat
alongC : Maybe Bool → Trie Bool → ID → Plan A → Plan A → Route → Maybe Nat
alongT : Bool → Bool → Trie Bool → ID → Plan A → Plan A → Route → Maybe Nat
along T (block _ _ _ _) []      = just 0
along T (block _ _ _ _) (_ ∷ _) = nothing
along T (split i p q)   π       = alongC (at T i) T i p q π
alongC (just false) T i p q π             = along T p π
alongC (just true)  T i p q π             = along T q π
alongC nothing      T i p q []            = nothing
alongC nothing      T i p q ((j , b) ∷ π) = alongT (sameID i j) b T i p q π
alongT false b     T i p q π = nothing
alongT true  false T i p q π = one-write (written T i) (along (put i false T) p π)
alongT true  true  T i p q π = one-write (written T i) (along (put i true T) q π)

-- It counts the ways that `down` goes, and no others.
is-there : {X : Set} → Maybe X → Bool
is-there nothing  = false
is-there (just _) = true

counts-down : (t : Nat) (K : Kept δ) (p : Plan A) (π : Route) (rs : List (Ready A)) → is-there (down t K p π rs) ≡ is-there (along (trie K) p π)
counts-down t K (block _ _ _ _) []      rs = refl
counts-down t K (block _ _ _ _) (_ ∷ _) rs = refl
counts-down t K (split i p q)   π       rs = by (at (trie K) i) π
  where
  still-there : (w : Nat) (m : Maybe Nat) → is-there (one-write w m) ≡ is-there m
  still-there w nothing  = refl
  still-there w (just _) = refl
  by : (d : Maybe Bool) (π : Route) → is-there (downC d t K i p q π rs) ≡ is-there (alongC d (trie K) i p q π)
  by (just false) π             = counts-down t K p π rs
  by (just true)  π             = counts-down t K q π rs
  by nothing      []            = refl
  by nothing      ((j , b) ∷ π) = same (sameID i j) b
    where
    same : (c b : Bool) → is-there (turn c b t K i p q π rs) ≡ is-there (alongT c b (trie K) i p q π)
    same false b     = refl
    same true  false = trans (counts-down (suc t) (extend K i false) p π _) (sym (still-there _ (along (put i false (trie K)) p π)))
    same true  true  = trans (counts-down (suc t) (extend K i true) q π rs) (sym (still-there _ (along (put i true (trie K)) q π)))

-- A RETURN WRITES THE FIRST DECISIONS AND THE CHOICES, each once: as much as an index of all of them.
return-writes : (δ : Decisions) (p : Plan A) (π : Route) → Whenever (λ k → making δ + k ≡ making (onto π δ)) (along (known δ) p π)
return-writes δ (block _ _ _ _) []      = +-zero (making δ)
return-writes δ (block _ _ _ _) (_ ∷ _) = tt
return-writes δ (split i p q)   π       = by (at (known δ) i) π
  where
  by : (d : Maybe Bool) (π : Route) → Whenever (λ k → making δ + k ≡ making (onto π δ)) (alongC d (known δ) i p q π)
  by (just false) π             = return-writes δ p π
  by (just true)  π             = return-writes δ q π
  by nothing      []            = tt
  by nothing      ((j , b) ∷ π) = same (sameID i j) b refl
    where
    w = written (known δ) i
    more : (π′ : Route) (m : Maybe Nat) → Whenever (λ k → (w + making δ) + k ≡ making (onto π′ δ)) m → Whenever (λ k → making δ + k ≡ making (onto π′ δ)) (one-write w m)
    more π′ nothing  _ = tt
    more π′ (just k) h = trans (trans (sym (+-assoc (making δ) w k)) (cong (_+ k) (+-comm (making δ) w))) h
    same : (c b : Bool) → sameID i j ≡ c → Whenever (λ k → making δ + k ≡ making (onto ((j , b) ∷ π) δ)) (alongT c b (known δ) i p q π)
    same false b     h = tt
    same true  false h = subst (λ j → Whenever (λ k → making δ + k ≡ making (onto ((j , false) ∷ π) δ)) (one-write w (along (put i false (known δ)) p π))) (same-key i j h)
      (more ((i , false) ∷ π) (along (put i false (known δ)) p π) (return-writes ((i , false) ∷ δ) p π))
    same true  true  h = subst (λ j → Whenever (λ k → making δ + k ≡ making (onto ((j , true) ∷ π) δ)) (one-write w (along (put i true (known δ)) q π))) (same-key i j h)
      (more ((i , true) ∷ π) (along (put i true (known δ)) q π) (return-writes ((i , true) ∷ δ) q π))

-- At most two steps for each bit of the names, however the names are related
lengths : Decisions → Nat
lengths []            = 0
lengths ((i , _) ∷ δ) = twice-long i + lengths δ

making-≤ : (δ : Decisions) → making δ ≤ lengths δ
making-≤ []            = tt
making-≤ ((i , b) ∷ δ) = +-mono (written (known δ) i) (twice-long i) (making δ) (lengths δ) (written-≤ (known δ) i) (making-≤ δ)

-- Several returns, to blocks with these choices
returns : Decisions → List Route → Nat
returns δ []       = 0
returns δ (π ∷ πs) = making (onto π δ) + returns δ πs
