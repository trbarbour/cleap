{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10J: CA10B's right-first search as a second provider of CA10A's `Answers`,
-- for any linked program, any fuel and any value. Its evidence is its own reader and
-- its own exactness. Nothing of the left-first search is used until the two are compared.
module CA10J.RightFirst where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Meaning.Demand using (Val; _yields_)
open import Search.Certificate using (certificate)
open import CA9C.Observers using (Monoid; Commutative; fold)
open import CA10A.Answers
open import CA10A.Provider
open import CA10A.FromSearch using (from-certificate; certificate-follows)
open import CA10A.Scores using (one-score)
open import CA10B.Provider
open import CA10B.Reader
open import CA10B.Mirror
import CA10B.Link as B
open import CA10J.Linked

module _ (p : Linked) (n : Nat) where

  leftward rightward : Outcome (Val (ty p))
  leftward  = search n [] (shape p)
  rightward = searchᴿ n [] (shape p)

  left-first : Answers {ty p} (source p) leftward
  left-first = from-certificate (certificate (shape p) (link p) n)

  right-first : Answers {ty p} (source p) rightward
  right-first = introduce (link p) (readᴿ n [] (shape p)) (read-onceᴿ n [] (shape p))
    (λ x → exactᴿ n [] (shape p) x) (λ x → exact-readᴿ n [] (shape p) x)

  -- The separate law: each certificate reads positions as its own search does, through
  -- the one translation. So neither is a rearranged one (CA10A.Controls.swapped-strays).
  left-follows : Follows left-first (link p) (sound n [] (shape p))
  left-follows = certificate-follows (certificate (shape p) (link p) n)

  right-follows : Follows right-first (link p) (readᴿ n [] (shape p))
  right-follows = introduce-follows (link p) (readᴿ n [] (shape p)) (read-onceᴿ n [] (shape p))
    (λ x → exactᴿ n [] (shape p) x) (λ x → exact-readᴿ n [] (shape p) x)

  -- The reader is the one that CA10B exports.
  reads-as-exported : {v : Val (ty p)} (m : v ∈ answers rightward) → founded right-first m ≡ B.foundᴿ {ty p} {source p} {shape p} (link p) n m
  reads-as-exported m = refl

------------------------------------------------------------------------
-- The completed bag, at any two budgets that finish

module _ (p : Linked) (n k : Nat) (x : Exhausted (status (leftward p n))) (y : Exhausted (status (rightward p k))) where

  completed-bag : (v : Val (ty p)) → v ∈ answers (leftward p n) ≅ v ∈ answers (rightward p k)
  completed-bag = one-bag (left-first p n) (right-first p k) x y

  completed-score : {M : Set} (m : Monoid M) → Commutative m → (f : Val (ty p) → M)
                  → fold m f (answers (leftward p n)) ≡ fold m f (answers (rightward p k))
  completed-score = one-score (left-first p n) (right-first p k) x y

------------------------------------------------------------------------
-- A client that looks at labels. `placed` works after a cut on its left side, and
-- keeps the source derivation, which a client that counts values can't see.

placed : (p : Linked) (n k : Nat) → Exhausted (status (rightward p k)) → {v : Val (ty p)} → v ∈ answers (leftward p n) → v ∈ answers (rightward p k)
placed p n k = part-of (left-first p n) (right-first p k)

placed-keeps : (p : Linked) (n k : Nat) (y : Exhausted (status (rightward p k))) {v : Val (ty p)} (m : v ∈ answers (leftward p n))
             → founded (right-first p k) (placed p n k y m) ≡ founded (left-first p n) m
placed-keeps p n k = part-of-founded (left-first p n) (right-first p k)

placed-apart : (p : Linked) (n k : Nat) (y : Exhausted (status (rightward p k))) {v : Val (ty p)} (m m′ : v ∈ answers (leftward p n))
             → placed p n k y m ≡ placed p n k y m′ → m ≡ m′
placed-apart p n k = part-of-once (left-first p n) (right-first p k)

-- At one budget it is the mirror image, though `part-of` knows of no tree and no search.
placed-mirrors : (p : Linked) (n : Nat) (y : Exhausted (status (rightward p n))) {v : Val (ty p)} (m : v ∈ answers (leftward p n))
               → placed p n n y m ≡ to (mirror n [] (shape p)) m
placed-mirrors p n y m = once (right-first p n) (placed p n n y m) (to (mirror n [] (shape p)) m)
  (trans (placed-keeps p n n y m) (sym (B.same-sourceᴿ {ty p} {source p} {shape p} (link p) n m)))
