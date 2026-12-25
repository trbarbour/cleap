{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11J: the choice of an engine changes no result. For every tree and every fuel,
-- so also where the search is cut, each returns the runtime's outcome: the same answers in
-- the same order, and the status. So a client's certificate holds for each of them, and a
-- run of one is placed in a run of another, with more fuel or not, by the source derivation.
-- What the engines cost isn't in these types. agda/ca11j/engines.py observes it.
module CA11J.Certified where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Meaning.Demand using (Val)
open import CA10A.Answers
open import CA10J.Agreement using (one-outcome)
open import CA10J.Linked
open import CA10J.RightFirst using (left-first)
import CA10J.Searches as S
import CA11C.Joined as C
open import CA11D.Maps
open import CA11D.Square using (grow-left)
open import CA11D.Store using (reindex; reindex-back; carried-reads)
open import CA11J.Engines

as-runtime : {A : Set} (e : Engine) (n : Nat) (t : Tree A) → search-by e n t ≡ search n [] t
as-runtime (list with-join j) = one-outcome S.list j
as-runtime (trie with-join j) = one-outcome S.trie j
as-runtime (compressed with-join strict)  = C.as-reference strict
as-runtime (compressed with-join waiting) = C.as-reference waiting

one-result : {A : Set} (e e′ : Engine) (n : Nat) (t : Tree A) → search-by e n t ≡ search-by e′ n t
one-result e e′ n t = trans (as-runtime e n t) (sym (as-runtime e′ n t))

module _ (e : Engine) (p : Linked) (n : Nat) where

  private
    same : search-by e n (shape p) ≡ search n [] (shape p)
    same = as-runtime e n (shape p)

  -- The certificate names no search, so it is the runtime's, carried along.
  answers-of : Answers {ty p} (source p) (search-by e n (shape p))
  answers-of = subst (Answers {ty p} (source p)) (sym same) (left-first p n)

  to-runtime : answers-of ⇒ left-first p n
  to-runtime = keeping (reindex same) (λ m → sym (carried-reads same (left-first p n) m))

  from-runtime : left-first p n ⇒ answers-of
  from-runtime = keeping (reindex (sym same)) λ m →
    trans (carried-reads same (left-first p n) (reindex (sym same) m)) (cong (founded (left-first p n)) (reindex-back same m))

-- Another engine, and more fuel or the same, at once. Both runs may be cut. By
-- CA11D.Maps.one-map no other map keeps the derivations, so the way there doesn't matter.
change : (e e′ : Engine) (p : Linked) (n m : Nat) → n ≤ m → answers-of e p n ⇒ answers-of e′ p m
change e e′ p n m q = to-runtime e p n then grow-left p n m q then from-runtime e′ p m

-- There and back is no change, so nothing is lost on the way.
and-back : (e e′ : Engine) (p : Linked) (n : Nat) (q : n ≤ n) {v : Val (ty p)} (m : v ∈ answers (search-by e n (shape p)))
         → move (change e′ e p n n q) (move (change e e′ p n n q) m) ≡ m
and-back e e′ p n q m = one-map (change e e′ p n n q then change e′ e p n n q) (stay (answers-of e p n)) m
