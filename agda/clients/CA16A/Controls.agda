{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA16A, the controls of the stream with compressed paths (CA11J.Streams), with results written by hand, and a
-- mutant. They run the walk from states, with statuses and with continuations that a client's request never gives it.
module CA16A.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA11C.Compressed
open import CA11C.Controls using (even; odd)
import CA11C.Agreement as Paths
open import CA11J.Engines using (compressed)
open import CA11J.Streams
import CA11J.StreamsCertified as Certified
import CA13A.Stream as List
open import CA13A.Controls using (a; b; cut-then; again; none)

open Compressedʷ using (walk)

------------------------------------------------------------------------
-- What the landed proof says of any related states, any status that comes in, and any continuation. The controls below
-- are cases of it, written out so that a change of the walk or of the store shows here at once.

related-walk : {A : Set} (n : Nat) (τ : Trie Bool) (δ : Decisions) → ((j : ID) → at τ j ≡ decided j δ)
             → (t : Tree A) (p : Status) (k : Status → Stream A) → walk n τ t p k ≡ List.walk n δ t p k
related-walk n τ δ s t p k = Certified.Agree.same at put Paths.extend n τ δ s t p k k (λ _ → refl)

------------------------------------------------------------------------
-- Statuses and continuations

-- A cut on the left of a success: the answer comes, and the cut is told at the end.
cut-left : stream-by compressed 1 cut-then ≡ yield 7 (done cut)
cut-left = refl

-- A cut from before stays, although nothing here is cut.
cut-from-before : (walk 2 leaf again cut done ≡ yield 1 (yield 4 (done cut))) × (walk 2 leaf none cut done ≡ done cut)
cut-from-before = refl , refl

-- What follows comes after all answers, once, and is told the status: also after a failure and after a cut.
sentinel : Status → Stream Nat
sentinel p = yield 99 (done p)

goes-on : (walk 1 leaf again exhausted sentinel ≡ yield 1 (yield 4 (yield 99 (done exhausted))))
        × (walk 2 leaf none exhausted sentinel ≡ yield 99 (done exhausted))
        × (walk 1 leaf cut-then exhausted sentinel ≡ yield 7 (yield 99 (done cut)))
        × (walk 0 leaf again exhausted sentinel ≡ yield 99 (done cut))
goes-on = refl , refl , refl , refl

------------------------------------------------------------------------
-- Decisions

-- A decided choice costs no fuel, below another key too. An open one is cut.
no-fuel : (walk 0 (put a true leaf) again exhausted done ≡ yield 4 (done exhausted))
        × (walk 0 (put b false (put a false leaf)) again exhausted done ≡ yield 1 (done exhausted))
        × (walk 0 (put b true leaf) again exhausted done ≡ done cut)
no-fuel = refl , refl , refl

-- `even` and `odd` part in their last bit. The second decision splits the label of the first, and below it the first
-- is asked for again. The right side has the label whole, and splits it for itself.
parting : Tree Nat
parting = choice odd (choice even (choice odd (ret 0) fail) (ret 1)) (choice even fail (choice odd fail (ret 2)))

split : stream-by compressed 2 parting ≡ yield 0 (yield 1 (yield 2 (done exhausted)))
split = refl

-- Below both sides of `a` the same two choices are met, and decided in opposite ways. No side sees the other's.
opposing : Tree Nat
opposing = choice a (choice odd (choice even (ret 0) fail) (choice even fail (ret 1)))
                    (choice even (choice odd (ret 2) (ret 3)) (choice odd (ret 4) (ret 5)))

apart-from-each-other : stream-by compressed 3 opposing ≡ yield 0 (yield 1 (yield 2 (yield 3 (yield 4 (yield 5 (done exhausted))))))
apart-from-each-other = refl

------------------------------------------------------------------------
-- Clients

-- Exactly as many answers as there are: the end hasn't been seen, although it is a cut. One place more shows it.
end-unseen : (take 1 (stream-by compressed 1 cut-then) ≡ taken (7 ∷ []) nothing) × (take 2 (stream-by compressed 1 cut-then) ≡ taken (7 ∷ []) (just cut))
end-unseen = refl , refl

folded : fold _+_ 0 (stream-by compressed 3 opposing) ≡ (15 , exhausted)
folded = refl

------------------------------------------------------------------------
-- A mutant that takes a cut on the left for the end: it leaves the right side out. The status is right, and answers
-- are missing.

module Skipping where
  skip  : {A : Set} → Nat → Trie Bool → Tree A → Status → (Status → Stream A) → Stream A
  skipC : {A : Set} → Maybe Bool → Nat → Trie Bool → ID → Tree A → Tree A → Status → (Status → Stream A) → Stream A
  skip n τ (ret v)        p k = yield v (k p)
  skip n τ (choice i l r) p k = skipC (at τ i) n τ i l r p k
  skip n τ fail           p k = k p
  skipC (just false) n       τ i l r p k = skip n τ l p k
  skipC (just true)  n       τ i l r p k = skip n τ r p k
  skipC nothing      zero    τ i l r p k = k cut
  skipC nothing      (suc n) τ i l r p k = skip n (put i false τ) l p λ
    { exhausted → skip n (put i true τ) r exhausted k
    ; cut       → k cut }

  skipping : {A : Set} → Nat → Tree A → Stream A
  skipping n t = skip n leaf t exhausted done

  -- Without a cut nothing shows.
  unnoticed : skipping 3 opposing ≡ stream-by compressed 3 opposing
  unnoticed = refl

  lost : skipping 1 cut-then ≡ done cut
  lost = refl
