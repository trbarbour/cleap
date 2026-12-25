{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11J: a stream holds what each engine returns, for every store, every tree and
-- every fuel, so also where the search is cut. The answers are the same, in the same order,
-- and the stream ends with the same status. So the certificate of the engines holds for it.
-- What `fold` and `take` give is said in terms of any engine's outcome, though neither builds one.
module CA11J.StreamsCertified where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import CA10A.Answers
import CA10D.Agreement as Plain
open import CA10J.Linked
open import CA10J.RightFirst using (left-first)
import CA11C.Agreement as Paths
open import CA11D.Maps
open import CA11D.Store using (reindex; reindex-back; carried-reads)
open import CA11J.Certified using (as-runtime; answers-of; to-runtime; from-runtime)
open import CA11J.Engines
open import CA11J.Streams
import CA13A.Stream as List
open import CA13A.Agreement using (walk-decodes; foldˡ; fold-decodes; final-decodes; firsts; take-decodes; whole-by)
import CA10D.Trie as PlainTrie
import CA11C.Compressed as PathsTrie

------------------------------------------------------------------------
-- A walk with another store is CA13A's walk, if the stores agree at the start and each
-- decision keeps them so. This is equality of the streams, constructor by constructor.

module Agree {State : Set} (at : State → ID → Maybe Bool) (put : ID → Bool → State → State)
             (keeps : (τ : State) (δ : Decisions) → ((j : ID) → at τ j ≡ decided j δ)
                    → (i : ID) (b : Bool) (j : ID) → at (put i b τ) j ≡ decided j ((i , b) ∷ δ)) where

  open Walk State at put

  _≃_ : State → Decisions → Set
  τ ≃ δ = (j : ID) → at τ j ≡ decided j δ

  same  : {A : Set} (n : Nat) (τ : State) (δ : Decisions) → τ ≃ δ → (t : Tree A) (p : Status) (k k′ : Status → Stream A)
        → ((q : Status) → k q ≡ k′ q) → walk n τ t p k ≡ List.walk n δ t p k′
  sameC : {A : Set} (m : Maybe Bool) (n : Nat) (τ : State) (δ : Decisions) → τ ≃ δ → (i : ID) (l r : Tree A) (p : Status) (k k′ : Status → Stream A)
        → ((q : Status) → k q ≡ k′ q) → walkC m n τ i l r p k ≡ List.walkC m n δ i l r p k′
  same n τ δ s (ret v)        p k k′ e = cong (yield v) (e p)
  same n τ δ s (choice i l r) p k k′ e = trans (cong (λ m → walkC m n τ i l r p k) (s i)) (sameC (decided i δ) n τ δ s i l r p k k′ e)
  same n τ δ s fail           p k k′ e = e p
  sameC (just false) n       τ δ s i l r p k k′ e = same n τ δ s l p k k′ e
  sameC (just true)  n       τ δ s i l r p k k′ e = same n τ δ s r p k k′ e
  sameC nothing      zero    τ δ s i l r p k k′ e = e cut
  sameC nothing      (suc n) τ δ s i l r p k k′ e =
    same n _ _ (keeps τ δ s i false) l p _ _ λ q → same n _ _ (keeps τ δ s i true) r q k k′ e

one-stream : {A : Set} (s : Store) (n : Nat) (t : Tree A) → stream-by s n t ≡ stream-by list n t
one-stream list       n t = refl
one-stream trie       n t = Agree.same PlainTrie.at PlainTrie.put (λ τ δ s → Plain.extend {τ} {δ} s) n _ [] Plain.start t exhausted done done (λ _ → refl)
one-stream compressed n t = Agree.same PathsTrie.at PathsTrie.put Paths.extend n _ [] Paths.start t exhausted done done (λ _ → refl)

------------------------------------------------------------------------
-- What it holds, and what the clients give

holds : {A : Set} (s : Store) (n : Nat) (t : Tree A) → decode (stream-by s n t) ≡ search n [] t
holds s n t = trans (cong decode (one-stream s n t)) (walk-decodes n [] t)

holds-any : {A : Set} (s : Store) (e : Engine) (n : Nat) (t : Tree A) → decode (stream-by s n t) ≡ search-by e n t
holds-any s e n t = trans (holds s n t) (sym (as-runtime e n t))

module _ {A : Set} (s : Store) (e : Engine) (n : Nat) (t : Tree A) where

  fold-is : {B : Set} (f : B → A → B) (b : B) → fold f b (stream-by s n t) ≡ (foldˡ f b (answers (search-by e n t)) , status (search-by e n t))
  fold-is f b = trans (fold-decodes f b (stream-by s n t)) (cong (λ o → foldˡ f b (answers o) , status o) (holds-any s e n t))

  final-is : final (stream-by s n t) ≡ status (search-by e n t)
  final-is = trans (final-decodes (stream-by s n t)) (cong status (holds-any s e n t))

  take-is : (k : Nat) → front (take k (stream-by s n t)) ≡ firsts k (answers (search-by e n t))
  take-is k = trans (take-decodes k (stream-by s n t)) (cong (λ o → firsts k (answers o)) (holds-any s e n t))

  -- A status after `take` is a promise that nothing was left out.
  take-whole : (k : Nat) (p : Status) → ended (take k (stream-by s n t)) ≡ just p → search-by e n t ≡ outcome (front (take k (stream-by s n t))) p
  take-whole k p q = trans (sym (holds-any s e n t)) (whole-by k (stream-by s n t) p q)

------------------------------------------------------------------------
-- The certificate, and the place of each answer in an engine's list

module _ (s : Store) (p : Linked) (n : Nat) where

  private
    same : decode (stream-by s n (shape p)) ≡ search n [] (shape p)
    same = holds s n (shape p)

  answers-of-stream : Answers {ty p} (source p) (decode (stream-by s n (shape p)))
  answers-of-stream = subst (Answers {ty p} (source p)) (sym same) (left-first p n)

  -- These hold at cuts too, with the same fuel. More fuel is CA11J.Certified.change.
  stream-to-engine : (e : Engine) → answers-of-stream ⇒ answers-of e p n
  stream-to-engine e = keeping (reindex same) (λ m → sym (carried-reads same (left-first p n) m)) then from-runtime e p n

  engine-to-stream : (e : Engine) → answers-of e p n ⇒ answers-of-stream
  engine-to-stream e = to-runtime e p n then keeping (reindex (sym same)) λ m →
    trans (carried-reads same (left-first p n) (reindex (sym same) m)) (cong (founded (left-first p n)) (reindex-back same m))
