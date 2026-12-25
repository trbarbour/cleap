{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18F, a client of any search that can be asked again. Each request is for k
-- answers within q microsteps, and its reply has the answers found and the phase at that
-- moment. One definition serves the list machine and the compressed one, so that their
-- replies can be compared, and `together` is the only argument needed for that.
module CA18F.Replies where

open import Kics.Base
open import Kics.Bag using (cong; trans)
open import CA11F.Machine using (onto)
open import CA17B.Machine using (Phase)

record Reply (A : Set) : Set where
  constructor reply
  field
    chunk : List A
    stage : Phase
open Reply public

record Service (A : Set) : Set₁ where
  field
    S     : Set
    asked : Nat → Nat → S → S
    held  : S → List A
    seen  : S → Phase
    taken : S → S          -- the state without the answers held

module Client {A : Set} (M : Service A) where
  open Service M

  also : Reply A → List (Reply A) × S → List (Reply A) × S
  also r p = r ∷ fst p , snd p

  -- `answered` takes the state after the request, so nothing is searched twice.
  replies  : List (Nat × Nat) → S → List (Reply A) × S
  answered : List (Nat × Nat) → S → List (Reply A) × S
  replies []             s = [] , s
  replies ((k , q) ∷ qs) s = answered qs (asked k q s)
  answered qs s = also (reply (onto (held s) []) (seen s)) (replies qs (taken s))

-- Two services that correspond, and the same requests with the same quotas.
module _ {A : Set} (M N : Service A) where
  open Service

  record Alike (R : S M → S N → Set) : Set where
    field
      asked-alike : (k q : Nat) (s : S M) (r : S N) → R s r → R (asked M k q s) (asked N k q r)
      held-alike  : (s : S M) (r : S N) → R s r → held M s ≡ held N r
      seen-alike  : (s : S M) (r : S N) → R s r → seen M s ≡ seen N r
      taken-alike : (s : S M) (r : S N) → R s r → R (taken M s) (taken N r)

  module _ {R : S M → S N → Set} (a : Alike R) where
    open Alike a

    together : (qs : List (Nat × Nat)) (s : S M) (r : S N) → R s r
             → (fst (Client.replies M qs s) ≡ fst (Client.replies N qs r)) × R (snd (Client.replies M qs s)) (snd (Client.replies N qs r))
    together []             s r e = refl , e
    together ((k , q) ∷ qs) s r e =
      both (reply≡ (cong (λ vs → onto vs []) (held-alike s′ r′ e′)) (seen-alike s′ r′ e′)) (fst rest) , snd rest
      where
      s′ = asked M k q s
      r′ = asked N k q r
      e′ = asked-alike k q s r e
      rest = together qs (taken M s′) (taken N r′) (taken-alike s′ r′ e′)
      reply≡ : {xs ys : List A} {p p′ : Phase} → xs ≡ ys → p ≡ p′ → reply xs p ≡ reply ys p′
      reply≡ refl refl = refl
      both : {x y : Reply A} {xs ys : List (Reply A)} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
      both refl refl = refl
