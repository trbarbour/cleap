{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34K, the law that CA31R's interface doesn't have. A client asks a question if `ask` says that it is
-- worth a solve, and `solve` puts the answer into the ledger. Nothing in the interface connects the two. So
-- a client can pay for one question again and again (`pays-again`).
--   The law is that there is a sign in the ledger for a question that was solved, which later solves
-- keep, and that no question like one with this sign is worth a solve. Then nothing is paid twice, for all
-- rounds, checkpoints and limits, and however the solves are divided into parts.
--   CA33R puts any certificate beside a client. It can only turn questions down, so the law holds
-- with it if it held without: whatever the certificate asks for, and however it is brought up to date.
module CA34K.Once where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA13D.Arithmetic using (+-assoc ; +-zero)
open import CA30R.Ledger using (Limits ; from-to)
open import CA31E.Resume using (meets)
open import CA31E.Splits using (sum)
open import CA31R.Client
open import CA31R.Splits
open import CA33R.Stop using (module Certified)

private variable
  A : Set

------------------------------------------------------------------------
-- 1. Lists of questions

-- All members of the list
Each : (A → Set) → List A → Set
Each P []       = ⊤
Each P (x ∷ xs) = P x × Each P xs

each-map : {P Q : A → Set} → ((x : A) → P x → Q x) → (xs : List A) → Each P xs → Each Q xs
each-map f []       _        = tt
each-map f (x ∷ xs) (p , ps) = f x p , each-map f xs ps

-- None is like an earlier one.
Different : (A → A → Set) → List A → Set
Different Same []       = ⊤
Different Same (x ∷ xs) = Each (λ y → Same y x → ⊥) xs × Different Same xs

------------------------------------------------------------------------
-- 2. The law

record Law {L Q : Set} (ask : L → Q → Bool) (solve : L → Q → L) (Same : Q → Q → Set) : Set₁ where
  field
    Settled : L → Q → Set
    settles : (t : L) (q : Q) → Settled (solve t q) q
    still   : (t : L) (q p : Q) → Settled t p → Settled (solve t q) p
    closed  : (t : L) (q p : Q) → Settled t p → Same q p → ask t q ≡ false

private
  differ : true ≡ false → ⊥
  differ ()

module _ {L Q R : Set} (ask : L → Q → Bool) (bounds : L → Limits) (questions : R → L → List Q) (last : L → List Q) (period : Maybe Nat) (solve : L → Q → L) where
  open Clients R ask
  open Between bounds questions last period
  open Given solve

  paid : Nat → Client → List Q
  paid = bill ask bounds questions last period solve

  -- What each part pays, one after the other
  charged : List Nat → Account → List Q
  charged []       _          = []
  charged (a ∷ as) (c , left) = paid (left + a) c ++ charged as (add a (c , left))

  private
    ++-nothing : (xs : List Q) → xs ++ [] ≡ xs
    ++-nothing []       = refl
    ++-nothing (x ∷ xs) = cong (x ∷_) (++-nothing xs)

    in-two : (a b : Nat) (c : Client) → paid (a + b) c ≡ paid a c ++ paid (snd (resume a c) + b) (fst (resume a c))
    in-two a       b (done _ _)                  = refl
    in-two zero    b (waiting _ _ _ _ _ _ _ _)   = refl
    in-two (suc a) b (waiting t k d q qs rs u _) = cong (q ∷_) (in-two a b (onward rs qs (solve t q) k d u))

  -- The parts pay together what one part with the same sum pays, the credit that was left over included.
  parts-pay-the-same : (as : List Nat) (c : Client) (left : Nat) → paid left c ++ charged as (resume left c) ≡ paid (left + sum as) c
  parts-pay-the-same []       c left = trans (++-nothing (paid left c)) (cong (λ a → paid a c) (sym (+-zero left)))
  parts-pay-the-same (a ∷ as) c left = trans (cong (paid left c ++_) (parts-pay-the-same as c′ (l′ + a)))
    (trans (cong (λ b → paid left c ++ paid b c′) (+-assoc l′ a (sum as))) (sym (in-two left (a + sum as) c)))
    where
    c′ = fst (resume left c)
    l′ = snd (resume left c)

  charged-is : (as : List Nat) (c : Client) → charged as (c , 0) ≡ paid (sum as) c
  charged-is as c@(done _ _)                = parts-pay-the-same as c 0
  charged-is as c@(waiting _ _ _ _ _ _ _ _) = parts-pay-the-same as c 0

  module WithLaw {Same : Q → Q → Set} (law : Law ask solve Same) where
    open Law law

    private
      onward-is : (rs : List R) (qs : List Q) (t : L) (k : Limits) (d : Maybe Nat) (u : meets k ≡ false) → ledger-of (onward rs qs t k d u) ≡ t
      onward-is = onward-ledger ask bounds questions last period solve

    -- What is settled stays so, whatever is paid.
    settled-still : (a : Nat) (c : Client) (p : Q) → Settled (ledger-of c) p → Settled (ledger-of (fst (resume a c))) p
    settled-still a       (done _ _)                  p h = h
    settled-still zero    (waiting _ _ _ _ _ _ _ _)   p h = h
    settled-still (suc a) (waiting t k d q qs rs u _) p h = settled-still a (onward rs qs (solve t q) k d u) p
      (subst (λ t → Settled t p) (sym (onward-is rs qs (solve t q) k d u)) (still t q p h))

    -- No question like it is paid from then on.
    never-paid : (a : Nat) (c : Client) (p : Q) → Settled (ledger-of c) p → Each (λ q → Same q p → ⊥) (paid a c)
    never-paid a       (done _ _)                  p h = tt
    never-paid zero    (waiting _ _ _ _ _ _ _ _)   p h = tt
    never-paid (suc a) (waiting t k d q qs rs u o) p h = (λ s → differ (trans (sym o) (closed t q p h s)))
      , never-paid a (onward rs qs (solve t q) k d u) p (subst (λ t → Settled t p) (sym (onward-is rs qs (solve t q) k d u)) (still t q p h))

    -- No two questions that are paid are alike. This is for every client, also one in the middle of its rounds.
    paid-once : (a : Nat) (c : Client) → Different Same (paid a c)
    paid-once a       (done _ _)                  = tt
    paid-once zero    (waiting _ _ _ _ _ _ _ _)   = tt
    paid-once (suc a) (waiting t k d q qs rs u _) = never-paid a (onward rs qs (solve t q) k d u) q (subst (λ t → Settled t q) (sym (onward-is rs qs (solve t q) k d u)) (settles t q))
                                                  , paid-once a (onward rs qs (solve t q) k d u)

    -- And all that was paid is settled in the ledger, so nothing like it is worth a solve any more.
    all-settled : (a : Nat) (c : Client) → Each (Settled (ledger-of (fst (resume a c)))) (paid a c)
    all-settled a       (done _ _)                  = tt
    all-settled zero    (waiting _ _ _ _ _ _ _ _)   = tt
    all-settled (suc a) (waiting t k d q qs rs u _) = settled-still a (onward rs qs (solve t q) k d u) q (subst (λ t → Settled t q) (sym (onward-is rs qs (solve t q) k d u)) (settles t q))
                                                    , all-settled a (onward rs qs (solve t q) k d u)

    not-worth : (a : Nat) (c : Client) → Each (λ p → (q : Q) → Same q p → ask (ledger-of (fst (resume a c))) q ≡ false) (paid a c)
    not-worth a c = each-map (λ p h q → closed (ledger-of (fst (resume a c))) q p h) (paid a c) (all-settled a c)

    -- The same if the solves are given in parts
    charged-once : (as : List Nat) (c : Client) → Different Same (charged as (c , 0))
    charged-once as c = subst (Different Same) (sym (charged-is as c)) (paid-once (sum as) c)

    never-charged : (as : List Nat) (c : Client) (p : Q) → Settled (ledger-of c) p → Each (λ q → Same q p → ⊥) (charged as (c , 0))
    never-charged as c p h = subst (Each (λ q → Same q p → ⊥)) (sym (charged-is as c)) (never-paid (sum as) c p h)

------------------------------------------------------------------------
-- 3. With any certificate

module _ {L Q C R : Set} (ask : L → Q → Bool) (bounds : L → Limits) (questions : R → L → List Q) (last : L → List Q) (period : Maybe Nat)
         (solve : L → Q → L) (advance : L → C → C) (number-of : C → Maybe Nat) (asks-for : C → List Q) where

  private
    module S = Certified ask bounds questions last period solve advance number-of asks-for

    unless : (m : Maybe Nat) {b : Bool} → b ≡ false → S.unless-known m b ≡ false
    unless nothing  e = e
    unless (just _) e = refl

  with-certificate : {Same : Q → Q → Set} → Law ask solve Same → Law S.ask-with S.solve-with Same
  with-certificate law = record
    { Settled = λ s p → Settled (fst s) p
    ; settles = λ s q → settles (fst s) q
    ; still   = λ s q p → still (fst s) q p
    ; closed  = λ s q p h e → unless (number-of (snd s)) (closed (fst s) q p h e) }
    where open Law law

------------------------------------------------------------------------
-- 4. Without the law

-- A ledger that forgets, and one question. The certificate has no number and asks for it, whatever is known.
module Forgets where

  data Only : Set where
    question : Only

  module F = Certified {L = ⊤} {Q = Only} {C = ⊤} {R = ⊤} (λ _ _ → true) (λ _ → from-to 0 1) (λ _ _ → []) (λ _ → []) nothing (λ t _ → t) (λ _ c → c) (λ _ → nothing) (λ _ → question ∷ [])

  -- What is paid from the opened client
  pays : Nat → List Only
  pays a = bill F.ask-with F.bounds-with F.questions-with F.last-with nothing F.solve-with a (F.opened [] (tt , tt))

  pays-again : pays 3 ≡ question ∷ question ∷ question ∷ []
  pays-again = refl

  -- So it has no such law, if a question is like itself.
  no-law : (Same : Only → Only → Set) → Same question question → Law {L = ⊤} (λ _ _ → true) (λ t _ → t) Same → ⊥
  no-law Same s law = differ (closed tt question question (settles tt question) s)
    where open Law law
