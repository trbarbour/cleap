{-# OPTIONS --safe --cubical-compatible #-}

-- Saved searches, what holds of a text that was opened with a credit. The theorems are those of
-- CA24O and CA25T, under one name each, for every client, text, store, credit, policy for the
-- first limit and list of events:
--
--   `opened-funded`   what was opened came from a text of this query;
--   `judged-first`    a text is refused with Saved's reason, whatever the credit;
--   `accounts`, `never-more`   all charges and the credit left are the credit given;
--   `decides`         if the credit covers the number, enough calls come to it or refuse it,
--                     whatever events were before;
--   `never-refused`, `no-pages`   a number that the search has is never refused, and one past the
--                     end never gets a page;
--   `agrees`          with enough credit it is Saved's own search, on the moves that were made;
--   `stays`, `no-change`, `still-stored`   a declined move changes nothing;
--   `first-kept`, `opens-again`   a text that it stores is opened again with a credit.
--
-- New here is the exchange with Saved.Opening: `opens-without` and `opens-with`.
module Saved.FundedRight where

open import Kics.Base
open import Kics.Bag using (cong; subst)
open import CA11J.RoundsStores using (Keeping)
open import CA22B.Text using (Symbol)
open import CA22M.Client using (from-number)
import CA22M.Client as M
open import CA23D.Limited using (Client; client; replaying; ready; refused; begun)
open import CA24O.Opening using (Funded; _from-first_; open-funded; opened; text-of)
open import CA24O.Right public using (opened-funded)
import CA24O.Right as F
open import CA25T.Right public using (judged-first; accounts; never-more; decides; never-refused; no-pages; agrees; Declined; stays; no-change; still-stored; first-kept; opens-again; first-of; number-of; credit-of; after; charges; history)
open import Saved.Header using (First; as-stored; exactly; Admitted; admitted; admit; save; within)
open import Saved.HeaderRight using (own; own-exactly)
import Saved.Opening as S
open S using (Queries; owner-of; _with-first_)

module _ (Q : Queries) where
  open Queries Q

  private variable
    q : Query

  private
    opened-for : (limit : Nat) (w : First) (q : Query) (h : Keeping) (text : List Symbol) {f T : Nat} → admit limit w (owner-of Q q) text ≡ admitted f T
               → S.open-text Q limit w q h text ≡ S.opened (from-number tree f q h T with-first f)
    opened-for limit w q h text e with admit limit w (owner-of Q q) text
    opened-for limit w q h text {f} {T} refl | .(admitted f T) = refl

    funded-for : (C limit : Nat) (w : First) (q : Query) (h : Keeping) (text : List Symbol) {f T : Nat} → admit limit w (owner-of Q q) text ≡ admitted f T
               → open-funded Q C limit w q h text ≡ opened (begun tree f q h T C from-first f)
    funded-for C limit w q h text {f} {T} e with admit limit w (owner-of Q q) text
    funded-for C limit w q h text {f} {T} refl | .(admitted f T) = cong (λ c → opened (c from-first f)) (F.funds tree f q h T C)

  -- What a search with a credit stores is opened without one, by either policy, at its number.
  opens-without : (r : Funded Q q) (text : List Symbol) → text-of Q r ≡ just text → (limit : Nat) → within limit text ≡ true → (h : Keeping)
                → let from = S.opened (from-number tree (first-of Q r) q h (number-of Q r) with-first first-of Q r) in
                  (S.open-text Q limit as-stored q h text ≡ from) × (S.open-text Q limit (exactly (first-of Q r)) q h text ≡ from)
  opens-without {q} (client T C (ready h₀ x) from-first first) text e limit s h =
    subst (λ t → within limit t ≡ true → Both t) (cong the-text e)
      (λ s → opened-for limit as-stored q h its-own (own limit as-stored (owner-of Q q) first T s) , opened-for limit (exactly first) q h its-own (own-exactly limit (owner-of Q q) first T s)) s
    where
    its-own = save (owner-of Q q) first T
    Both : List Symbol → Set
    Both t = (S.open-text Q limit as-stored q h t ≡ S.opened (from-number tree first q h T with-first first)) × (S.open-text Q limit (exactly first) q h t ≡ S.opened (from-number tree first q h T with-first first))
    the-text : Maybe (List Symbol) → List Symbol
    the-text (just t) = t
    the-text nothing  = []
  opens-without (client _ _ (replaying _ _ _) from-first _) text ()
  opens-without (client _ _ refused           from-first _) text ()

  -- And the other way: what Saved.Opening stores is opened with any credit.
  opens-with : (h₀ : Keeping) (T first : Nat) (x : _) (text : List Symbol) → S.text-of Q {q} (M.ready h₀ T x with-first first) ≡ just text
             → (limit : Nat) → within limit text ≡ true → (C : Nat) (h : Keeping) → open-funded Q C limit as-stored q h text ≡ opened (begun tree first q h T C from-first first)
  opens-with {q} h₀ T first x text e limit s C h = subst (λ t → within limit t ≡ true → open-funded Q C limit as-stored q h t ≡ opened (begun tree first q h T C from-first first)) (cong the-text e)
      (λ s → funded-for C limit as-stored q h its-own (own limit as-stored (owner-of Q q) first T s)) s
    where
    its-own = save (owner-of Q q) first T
    the-text : Maybe (List Symbol) → List Symbol
    the-text (just t) = t
    the-text nothing  = []
