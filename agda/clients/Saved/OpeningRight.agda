{-# OPTIONS --safe --cubical-compatible #-}

-- Saved searches, what a client gets. `Real` says that a running search is where its
-- number says it is. It holds from the start, after every event and after opening the text of
-- such a search (`real-start`, `real-after`, `goes-on`). For each such search:
--
--   `goes-on`      its text is admitted, and the opened search shows for all later events what
--                  the first would have shown, on either store, however the calls of the check
--                  are divided;
--   `no-pages`     the text of a number that the search doesn't have never shows a page;
--   `refused-by`   a refusal by the text is that of `admit`, which knows no tree.
module Saved.OpeningRight where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import Agda.Builtin.Nat using (_-_)
open import CA11J.Rounds using (by-rounds)
open import CA11J.RoundsStores using (Keeping)
open import CA20J.Checkpoint using (all-of-it; at-most-all)
open import CA22B.Text using (Symbol)
open import CA22M.Client
open import CA22M.Exact hiding (is)
open import Saved.Header using (First; as-stored; exactly; Admitted; Refusal; refused; admitted; admit; save; within)
open import Saved.HeaderRight using (own; own-exactly; only-own; one-text)
open import Saved.Opening

module _ (Q : Queries) where
  open Queries Q

  apart : (q q′ : Query) → numbers q ≡ numbers q′ → q ≡ q′
  apart q q′ e = cong (λ { (just p) → p ; nothing → q }) (trans (sym (back q)) (trans (cong query e) (back q′)))

  -- What is shown for some events, and the search after them.
  shows : {q : Query} → List Event → Running Q q → List (Shown Answer)
  shows {q} es (c with-first first) = show-all tree first q es c

  after : {q : Query} → List Event → Running Q q → Running Q q
  after {q} es (c with-first first) = after-all tree first q es c with-first first

  shown-then : {q : Query} → List Event → Stepped Q q → List (Shown Answer)
  shown-then es (o and r) = o ∷ shows es r

  -- `handle` does this for one event.
  one-event : {q : Query} (e : Event) (es : List Event) (r : Running Q q) → shows (e ∷ es) r ≡ shown-then es (handle Q e r)
  one-event {q} e es (c with-first first) with step tree first q e c
  ... | o then c′ = refl

  Real : {q : Query} → Running Q q → Set
  Real {q} (c with-first first) = Σ Nat λ T → Σ Nat λ R → Right first (tree q) T R c

  private
    begins : (q : Query) (first : Nat) (h : Keeping) (T : Nat) → T ≤ all-of-it first (tree q) → Right first (tree q) T T (from-number tree first q h T)
    begins q first h zero    p = arrived (at-start first (tree q) h)
    begins q first h (suc r) p = onward (at-start first (tree q) h) refl p

  real-start : (q : Query) (first : Nat) (h : Keeping) → Real (from-the-start Q q first h)
  real-start q first h = 0 , (0 , begins q first h 0 tt)

  real-after : {q : Query} (es : List Event) (r : Running Q q) → Real r → Real (after es r)
  real-after {q} es (c with-first first) (_ , (_ , g)) = right-after first (tree q) tree q refl es g

  real-opened : (q : Query) (first : Nat) (h : Keeping) (T : Nat) → T ≤ all-of-it first (tree q) → Real {q} (from-number tree first q h T with-first first)
  real-opened q first h T p = T , (T , begins q first h T p)

  private
    Place : (q : Query) (first : Nat) → Client Answer → Set
    Place q first (ready h T x) = At first (tree q) h T x
    Place q first _             = ⊤

    place : {q : Query} {first T R : Nat} {c : Client Answer} → Right first (tree q) T R c → Place q first c
    place (arrived a)    = a
    place (onward _ _ _) = tt

  record Going-on {q : Query} (r : Running Q q) (limit : Nat) (text : List Symbol) : Set where
    field
      number : Nat                    -- the transitions to make again
      first  : Nat
      its-text : text ≡ save (owner-of Q q) first number
      again  : Keeping → Running Q q
      is-real : (h : Keeping) → Real (again h)
      admitted-as-stored : (h : Keeping) → open-text Q limit as-stored q h text ≡ opened (again h)
      admitted-exactly   : (h : Keeping) → open-text Q limit (exactly first) q h text ≡ opened (again h)
      the-same : (h : Keeping) (ws : List Nat) (es : List Event) → number ≤ sum ws
               → shows (calls ws ++ es) (again h) ≡ countdown told ws number ++ shows es r

  goes-on : {q : Query} (r : Running Q q) → Real r → (limit : Nat) (text : List Symbol) → text-of Q r ≡ just text → within limit text ≡ true → Going-on r limit text
  goes-on (checking _ _ _ _ with-first _) _ limit text ()
  goes-on (refused with-first _)          _ limit text ()
  goes-on {q} (ready h T x with-first first) (_ , (_ , g)) limit text e s = record
    { number = T ; first = first ; its-text = is
    ; again = λ h → from-number tree first q h T with-first first
    ; is-real = λ h → real-opened q first h T in-range
    ; admitted-as-stored = λ h → opens as-stored h (own limit as-stored (owner-of Q q) first T s′)
    ; admitted-exactly = λ h → opens (exactly first) h (own-exactly limit (owner-of Q q) first T s′)
    ; the-same = λ h ws es p → trans (as-read tree first q h T in-range (calls ws ++ es)) (trans (in-parts ws es T T y)
        (cong (countdown told ws T ++_) (trans (cong (λ R → expected es R T y) (nothing-left T (sum ws) p)) (sym (right-runs first (tree q) tree q refl es (arrived a))))))
    }
    where
    a = place g
    y = left-after first (tree q) T
    is : text ≡ save (owner-of Q q) first T
    is = cong (λ { (just t) → t ; nothing → text }) (sym e)
    s′ : within limit (save (owner-of Q q) first T) ≡ true
    s′ = subst (λ t → within limit t ≡ true) is s
    in-range : T ≤ all-of-it first (tree q)
    in-range = subst (_≤ all-of-it first (tree q)) (spends a) (at-most-all first (tree q) (way a))
    nothing-left : (a b : Nat) → a ≤ b → a - b ≡ 0
    nothing-left zero    zero    p = refl
    nothing-left zero    (suc b) p = refl
    nothing-left (suc a) zero    ()
    nothing-left (suc a) (suc b) p = nothing-left a b p
    opens : (w : First) (h : Keeping) → admit limit w (owner-of Q q) (save (owner-of Q q) first T) ≡ admitted first T
          → open-text Q limit w q h text ≡ opened (from-number tree first q h T with-first first)
    opens w h k with admit limit w (owner-of Q q) text | trans (cong (admit limit w (owner-of Q q)) is) k
    ... | _ | refl = refl

  no-pages : (q : Query) (first g : Nat) (h : Keeping) (es : List Event)
           → Without-page (shows {q} es (from-number tree first q h (all-of-it first (tree q) + suc g) with-first first))
  no-pages q first g h es = subst Without-page (sym (overrun tree first q h g es)) (no-page (all-of-it first (tree q)) g es (all-of-it first (tree q)))

  refused-by : (limit : Nat) (w : First) (q : Query) (h : Keeping) (text : List Symbol) (why : Refusal)
             → admit limit w (owner-of Q q) text ≡ refused why → open-text Q limit w q h text ≡ refused why
  refused-by limit w q h text why e with admit limit w (owner-of Q q) text
  refused-by limit w q h text why refl | _ = refl

  -- Whatever text is opened, it is the text of the place that is opened.
  opened-is : (limit : Nat) (w : First) (q : Query) (h : Keeping) (text : List Symbol) {r : Running Q q} → open-text Q limit w q h text ≡ opened r
            → Σ Nat λ first → Σ Nat λ T → (text ≡ save (owner-of Q q) first T) × (r ≡ (from-number tree first q h T with-first first))
  opened-is limit w q h text e = by (admit limit w (owner-of Q q) text) refl e
    where
    by : (a : Admitted) → admit limit w (owner-of Q q) text ≡ a → {r : Running Q q} → open-text Q limit w q h text ≡ opened r
       → Σ Nat λ first → Σ Nat λ T → (text ≡ save (owner-of Q q) first T) × (r ≡ (from-number tree first q h T with-first first))
    by (refused why) a e with admit limit w (owner-of Q q) text
    by (refused why) refl () | _
    by (admitted first T) a e = first , (T , (only-own limit w (owner-of Q q) text a , sym (unopened (trans (sym (is a)) e))))
      where
      unopened : {r r′ : Running Q q} → opened r ≡ opened r′ → r ≡ r′
      unopened {r} e = cong (λ { (opened r) → r ; (refused _) → r }) e
      is : admit limit w (owner-of Q q) text ≡ admitted first T → open-text Q limit w q h text ≡ opened (from-number tree first q h T with-first first)
      is a with admit limit w (owner-of Q q) text
      is refl | _ = refl

  -- So the text of one query opens no other.
  other-query-refused : (limit : Nat) (w : First) (q q′ : Query) (h : Keeping) (first T : Nat) {r : Running Q q} → open-text Q limit w q h (save (owner-of Q q′) first T) ≡ opened r → q ≡ q′
  other-query-refused limit w q q′ h first T e = let first′ , (T′ , (i , _)) = opened-is limit w q h (save (owner-of Q q′) first T) e in
    sym (apart q′ q (cong Saved.Header.Owner.inputs (fst (one-text (owner-of Q q′) (owner-of Q q) first T first′ T′ i))))
