{-# OPTIONS --safe --cubical-compatible #-}

-- What a user of Saved.Replies gets for any `Queries`:
--
--   `resumed`      a stored text, opened again with enough calls: the whole reply, byte for byte.
--                  First one line for each call, and then all that the first process would have
--                  as-shown, the text to store included. On either store, and however the calls
--                  are divided;
--   `not-opened`   a refused text gives its reason and nothing else, whatever the events;
--   `other-query`  so the text of one query never opens another.
module Saved.RepliesRight where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import Agda.Builtin.Nat using (_-_)
open import CA11J.RoundsStores using (Keeping)
open import CA22B.Text using (Symbol)
open import CA22M.Client using (Event; Shown; answered; there; missing; no-such-number; allow; page; move-to; Step; _then_; step)
import CA22M.Client as M
open import CA19J.Runs using (used-by)
open import CA20J.Checkpoint using (all-of-it; at-most-all)
open import CA22M.Exact using (sum; At; at-start; spends; way; left-after; calls; countdown; after-all; Right; arrived; onward; right-next) renaming (told to left-or-there)
open import Saved.Header using (First; as-stored; exactly; Refusal; admit; within; save)
open import Saved.Opening
open import Saved.OpeningRight
open import Saved.Replies

private
  minus-+ : (a b c : Nat) → (a - b) - c ≡ a - (b + c)
  minus-+ a       zero    c       = refl
  minus-+ zero    (suc b) zero    = refl
  minus-+ zero    (suc b) (suc c) = refl
  minus-+ (suc a) (suc b) c       = minus-+ a b c

module _ (Q : Queries) where
  open Queries Q

  private variable
    q : Query

  -- What some events showed, before something else
  lines-then : List (Shown Answer) → Told Q → Told Q
  lines-then []       s = s
  lines-then (o ∷ os) s = o then lines-then os s

  lines-after : (os os′ : List (Shown Answer)) (s : Told Q) → lines-then (os ++ os′) s ≡ lines-then os (lines-then os′ s)
  lines-after []       os′ s = refl
  lines-after (o ∷ os) os′ s = cong (o then_) (lines-after os os′ s)

  -- A reply is what is shown, and then the text.
  as-shown : (es : List Event) (r : Running Q q) → run-on Q es r ≡ lines-then (shows Q es r) (ends-with (text-of Q (after Q es r)))
  as-shown []       (c with-first first) = refl
  as-shown {q} (e ∷ es) (c with-first first) with step tree first q e c
  ... | o then c′ = cong (o then_) (as-shown es (c′ with-first first))

  ----------------------------------------------------------------------
  -- Two searches at one number have one text, also after further events.

  private
    module _ (q : Query) (first : Nat) where
      t = tree q
      go : List Event → M.Client Answer → M.Client Answer
      go = after-all tree first q
      ahead = right-next first t tree q refl

      text : M.Client Answer → Maybe (List Symbol)
      text c = text-of Q {q} (c with-first first)

      -- The number and what is missing of it, after one event and after some
      moved : Event → Nat × Nat → Nat × Nat
      moved (allow w)   (T , R)     = T , R - w
      moved (page r)    (T , zero)  = T + used-by r (left-after first t T) , zero
      moved (page r)    (T , suc m) = T , suc m
      moved (move-to h) (T , R)     = T , T

      moved-by : List Event → Nat × Nat → Nat × Nat
      moved-by []       at = at
      moved-by (e ∷ es) at = moved-by es (moved e at)

      Holds : Nat × Nat → M.Client Answer → Set
      Holds (T , R) = Right first t T R

      one-on : (e : Event) {T R : Nat} {c : M.Client Answer} → Right first t T R c → Holds (moved e (T , R)) (after-all tree first q (e ∷ []) c)
      one-on (allow zero)    g@(arrived _)    = snd (snd (ahead (allow zero) g))
      one-on (allow (suc w)) g@(arrived _)    = snd (snd (ahead (allow (suc w)) g))
      one-on (allow w)       g@(onward _ _ _) = snd (snd (ahead (allow w) g))
      one-on (page r)        g@(arrived _)    = snd (snd (ahead (page r) g))
      one-on (page r)        g@(onward _ _ _) = g
      one-on (move-to h)     g@(arrived _)    = snd (snd (ahead (move-to h) g))
      one-on (move-to h)     g@(onward _ _ _) = snd (snd (ahead (move-to h) g))

      all-on : (es : List Event) {T R : Nat} {c : M.Client Answer} → Right first t T R c → Holds (moved-by es (T , R)) (go es c)
      all-on []       g = g
      all-on (e ∷ es) g = all-on es (one-on e g)

      text-at : Nat × Nat → Maybe (List Symbol)
      text-at (T , zero)  = just (save (owner-of Q q) first T)
      text-at (T , suc _) = nothing

      text-is : {T R : Nat} {c : M.Client Answer} → Right first t T R c → text c ≡ text-at (T , R)
      text-is (arrived _)    = refl
      text-is (onward _ _ _) = refl

      same-text : (es : List Event) {T R : Nat} {c c′ : M.Client Answer} → Right first t T R c → Right first t T R c′ → text (go es c) ≡ text (go es c′)
      same-text es g g′ = trans (text-is (all-on es g)) (sym (text-is (all-on es g′)))

      after-calls : (ws : List Nat) {T R : Nat} {c : M.Client Answer} → Right first t T R c → Right first t T (R - sum ws) (go (calls ws) c)
      after-calls []               g = g
      after-calls (w ∷ ws) {T} {R} {c} g = subst (λ R → Right first t T R (go (allow w ∷ calls ws) c)) (minus-+ R w (sum ws)) (after-calls ws (one-on (allow w) g))

      in-turn : (es es′ : List Event) (c : M.Client Answer) → go (es ++ es′) c ≡ go es′ (go es c)
      in-turn []       es′ c = refl
      in-turn (e ∷ es) es′ c = in-turn es es′ _

      Place : M.Client Answer → Set
      Place (M.ready h T x) = At first t h T x
      Place _               = ⊤

      place : {T R : Nat} {c : M.Client Answer} → Right first t T R c → Place c
      place (arrived a)    = a
      place (onward _ _ _) = tt

      begins : (h : Keeping) (T : Nat) → T ≤ all-of-it first t → Right first t T T (M.from-number tree first q h T)
      begins h zero    p = arrived (at-start first t h)
      begins h (suc r) p = onward (at-start first t h) refl p

      nothing-left : (a b : Nat) → a ≤ b → a - b ≡ 0
      nothing-left zero    zero    p = refl
      nothing-left zero    (suc b) p = refl
      nothing-left (suc a) zero    ()
      nothing-left (suc a) (suc b) p = nothing-left a b p

  ----------------------------------------------------------------------
  -- In another process

  number-in : {r : Running Q q} {limit : Nat} {text : List Symbol} → Going-on Q r limit text → Nat
  number-in g = Going-on.number g

  resumed : (r : Running Q q) (real : Real Q r) (limit : Nat) (text : List Symbol) (e : text-of Q r ≡ just text) (s : within limit text ≡ true)
            (h : Keeping) (ws : List Nat) (es : List Event) → (let T = number-in (goes-on Q r real limit text e s)) → T ≤ sum ws
          → reply Q (go-on h limit as-stored q text (calls ws ++ es)) ≡ told (lines-then (countdown left-or-there ws T) (run-on Q es r))
  resumed (M.checking _ _ _ _ with-first _) _ limit text ()
  resumed (M.refused with-first _)          _ limit text ()
  resumed {q} r@(M.ready h₀ T x with-first first) real@(_ , (_ , at-place)) limit text e s h ws es p =
    trans (cong (opened-as Q (calls ws ++ es)) (Going-on.admitted-as-stored g h))
    (cong told (trans (as-shown (calls ws ++ es) (Going-on.again g h))
    (trans (cong (λ os → lines-then os end) (Going-on.the-same g h ws es p))
    (trans (lines-after (countdown left-or-there ws T) (shows Q es r) end)
    (cong (lines-then (countdown left-or-there ws T)) (trans (cong (λ m → lines-then (shows Q es r) (ends-with m)) one-text-more) (sym (as-shown es r))))))))
    where
    a = place q first at-place
    g = goes-on Q r real limit text e s
    end = ends-with (text-of Q (after Q (calls ws ++ es) (Going-on.again g h)))
    in-range : T ≤ all-of-it first (tree q)
    in-range = subst (_≤ all-of-it first (tree q)) (spends a) (at-most-all first (tree q) (way a))
    there-again : Right first (tree q) T 0 (after-all tree first q (calls ws) (M.from-number tree first q h T))
    there-again = subst (λ R → Right first (tree q) T R (after-all tree first q (calls ws) (M.from-number tree first q h T))) (nothing-left q first T (sum ws) p) (after-calls q first ws (begins q first h T in-range))
    one-text-more : text-of Q (after Q (calls ws ++ es) (Going-on.again g h)) ≡ text-of Q (after Q es r)
    one-text-more = trans (cong (λ c → text-of Q {q} (c with-first first)) (in-turn q first (calls ws) es _)) (same-text q first es there-again (arrived a))

  ----------------------------------------------------------------------
  -- Refusals

  not-opened : (h : Keeping) (limit : Nat) (w : First) (q : Query) (text : List Symbol) (es : List Event) {why : Refusal}
             → open-text Q limit w q h text ≡ refused why → reply Q (go-on h limit w q text es) ≡ refused why
  not-opened h limit w q text es e = cong (opened-as Q es) e

  other-query : (h : Keeping) (limit : Nat) (w : First) (q q′ : Query) (first T : Nat) (es : List Event) → (q ≡ q′ → ⊥)
              → Σ Refusal λ why → reply Q (go-on h limit w q (save (owner-of Q q′) first T) es) ≡ refused why
  other-query h limit w q q′ first T es n = by (open-text Q limit w q h (save (owner-of Q q′) first T)) refl
    where
    by : (o : Opened Q q) → open-text Q limit w q h (save (owner-of Q q′) first T) ≡ o → Σ Refusal λ why → opened-as Q es (open-text Q limit w q h (save (owner-of Q q′) first T)) ≡ refused why
    by (refused why) e = why , cong (opened-as Q es) e
    by (opened r)    e = ⊥-elim (n (other-query-refused Q limit w q q′ h first T e))
