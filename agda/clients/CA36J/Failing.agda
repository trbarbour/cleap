{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36J, reopenings that don't succeed, after any number that did, for any `Queries`:
--
--   `too-few`   the calls allow less than the number: every line only says what is missing, there is
--               no page, and no text to store;
--   `not-taken` a text that is refused, such as a malformed one: no line and no text.
--
-- So nothing is added to what a user has, and the last text still works (CA36J.Stops.Kept).
module CA36J.Failing where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import Agda.Builtin.Nat using (_-_)
open import CA11J.Rounds using (Request)
open import CA11J.RoundsStores using (Keeping; list)
open import CA20J.Checkpoint using (all-of-it; at-most-all)
open import CA22B.Text using (Symbol)
open import CA22M.Client as M using (Event; allow; page; Shown; there; missing; no-such-number; verdict)
open import CA22M.Exact using (sum; calls; At; at-start; spends; way; after-all; Right; arrived; onward; right-next)
open import Saved.Header using (Refusal; as-stored; within)
open import Saved.HeaderRight using (one-text)
open import Saved.Opening
open import Saved.OpeningRight
open import Saved.Replies
open import Saved.RepliesRight
open import CA35I.Whole using (pages; rows; last-number; lines-in; text-in)
open import CA36J.Stops

module _ (Q : Queries) (q : Queries.Query Q) (first : Nat) where
  open Queries Q

  private
    t  = tree q
    go = after-all tree first q

    -- Lines of calls have no rows, whatever the client is.
    quiet-verdict : (c : M.Client Answer) → Silent (verdict c ∷ [])
    quiet-verdict (M.checking _ _ r _) = record { no-rows = refl ; same-status = λ _ → refl ; same-number = λ _ → refl }
    quiet-verdict (M.ready _ _ _)      = record { no-rows = refl ; same-status = λ _ → refl ; same-number = λ _ → refl }
    quiet-verdict M.refused            = record { no-rows = refl ; same-status = λ _ → refl ; same-number = λ _ → refl }

    shown-by : List Event → M.Client Answer → List (Shown Answer)
    shown-by = M.show-all tree first q

    quiet-calls : (ws : List Nat) (es : List Event) (c : M.Client Answer) → Silent (shown-by es (go (calls ws) c)) → Silent (shown-by (calls ws ++ es) c)
    quiet-calls []       es c s = s
    quiet-calls (w ∷ ws) es (M.checking h T r x) s = silent-then _ (quiet-verdict (go (allow w ∷ []) (M.checking h T r x))) (quiet-calls ws es _ s)
    quiet-calls (w ∷ ws) es (M.ready h T x)      s = silent-then _ (quiet-verdict (go (allow w ∷ []) (M.ready h T x))) (quiet-calls ws es _ s)
    quiet-calls (w ∷ ws) es M.refused            s = silent-then _ (quiet-verdict (go (allow w ∷ []) M.refused)) (quiet-calls ws es _ s)

    quiet-pages : (rs : List Request) (h : Keeping) (T r : Nat) (x : _) → Silent (shown-by (pages rs) (M.checking h T r x))
    quiet-pages []        h T r x = silent-none
    quiet-pages (_ ∷ rs)  h T r x = silent-then _ (quiet-verdict (M.checking h T r x)) (quiet-pages rs h T r x)

    unmoved : (rs : List Request) (h : Keeping) (T r : Nat) (x : _) → go (pages rs) (M.checking h T r x) ≡ M.checking h T r x
    unmoved []       h T r x = refl
    unmoved (_ ∷ rs) h T r x = unmoved rs h T r x

    in-turn : (es es′ : List Event) (c : M.Client Answer) → go (es ++ es′) c ≡ go es′ (go es c)
    in-turn []       es′ c = refl
    in-turn (e ∷ es) es′ c = in-turn es es′ _

    minus-+ : (a b c : Nat) → (a - b) - c ≡ a - (b + c)
    minus-+ a       zero    c       = refl
    minus-+ zero    (suc b) zero    = refl
    minus-+ zero    (suc b) (suc c) = refl
    minus-+ (suc a) (suc b) c       = minus-+ a b c

    nothing-less : (w : Nat) → zero - w ≡ zero
    nothing-less zero    = refl
    nothing-less (suc w) = refl

    one-call : (w : Nat) {T R : Nat} {c : M.Client Answer} → Right first t T R c → Right first t T (R - w) (go (allow w ∷ []) c)
    one-call w {T} (arrived {h} {x} a) = subst (λ R → Right first t T R (M.ready h T x)) (sym (nothing-less w)) (arrived a)
    one-call w     g@(onward _ _ _) = snd (snd (right-next first t tree q refl (allow w) g))

    after-calls : (ws : List Nat) {T R : Nat} {c : M.Client Answer} → Right first t T R c → Right first t T (R - sum ws) (go (calls ws) c)
    after-calls []                       g = g
    after-calls (w ∷ ws) {T} {R} {c} g = subst (λ R → Right first t T R (go (allow w ∷ calls ws) c)) (minus-+ R w (sum ws)) (after-calls ws (one-call w g))

    some-left : (T w : Nat) → suc w ≤ T → Σ Nat λ m → T - w ≡ suc m
    some-left (suc T) zero    p = T , refl
    some-left (suc T) (suc w) p = some-left T w p

    -- A client that waits for calls shows no page and has no text.
    Waits : List Request → Nat → M.Client Answer → Set
    Waits rs zero    c = ⊤
    Waits rs (suc _) c = Silent (shown-by (pages rs) c) × (text-of Q {q} (go (pages rs) c with-first first) ≡ nothing)

    waiting : (rs : List Request) {T R : Nat} {c : M.Client Answer} → Right first t T R c → Waits rs R c
    waiting rs (arrived _)                    = tt
    waiting rs (onward {h} {d} {r} {x} _ _ _) = quiet-pages rs h _ r x , cong (λ c → text-of Q {q} (c with-first first)) (unmoved rs h _ r x)

    began-range : (h : Keeping) (T : Nat) → T ≤ all-of-it first t → Right first t T T (M.from-number tree first q h T)
    began-range h zero    p = arrived (at-start first t h)
    began-range h (suc r) p = onward (at-start first t h) refl p

    Place : M.Client Answer → Set
    Place (M.ready h T x) = At first t h T x
    Place _               = ⊤

    place : {T R : Nat} {c : M.Client Answer} → Right first t T R c → Place c
    place (arrived a)    = a
    place (onward _ _ _) = tt

    -- What a reopening gives, for the text of any search that is where it says
    short : (c : M.Client Answer) (real : Real Q {q} (c with-first first)) (h : Keeping) (limit : Nat) (text : List Symbol) (e : text-of Q {q} (c with-first first) ≡ just text) (s : within limit text ≡ true) (ws : List Nat) (rs : List Request)
          → suc (sum ws) ≤ number-in Q (goes-on Q (c with-first first) real limit text e s) → Silent (lines-in (went-on Q q first h limit text ws rs)) × (text-in (went-on Q q first h limit text ws rs) ≡ nothing)
    short (M.checking _ _ _ _) _ h limit text ()
    short M.refused            _ h limit text ()
    short c@(M.ready h₀ T x) real@(_ , (_ , at-place)) h limit text e s ws rs p =
        subst Silent (sym (trans (cong lines-in is-told) (run-lines Q es again))) (quiet-calls ws (pages rs) _ (fst waits))
      , trans (cong text-in is-told) (trans (run-end Q es again) (trans (cong (λ c → text-of Q {q} (c with-first first)) (in-turn (calls ws) (pages rs) _)) (snd waits)))
      where
      es = calls ws ++ pages rs
      again : Running Q q
      again = M.from-number tree first q h T with-first first
      a = place at-place
      is-told : went-on Q q first h limit text ws rs ≡ told (run-on Q es again)
      is-told = cong (opened-as Q es) (Going-on.admitted-as-stored (goes-on Q (c with-first first) real limit text e s) h)
      there-again : Right first t T (T - sum ws) (go (calls ws) (M.from-number tree first q h T))
      there-again = after-calls ws (began-range h T (subst (_≤ all-of-it first t) (spends a) (at-most-all first t (way a))))
      waits : Waits rs (suc (fst (some-left T (sum ws) p))) (go (calls ws) (M.from-number tree first q h T))
      waits = waiting rs (subst (λ R → Right first t T R (go (calls ws) (M.from-number tree first q h T))) (snd (some-left T (sum ws) p)) there-again)

  too-few : {rs : List Request} {os : List (Shown Answer)} {text : List Symbol} → Kept Q q first rs os text
          → (h : Keeping) (limit : Nat) (ws : List Nat) (rs′ : List Request) → within limit text ≡ true → suc (sum ws) ≤ last-number 0 os
          → Silent (lines-in (went-on Q q first h limit text ws rs′)) × (text-in (went-on Q q first h limit text ws rs′) ≡ nothing)
  too-few {rs} {os} {text} k h limit ws rs′ s p = short (go (pages rs) (M.from-number tree first q list 0)) real h limit text e s ws rs′ (subst (suc (sum ws) ≤_) number p)
    where
    e : text-of Q (after Q (pages rs) (from-the-start Q q first list)) ≡ just text
    e = trans (sym (run-end Q (pages rs) (from-the-start Q q first list))) (never-stopped Q q first list k)
    real = real-after Q (pages rs) (from-the-start Q q first list) (real-start Q q first list)
    is = goes-on Q (after Q (pages rs) (from-the-start Q q first list)) real limit text e s
    number : last-number 0 os ≡ number-in Q is
    number = snd (snd (one-text (owner-of Q q) (owner-of Q q) _ _ _ _ (trans (sym (its-text Q q first k)) (Going-on.its-text is))))

  not-taken : (h : Keeping) (limit : Nat) (text : List Symbol) (ws : List Nat) (rs : List Request) (why : Refusal) → open-text Q limit as-stored q h text ≡ refused why
            → went-on Q q first h limit text ws rs ≡ refused why
  not-taken h limit text ws rs why e = not-opened Q h limit as-stored q text (calls ws ++ pages rs) e
