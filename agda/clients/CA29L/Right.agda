{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29L, what holds of the other ways to make a page, for every client of Saved.Opening, both
-- stores, all numbers, and every way of writing.
--
--   `keeping-is`     CA28R's session is `keeping` with the page made as a whole;
--   `kept-exactly`   whatever makes the page, one that doesn't fit leaves the search as it was;
--   `returning-is`   `returning` does the same as `keeping`, but for the search after a page that
--                    didn't fit: it is the one that a move to its own store would give;
--   `same-text`, `comes-back`, `as-if-kept`   its text is the same. A replay that the credit
--                    covers makes it ready at the same number, and every page then shows what it
--                    would have shown with the search kept;
--   `measuring-is`   what is measured first is what comes the second time;
--   `as-with-half`   so the reply is that of CA28R's session with half of the allowance;
--   `measuring-covered`   all transitions up to the number are made again and charged once. The new
--                    ones of both times are within the allowance. What is sent fits, with the text
--                    after it, or the search is the one from before.
module CA29L.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (Tree; _≤_; ≤-refl)
open import Agda.Builtin.Nat using (_-_; _<_; div-helper)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request; _answers-within_; state-of; more)
open import CA11J.RoundsStores using (Keeping; SessionIn; state-in)
open import CA11J.RoundsStoresCertified using (more-alike; state-alike)
open import CA19J.Runs using (≤-trans; ≤-both; +-suc)
open import CA20J.Checkpoint using (all-of-it)
open import CA21A.Counting using (ReplyIn; reply-in; more-counted-in; answers-in; left-in; transitions-in; uncounted-in)
open import CA21A.Exact using (same-reply-in)
open import CA21D.Checking using (smaller)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (Client; client; Standing; ready; begun; settled; granted; step; _costing_then_) renaming (refused to is-refused)
import CA23D.Within as W
open import CA24O.Opening using (_from-first_)
open import CA26H.Paged as P using (within-pages)
import CA26H.Right as HR
open import CA27I.Bounded as B using (_with-room_confirmed_)
open import Saved.Funded as F using (Event; work; page; move-to; Seen; passed; answered; Funded; _charging_and_)
open import Saved.Opening using (Queries)
open import CA28R.Session
open import CA29L.Page

private
  variable
    A : Set

  not-less : (a b : Nat) → (a < b) ≡ false → b ≤ a
  not-less a       zero    e = tt
  not-less (suc a) (suc b) e = not-less a b e

  not-below : (a b : Nat) → b ≤ a → (a < b) ≡ false
  not-below a       zero    p = refl
  not-below (suc a) (suc b) p = not-below a b p

  below : (a b : Nat) → (a < b) ≡ true → suc a ≤ b
  below zero    (suc b) e = tt
  below (suc a) (suc b) e = below a b e

  no : (n : Nat) → suc n ≤ n → ⊥
  no (suc n) p = no n p

  is-second : (a b : Nat) → b ≤ a → smaller a b ≡ b
  is-second a b p with a < b in e
  ... | false = refl
  ... | true  = ⊥-elim (no a (≤-trans (suc a) b a (below a b e) p))

  all-gone : (n : Nat) → n - n ≡ 0
  all-gone zero    = refl
  all-gone (suc n) = all-gone n

  antisym : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
  antisym zero    zero    p q = refl
  antisym (suc a) (suc b) p q = cong suc (antisym a b p q)

  two-halves : (n : Nat) → half n + half n ≤ n
  two-halves zero          = tt
  two-halves (suc zero)    = tt
  two-halves (suc (suc n)) = subst (λ h → h + h ≤ suc (suc n)) (sym (one-more 0 n)) (subst (_≤ suc n) (sym (+-suc (half n) (half n))) (two-halves n))
    where
    one-more : (k n : Nat) → div-helper (suc k) 1 n 1 ≡ suc (div-helper k 1 n 1)
    one-more k zero          = refl
    one-more k (suc zero)    = refl
    one-more k (suc (suc n)) = one-more (suc k) n

------------------------------------------------------------------------
-- Two sessions at one number, in any stores

module _ (first : Nat) (t : Tree A) where

  private
    its-answers : {h : Keeping} {T : Nat} {x : SessionIn h A} (r : Request) → W.At first t h T x → answers-in (more-counted-in h r x) ≡ fst (more r (W.left-after first t T))
    its-answers {h} {T} {x} r a = trans (firsts (more-counted-in h r x)) (trans (cong fst (same-reply-in h r x)) (fst (more-alike h r x (W.left-after first t T) (W.alike-at first t a))))
      where
      firsts : (m : ReplyIn h A) → answers-in m ≡ fst (uncounted-in m)
      firsts (reply-in _ _ _) = refl

    -- What a page shows, from the parts of its reply.
    shown-by : {h : Keeping} (T : Nat) → ReplyIn h A → F.Shown A
    shown-by {h} T a = answered (answers-in a) (T + transitions-in a) (state-in h (left-in a))

  -- A page of either has the same answers, comes to the same number, and says the same of the end.
  same-page : {h h′ : Keeping} {T : Nat} {x : SessionIn h A} {y : SessionIn h′ A} (r : Request) → W.At first t h T x → W.At first t h′ T y → shown-by T (more-counted-in h r x) ≡ shown-by T (more-counted-in h′ r y)
  same-page {h} {h′} {T} {x} {y} r a b =
    let n , a′ = W.request-at first t r a ; m , b′ = W.request-at first t r b
        same = trans n (sym m)
        same-state = trans (state-alike h _ _ (W.alike-at first t a′)) (trans (cong (λ k → state-of (W.left-after first t (T + k))) same) (sym (state-alike h′ _ _ (W.alike-at first t b′))))
    in parts (trans (its-answers r a) (sym (its-answers r b))) same same-state
    where
    parts : {vs ws : List A} {n m : Nat} {s s′ : _} → vs ≡ ws → n ≡ m → s ≡ s′ → answered vs (T + n) s ≡ answered ws (T + m) s′
    parts refl refl refl = refl

------------------------------------------------------------------------
-- A client of Saved.Opening

module _ (Q : Queries) where
  open Queries Q

  private variable
    q : Query

  private
    marked-is : (r : Funded Q q) (R : Nat) (k : Bool) → B.marked Q r R k ≡ (r with-room R confirmed k)
    marked-is r R true  = refl
    marked-is r R false = refl

    ready-then : (k : Bool) → B.either Q k true ≡ true
    ready-then true  = refl
    ready-then false = refl

    -- One page of a ready search, by the parts of its reply.
    paged : {h : Keeping} (T C first : Nat) → ReplyIn h Answer → F.Handled Q q
    paged {h = h} T C first a = passed (answered (answers-in a) (T + transitions-in a) (state-in h (left-in a))) charging 0 and (client (T + transitions-in a) C (ready h (left-in a)) from-first first)

    page-is : {h : Keeping} (T C first : Nat) (r : Request) (x : SessionIn h Answer) → F.handle Q {q} (page r) (client T C (ready h x) from-first first) ≡ paged T C first (more-counted-in h r x)
    page-is {h = h} T C first r x with more-counted-in h r x
    ... | reply-in _ _ _ = refl

    after-of : F.Handled Q q → Client Answer
    after-of (_ charging _ and (c from-first _)) = c

    first-of : F.Handled Q q → Nat
    first-of (_ charging _ and (_ from-first first)) = first

  shown-now : F.Handled Q q → Seen Answer
  shown-now (o charging _ and _) = o

  -- A client that is ready at the number T, with some session of the search in q.
  record Ready-at (q : Query) (h : Keeping) (T first : Nat) (c : Client Answer) : Set where
    constructor ready-at
    field
      {credit}   : Nat
      {its}      : SessionIn h Answer
      is-ready   : c ≡ client T credit (ready h its)
      at-number  : W.At first (tree q) h T its

  -- A replay of all T transitions with enough credit gets there, if the search has so many.
  comes-back : (h : Keeping) (T C first : Nat) → T ≤ C → T ≤ all-of-it first (tree q) → Ready-at q h T first (W.client-of (step tree first q (work T) (begun tree first q h T C)))
  comes-back {q} h zero    C first p e = ready-at refl (W.at-start first (tree q) h)
  comes-back {q} h (suc r) C first p e = ready-at (trans (W.after-work tree first q h (suc r) (suc r) C r x₀) (cong (λ n → client (suc r) (C - u) (settled h n (left-in a))) none-missing))
      (subst (λ d → W.At first (tree q) h d (left-in a)) all (snd (W.request-at first (tree q) (CA23D.Limited.whole g) (W.at-start first (tree q) h))))
    where
    x₀ = CA11J.RoundsStores.by-rounds-in h first (tree q)
    g  = granted (suc r) C (suc r)
    a  = more-counted-in h (CA23D.Limited.whole g) x₀
    u  = transitions-in a
    g-is : g ≡ suc r
    g-is = trans (cong (smaller (suc r)) (is-second C (suc r) p)) (is-second (suc r) (suc r) (≤-refl r))
    all : u ≡ suc r
    all with W.call-at first (tree q) g (W.at-start first (tree q) h)
    ... | most , inl i = trans i g-is
    ... | most , inr i = antisym u (suc r) (subst (u ≤_) g-is most) (subst (suc r ≤_) (sym i) e)
    none-missing : suc r - u ≡ 0
    none-missing = trans (cong (suc r -_) all) (all-gone r)

  ----------------------------------------------------------------------
  -- With a way of writing

  module _ (frame : Shows Answer → List Symbol) (notice : List Symbol) where
    open Sending Q frame notice

    search-of : Session Q q → Funded Q q
    search-of (r with-room _ confirmed _ with-pages _) = r

    text-of : Session Q q → List Symbol
    text-of = last-text

    -- CA28R's session makes the page as a whole.
    keeping-is : (e : Event) (s : Session Q q) → keeping Q frame notice (F.handle Q) e s ≡ handle e s
    keeping-is e@(page _) (r with-room R confirmed k with-pages P) with R < length notice + length (B.position Q r)
    ... | true  = refl
    ... | false = refl
    keeping-is (work _)    s = refl
    keeping-is (move-to _) s = refl

    -- However the page is made, one that doesn't fit leaves the search.
    kept-exactly : (make : Making Q) (k : Request) (s : Session Q q) {n m : Nat} {s′ : Session Q q} → keeping Q frame notice make (page k) s ≡ (withheld again n new m then s′) → search-of s′ ≡ search-of s
    kept-exactly make r (c with-room R confirmed k with-pages P) i with R < length notice + length (B.position Q c)
    kept-exactly make r (c with-room R confirmed k with-pages P) () | true
    kept-exactly make r (c with-room R confirmed k with-pages P) i  | false = by (make (within-pages P (page r)) c) i
      where
      after : Sent _ → Funded Q _
      after (shut s)                               = search-of s
      after (given _ again _ new _ then _)          = c
      after (withheld again _ new _ then s)         = search-of s
      of-marked : (r : Funded Q _) (R : Nat) (k : Bool) {P : Nat} → search-of (B.marked Q r R k with-pages P) ≡ r
      of-marked r R true  = refl
      of-marked r R false = refl
      by : (H : F.Handled Q _) {n m : Nat} {s′ : Session Q _} → taken (tried (P.number-of Q c)) (page r) (just c) R k P H ≡ (withheld again n new m then s′) → search-of s′ ≡ c
      by (o charging n and r′) i = trans (sym (cong after i)) (short (R < length (frame (named P (page r) o)) + length (B.position Q r′)))
        where
        short : (b : Bool) → after (settle b (just c) R k P (named P (page r) o) n (tried (P.number-of Q c) o) r′) ≡ c
        short true  = of-marked c (R - length notice) (B.either Q k (B.is-ready Q c))
        short false = refl

    ----------------------------------------------------------------------
    -- Without the old search

    -- The search after a notice is let go for the one of a move to the same store. The rest is as it was.
    let-go : Sent q → Sent q
    let-go {q} (withheld again n new m then (client T C (ready h _) from-first first with-room R confirmed k with-pages P)) = withheld again n new m then (begun tree first q h T C from-first first with-room R confirmed k with-pages P)
    let-go x = x

    returning-is : {h : Keeping} (make : Making Q) (r : Request) (T C first : Nat) (x : SessionIn h Answer) (R : Nat) (k : Bool) (P : Nat) → T ≤ C
                 → let s = client T C (ready h x) from-first first with-room R confirmed k with-pages P in returning Q frame notice make {q} (page r) s ≡ let-go (keeping Q frame notice make (page r) s)
    returning-is {q = q} {h = h} make r T C first x R k P p rewrite not-below C T p with R < length notice + length (B.position Q {q} (client T C (ready h x) from-first first))
    ... | true  = refl
    ... | false = by (make (within-pages P (page r)) c)
      where
      c : Funded Q q
      c = client T C (ready h x) from-first first
      by : (H : F.Handled Q q) → sent-or-returned Q frame notice (page r) h T C first R k P H ≡ let-go (taken (tried T) (page r) (just c) R k P H)
      by (o charging n and r′) with R < length (frame (named P (page r) o)) + length (B.position Q r′)
      ... | false = refl
      ... | true rewrite ready-then k = refl

    -- The text to store is the same, and may be sent at once.
    same-text : {h : Keeping} (T C first : Nat) (x : SessionIn h Answer) (R : Nat) (k : Bool) (P : Nat) → text-of {q} (back-at Q frame notice h T C first R k P) ≡ text-of (client T C (ready h x) from-first first with-room R confirmed true with-pages P)
    same-text T C first x R k P rewrite ready-then k = refl

    ----------------------------------------------------------------------
    -- Twice

    -- Looks at the page of the search itself, and not at that of the new search.
    at-once : Event → (T R P : Nat) → Funded Q q → F.Handled Q q → Sent q
    at-once e T R P r H = judge Q frame notice e T R P r H H

    private
      number-shown : {A : Set} → F.Shown A → Nat
      number-shown (answered _ n _) = n
      number-shown _                = 0

      measured-from : (h : Keeping) (T first : Nat) (e : Event) → measured Q frame notice {q} h T first e ≡ F.handle Q e (W.client-of (step tree first q (work T) (begun tree first q h T T)) from-first first)
      measured-from {q} h T first e with step tree first q (work T) (begun tree first q h T T)
      ... | _ costing _ then _ = refl

    measuring-is : {h : Keeping} (r : Request) (T C first : Nat) (x : SessionIn h Answer) (R : Nat) (k : Bool) (P : Nat) → T ≤ C → W.At first (tree q) h T x
                 → (R < length notice + length (B.position Q {q} (client T C (ready h x) from-first first))) ≡ false
                 → let c = client T (C - T) (ready h x) from-first first in
                   measuring Q frame notice {q} (page r) (client T C (ready h x) from-first first with-room R confirmed k with-pages P) ≡ at-once (page r) T R P c (F.handle Q (within-pages (half P) (page r)) c)
    measuring-is {q} {h} r@(n answers-within m) T C first x R k P p a open′ rewrite open′ | not-below C T p = by (comes-back h T T first (≤-refl T) (W.within-all first (tree q) a))
      where
      r′ : Request
      r′ = n answers-within smaller m (half P)
      c : Funded Q q
      c = client T (C - T) (ready h x) from-first first
      H : F.Handled Q q
      H = F.handle Q (page r′) c
      -- The whole decision looks at what is shown, and the number after it is in that.
      from-shown : F.Shown Answer → Sent q
      from-shown u = decided Q frame notice (page r) T R P c H (R < length (frame (named (half P) (page r) (passed u))) + length (B.position Q {q} (client (number-shown u) 0 is-refused from-first first))) (tried T (passed u))
      by : Ready-at q h T first (W.client-of (step tree first q (work T) (begun tree first q h T T))) → judge Q frame notice (page r) T R P c H (measured Q frame notice h T first (page r′)) ≡ at-once (page r) T R P c H
      by (ready-at {C′} {y} i b) =
        trans (cong (judge Q frame notice (page r) T R P c H) (trans (measured-from h T first (page r′)) (trans (cong (λ z → F.handle Q (page r′) (z from-first first)) i) (page-is T C′ first r′ y))))
          (trans (cong from-shown (same-page first (tree q) r′ b a))
            (sym (cong (judge Q frame notice (page r) T R P c H) (page-is T (C - T) first r′ x))))

    ----------------------------------------------------------------------
    -- What is spent and sent

    private
      within-half : (T C P first : Nat) (r : Request) (z : Standing Answer) → tried T (shown-now (F.handle Q {q} (within-pages P (page r)) (client T C z from-first first))) ≤ P
      within-half {q} T C P first r z with step tree first q (within-pages P (page r)) (client T C z) | HR.step-within tree first q P (page r) T C z
      ... | _ costing _ then _ | p = p

    -- Of a page that is made twice: all T transitions are made again, and paid. The new ones of both
    -- times are within the allowance. What is sent fits beside the text, or the search is the one
    -- from before, with the same session.
    Covered : (T R P : Nat) → Funded Q q → Sent q → Set
    Covered T R P r (shut _)                          = ⊥
    Covered T R P r (given u again n new m then s)    = (n ≡ T) × ((m ≤ P) × (length (frame u) + length (text-of s) ≤ R))
    Covered T R P r (withheld again n new m then s)   = (n ≡ T) × ((m ≤ half P) × (search-of s ≡ r))

    twice-covered : (e : Event) (T R P : Nat) (r : Funded Q q) (H : F.Handled Q q) → tried T (shown-now H) ≤ half P → Covered T R P r (at-once e T R P r H)
    twice-covered e T R P r (o charging n and r′) p = by (R < length (frame (named (half P) e o)) + length (B.position Q r′)) refl
      where
      m = tried T o
      by : (short : Bool) → (R < length (frame (named (half P) e o)) + length (B.position Q r′)) ≡ short → Covered T R P r (decided Q frame notice e T R P r (o charging n and r′) short m)
      by true  i = refl , (p , refl)
      by false i = refl , (≤-trans (m + m) (half P + half P) P (≤-both m (half P) m (half P) p p) (two-halves P) , not-less R (length (frame (named (half P) e o)) + length (B.position Q r′)) i)

    measuring-covered : {h : Keeping} (r : Request) (T C first : Nat) (x : SessionIn h Answer) (R : Nat) (k : Bool) (P : Nat) → T ≤ C → W.At first (tree q) h T x
                      → (R < length notice + length (B.position Q {q} (client T C (ready h x) from-first first))) ≡ false
                      → Covered T R P (client T (C - T) (ready h x) from-first first) (measuring Q frame notice {q} (page r) (client T C (ready h x) from-first first with-room R confirmed k with-pages P))
    measuring-covered {q} {h} r T C first x R k P p a open′ =
      subst (Covered T R P c) (sym (measuring-is r T C first x R k P p a open′)) (twice-covered (page r) T R P c (F.handle Q (within-pages (half P) (page r)) c) (within-half {q = q} T (C - T) (half P) first r (ready h x)))
      where c = client T (C - T) (ready h x) from-first first

    -- And the reply is that of CA28R's session with half of the allowance.
    reply-of : Sent q → Maybe (Reply Q)
    reply-of (shut _)               = nothing
    reply-of (o again _ new _ then _) = just o

    as-with-half : {h : Keeping} (r : Request) (T C first : Nat) (x : SessionIn h Answer) (R : Nat) (k : Bool) (P : Nat) → T ≤ C → W.At first (tree q) h T x
                 → let c = client T C (ready h x) from-first first in
                   reply-of (measuring Q frame notice {q} (page r) (c with-room R confirmed k with-pages P)) ≡ reply-of (handle (page r) (c with-room R confirmed k with-pages half P))
    as-with-half {q} {h} r T C first x R k P p a = by (R < length notice + length (B.position Q {q} c)) refl
      where
      c c′ : Funded Q q
      c  = client T C (ready h x) from-first first
      c′ = client T (C - T) (ready h x) from-first first
      e′ = within-pages (half P) (page r)
      -- The credit isn't in the reply, nor in the text.
      alike : (a : ReplyIn h Answer) → reply-of (at-once (page r) T R P c′ (paged T (C - T) first a)) ≡ reply-of (taken (tried T) (page r) (just c) R k (half P) (paged T C first a))
      alike a with R < length (frame (named (half P) (page r) (seen-in a))) + length (B.position Q {q} (client (T + transitions-in a) C (ready h (left-in a)) from-first first))
        where
        seen-in : ReplyIn h Answer → Seen Answer
        seen-in a = passed (answered (answers-in a) (T + transitions-in a) (state-in h (left-in a)))
      ... | true  = refl
      ... | false = refl
      by : (b : Bool) → (R < length notice + length (B.position Q {q} c)) ≡ b → reply-of (measuring Q frame notice (page r) (c with-room R confirmed k with-pages P)) ≡ reply-of (unless b (page r) c R k (half P))
      by true  i rewrite i = refl
      by false i = trans (cong reply-of (measuring-is r T C first x R k P p a i))
        (trans (cong (λ H → reply-of (at-once (page r) T R P c′ H)) (page-is T (C - T) first _ x))
          (trans (alike _) (cong (λ H → reply-of (taken (tried T) (page r) (just c) R k (half P) H)) (sym (page-is T C first _ x)))))

  ----------------------------------------------------------------------
  -- After a move to its own number

  -- A replay that is covered makes the search ready, and each page then shows just what it would have
  -- shown on the search that was let go.
  as-if-kept : {h : Keeping} (r : Request) (T C first : Nat) (x : SessionIn h Answer) → T ≤ C → W.At first (tree q) h T x
             → shown-now (F.handle Q (page r) (W.client-of (step tree first q (work T) (begun tree first q h T C)) from-first first)) ≡ shown-now (F.handle Q {q} (page r) (client T C (ready h x) from-first first))
  as-if-kept {q} {h} r T C first x p a = by (comes-back h T C first p (W.within-all first (tree q) a))
    where
    by : Ready-at q h T first (W.client-of (step tree first q (work T) (begun tree first q h T C))) → _
    by (ready-at {C′} {y} i b) = trans (cong (λ z → shown-now (F.handle Q {q} (page r) (z from-first first))) i)
      (trans (cong shown-now (page-is {q = q} T C′ first r y)) (trans (cong passed (same-page first (tree q) r b a)) (sym (cong shown-now (page-is {q = q} T C first r x)))))
