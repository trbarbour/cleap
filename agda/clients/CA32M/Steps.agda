{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32M, one command at the second desk, for every client of Saved.Opening. The desk has room for
-- all that is said here. `CA32M.Right` has the room, the caller, and what follows for both desks.
--
--   `opening-is`   the search's own text is opened if its number is covered, and T are set aside;
--   `unpaid-is`    otherwise the desk names both numbers, and nothing is open afterwards;
--   `replay-is`    one call replays all T, if the search has so many transitions;
--   `page-is`      a page of a ready search says what the search that never stopped says from T on, and
--                  the number goes on by the new transitions.
module CA32M.Steps where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_; ≤-refl; ≤-suc)
open import Agda.Builtin.Nat using (_-_; _<_)
open import CA11J.Rounds using (Request; _answers-within_; Session; more; by-rounds; state-of)
open import CA11J.RoundsStores using (SessionIn; state-in; by-rounds-in) renaming (Keeping to Store)
open import CA11J.RoundsStoresCertified using (more-alike; state-alike)
open import CA19J.Runs using (≤-trans; +-zero; +-suc; used-by; stepped-+; more-is-stepped)
open import CA20J.Checkpoint using (all-of-it)
open import CA21A.Counting using (ReplyIn; reply-in; more-counted-in; uncounted-in; answers-in; transitions-in; left-in)
open import CA21A.Exact using (same-reply-in)
open import CA21D.Checking using (smaller)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (client; replaying; ready; work; page; there; answered; missing-from; settled; granted; turned)
open import CA23D.Within as W using (At; left-after)
open import CA24A.Declining as G using (Guarded)
open import CA25I.Desk using (held; open-text; tell; count)
open import CA25J.Frugal using (Walked; came; ran-out; walk; walked)
import CA26Q.Desk as D
import CA26Q.Right as R
open D using (reserving)
open import CA27Q.Shared as S using (seen_replaying_adding_reading_leaving_; _with-pages_; cut-to)
open import CA29K.Room using (larger)
open import Saved.Header using (as-stored; save; within)
open import Saved.HeaderRight using (own)
open import Saved.Opening using (Queries; owner-of)

module Numbers where
  not-below : (a b : Nat) → b ≤ a → (a < b) ≡ false
  not-below a       zero    p = refl
  not-below (suc a) (suc b) p = not-below a b p

  below : (a b : Nat) → suc a ≤ b → (a < b) ≡ true
  below zero    (suc b) p = refl
  below (suc a) (suc b) p = below a b p

  up-to : (a n : Nat) → a ≤ a + n
  up-to zero    n = tt
  up-to (suc a) n = up-to a n

  up-from : (n a : Nat) → a ≤ n + a
  up-from zero    a = ≤-refl a
  up-from (suc n) a = ≤-suc a (n + a) (up-from n a)

  beyond : (a n : Nat) → (a + n) - a ≡ n
  beyond zero    n = refl
  beyond (suc a) n = beyond a n

  rest-covered : (u m C : Nat) → u + m ≤ C → m ≤ C - u
  rest-covered zero    m C       p = p
  rest-covered (suc u) m (suc C) p = rest-covered u m C p

  larger-both : (a b c : Nat) → larger a b ≤ c → (a ≤ c) × (b ≤ c)
  larger-both a b c p with a < b in e
  ... | true  = ≤-trans a b c (from a b e) p , p
    where
    from : (a b : Nat) → (a < b) ≡ true → a ≤ b
    from zero    b       e = tt
    from (suc a) (suc b) e = from a b e
  ... | false = p , ≤-trans b a c (from a b e) p
    where
    from : (a b : Nat) → (a < b) ≡ false → b ≤ a
    from a       zero    e = tt
    from (suc a) (suc b) e = from a b e

  smaller-is : (a b : Nat) → a ≤ b → smaller a b ≡ a
  smaller-is a b p with a < b in e
  ... | true  = refl
  ... | false = same b a (from a b e) p
    where
    from : (a b : Nat) → (a < b) ≡ false → b ≤ a
    from a       zero    e = tt
    from (suc a) (suc b) e = from a b e
    same : (b a : Nat) → b ≤ a → a ≤ b → b ≡ a
    same zero    zero    p q = refl
    same (suc b) (suc a) p q = cong suc (same b a p q)

open Numbers

module _ (Q : Queries) where
  open Queries Q
  private module Inner = S.Serving Q reserving

  -- The search as it is, with the number T that it has reached, whatever store and history it has.
  module _ (q : Query) (first : Nat) where
    private t = tree q

    after-it : Nat → Session Answer
    after-it = left-after first t

    -- What a page says of the search that never stopped, at T with y left.
    saying : Request → Nat → Session Answer → S.Seen Q
    saying r T y = S.passed (D.told (G.passed (answered (fst (more r y)) (T + used-by r y) (state-of (snd (more r y))))))

    left-later : (T : Nat) (r : Request) → after-it (T + used-by r (after-it T)) ≡ snd (more r (after-it T))
    left-later T r = trans (cong snd (stepped-+ T (used-by r (after-it T)) (by-rounds first t))) (sym (cong snd (more-is-stepped r (after-it T))))

    private
      -- One page at a store.
      record Paged-in {h : Store} (T : Nat) (r : Request) (m : ReplyIn h Answer) : Set where
        field
          answers : answers-in m ≡ fst (more r (after-it T))
          number  : transitions-in m ≡ used-by r (after-it T)
          state   : state-in h (left-in m) ≡ state-of (snd (more r (after-it T)))
          further : At first t h (T + used-by r (after-it T)) (left-in m)

      paged-in : {h : Store} {T : Nat} {x : SessionIn h Answer} (r : Request) → At first t h T x → Paged-in T r (more-counted-in h r x)
      paged-in {h} {T} {x} r a = record
        { answers = trans (firsts (more-counted-in h r x)) (trans (cong fst (same-reply-in h r x)) (fst (more-alike h r x (after-it T) (W.alike-at first t a))))
        ; number  = n
        ; state   = trans (state-alike h _ (after-it (T + used-by r (after-it T))) (W.alike-at first t b)) (cong state-of (left-later T r))
        ; further = b
        }
        where
        n = fst (W.request-at first t r a)
        b = subst (λ n → At first t h (T + n) (left-in (more-counted-in h r x))) n (snd (W.request-at first t r a))
        firsts : (m : ReplyIn h Answer) → answers-in m ≡ fst (uncounted-in m)
        firsts (reply-in _ _ _) = refl

    -- The desk with this search alone, ready at T.
    alone : (C P I S T : Nat) (h : Store) → SessionIn h Answer → S.Desk Q
    alone C P I S T h x = D.desk C I S 1 ((0 , held q first T (ready h x)) ∷ []) with-pages P

    page-is : (r : Request) (C P I S T : Nat) (h : Store) (x : SessionIn h Answer) → At first t h T x → Request.quota r ≤ P
            → let u = used-by r (after-it T) in
              Σ (SessionIn h Answer) λ x′ → At first t h (T + u) x′ × (Inner.serve-one (tell 0 (page r)) (alone C P I S T h x) ≡ (seen saying r T (after-it T) replaying 0 adding u reading 0 leaving alone C (P - u) I S (T + u) h x′))
    page-is r@(k answers-within n) C P I S T h x a p = left-in m , (Paged-in.further g , trans (by-number T) (settles m refl g))
      where
      m = more-counted-in h r x
      g = paged-in r a
      u = used-by r (after-it T)
      hs = (0 , held q first T (ready h x)) ∷ []
      inner = D.Serving.serve-one Q reserving (tell 0 (page (cut-to P r))) (D.desk C I S 1 hs)
      by-number : (T′ : Nat) → Inner.page-for 0 r P T′ (D.desk C I S 1 hs) ≡ S.settle Q P T′ r inner
      by-number zero    = refl
      by-number (suc _) = refl
      after-page : ReplyIn h Answer → S.Served Q
      after-page m = S.settle Q P T r (D.Serving.answered-by Q reserving [] q first I S 1 0 [] (G.let-through (turned h T C m)))
      written-out : (m : ReplyIn h Answer) → answers-in m ≡ fst (more r (after-it T)) → transitions-in m ≡ u → state-in h (left-in m) ≡ state-of (snd (more r (after-it T)))
                  → after-page m ≡ (seen saying r T (after-it T) replaying 0 adding u reading 0 leaving alone C (P - u) I S (T + u) h (left-in m))
      written-out (reply-in _ x′ _) refl refl e rewrite not-below P n p | beyond T u | e = refl
      settles : (m : ReplyIn h Answer) → m ≡ more-counted-in h r x → Paged-in T r m → S.settle Q P T r inner ≡ (seen saying r T (after-it T) replaying 0 adding u reading 0 leaving alone C (P - u) I S (T + u) h (left-in m))
      settles m refl g = trans (cong (λ n → after-page (more-counted-in h (k answers-within n) x)) (smaller-is n P p)) (written-out m (Paged-in.answers g) (Paged-in.number g) (Paged-in.state g))

    -- What the desk holds of a text that was just opened, and what it leaves free.
    fresh : (C P I S T : Nat) → Store → S.Desk Q
    fresh C P I S T h = D.Serving.leaving-with Q reserving (held q first T (missing-from h T (by-rounds-in h first t))) C I S 1 0 [] [] with-pages P

    -- One call for all that is missing.
    replay-is : (C P I S T : Nat) (h : Store) → T ≤ all-of-it first t → T ≤ C
              → Σ (SessionIn h Answer) λ x → At first t h T x × (Inner.serve-one (tell 0 (work T)) (fresh C P I S T h) ≡ (seen S.passed (D.told (G.passed there)) replaying T adding 0 reading 0 leaving alone (C - T) P I S T h x))
    replay-is C P I S zero    h v p = by-rounds-in h first t , (W.at-start first t h , refl)
    replay-is C P I S (suc r) h v p = comes (walk h n x₀) (R.event-kept tree first q (work (suc r)) (client (suc r) C′ (replaying h r x₀)) (0 , (W.at-start first t h , (refl , W.begins-cut first t))) (up-from (C - suc r) (suc r)))
      where
      x₀ = by-rounds-in h first t
      C′ = (C - suc r) + suc r
      n  = granted (suc r) C′ (suc r)
      all : n ≡ suc r
      all = trans (cong (smaller (suc r)) (second C′ (suc r) (up-from (C - suc r) (suc r)))) (smaller-is (suc r) (suc r) (≤-refl r))
        where
        second : (a b : Nat) → b ≤ a → smaller a b ≡ b
        second a b p rewrite not-below a b p = refl
      free : C′ - suc r ≡ C - suc r
      free = trans (cong (_- suc r) (comm (C - suc r) (suc r))) (beyond (suc r) (C - suc r))
        where
        comm : (a b : Nat) → a + b ≡ b + a
        comm zero    b = sym (+-zero b)
        comm (suc a) b = trans (cong suc (comm a b)) (sym (+-suc b a))
      gone : (a : Nat) → a - a ≡ 0
      gone zero    = refl
      gone (suc a) = gone a
      no : (a : Nat) → suc a ≤ a → ⊥
      no (suc a) p = no a p
      served : Guarded Answer → S.Served Q
      served m = S.pass Q P (D.Serving.answered-by Q reserving [] q first I S 1 0 [] m)
      comes : (a : Walked h Answer) → R.Event-kept tree first q (client (suc r) C′ (replaying h r x₀)) (G.let-through (walked h (suc r) C′ (suc r) n a))
            → Σ (SessionIn h Answer) λ x → At first t h (suc r) x × (served (G.let-through (walked h (suc r) C′ (suc r) n a)) ≡ (seen S.passed (D.told (G.passed there)) replaying suc r adding 0 reading 0 leaving alone (C - suc r) P I S (suc r) h x))
      comes (came y)    k = y , (subst (W.Fits first t (suc r)) now (R.Event-kept.still-good k) , trans (cong (λ n → served (G.let-through (walked h (suc r) C′ (suc r) n (came y)))) all) done-with)
        where
        now : settled h (suc r - n) y ≡ ready h y
        now = cong (λ m → settled h m y) (trans (cong (suc r -_) all) (gone r))
        done-with : served (G.let-through (walked h (suc r) C′ (suc r) (suc r) (came y))) ≡ _
        done-with rewrite gone r | free = refl
      comes (ran-out _) k = ⊥-elim (no (all-of-it first t) (≤-trans (suc (all-of-it first t)) (suc r) (all-of-it first t) (W.Overrun.too-large (R.Event-kept.still-good k)) v))

    -- The opening of the search's own text, by the credit.
    text : Nat → List Symbol
    text T = save (owner-of Q q) first T

    opening-is : (limit C P I S T : Nat) (h : Store) → within (smaller limit I) (text T) ≡ true → T ≤ C
               → Inner.serve-one (open-text limit as-stored q h (text T)) (S.opening-desk Q C P I (suc S)) ≡ (seen S.passed (D.opened 0 T) replaying 0 adding 0 reading count Q (text T) leaving fresh C P (I - count Q (text T)) S T h)
    opening-is limit C P I S T h w p rewrite w | own (smaller limit I) as-stored (owner-of Q q) first T w | not-below C T p = refl

    unpaid-is : (limit C P I S T : Nat) (h : Store) → within (smaller limit I) (text T) ≡ true → suc C ≤ T
              → Inner.serve-one (open-text limit as-stored q h (text T)) (S.opening-desk Q C P I (suc S)) ≡ (seen S.passed (D.unfunded T C) replaying 0 adding 0 reading count Q (text T) leaving S.opening-desk Q C P (I - count Q (text T)) (suc S))
    unpaid-is limit C P I S T h w p rewrite w | own (smaller limit I) as-stored (owner-of Q q) first T w | below C T p = refl
