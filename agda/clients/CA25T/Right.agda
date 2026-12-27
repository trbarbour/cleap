{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25T, what holds of an opened text whose moves are guarded, for every client of
-- Saved.Opening, query, text, store, credit, policy for the first limit and list of events.
--
--   `recovered`    without the declined moves it is CA24O's search on the accepted events:
--                  the same seen and charged, the same credit left, and the same text to store,
--                  after these events and so after each beginning of them. So
--   `accounts`, `never-more`, `never-refused`, `no-pages`, `agrees`   hold as in CA24O;
--   `judged-first` a text is refused with Saved's reason, and by the caller's policy;
--   `first-kept`   the first limit stays that of the text, so
--   `opens-again`  a text stored later is opened again by either policy, at the number of then;
--   `no-change`    a declined move changes nothing that comes later, and
--   `still-stored` not the text to store;
--   `decides`      if the credit covers the number, then after any events enough calls come to
--                  the number or refuse it.
module CA25T.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_)
open import CA11J.RoundsStores using (Keeping)
open import CA19J.Runs
open import CA20J.Checkpoint using (all-of-it)
open import CA22B.Text using (Symbol)
open import CA23D.Limited
open import CA23D.Within as W using ()
open import CA24A.Declining using (while-able; declines; Seen; passed; declined; Guarded; _charging_leaving_; guarded)
open import CA24A.Right as G using (without-declined)
open import CA24O.Opening using (Funded; _from-first_; open-funded; funded; opened; refused; text-of)
import CA24O.Right as F
open import Saved.Header using (First; as-stored; exactly; Refusal; Admitted; admit; admitted; limited; save; within)
open import Saved.HeaderRight using (own; own-exactly)
import Saved.Opening as S
import Saved.OpeningRight as SR
open S using (Queries; owner-of)
open import CA25T.Opening

module _ (Q : Queries) where
  open Queries Q

  private variable
    q : Query

  -- The parts of what is handled, and of all events.
  charge : Handled Q q → Nat
  charge (_ charging n and _) = n

  next : Handled Q q → Funded Q q
  next (_ charging _ and r) = r

  after : List Event → Funded Q q → Funded Q q
  after []       r = r
  after (e ∷ es) r = after es (next (handle Q e r))

  charges : List Event → Funded Q q → Nat
  charges []       r = 0
  charges (e ∷ es) r = charge (handle Q e r) + charges es (next (handle Q e r))

  first-of number-of credit-of : Funded Q q → Nat
  first-of  (c from-first first) = first
  number-of (c from-first first) = W.number-of c
  credit-of (c from-first first) = W.credit-of c

  -- The events without the declined moves.
  history : List Event → Funded Q q → List Event
  history {q} es (c from-first first) = G.accepted while-able tree first q es c

  ----------------------------------------------------------------------
  -- It is CA24A's client, with the first limit beside it

  private
    after-is : (es : List Event) (c : Client Answer) (first : Nat) → after {q} es (c from-first first) ≡ (G.guarded-all while-able tree first q es c from-first first)
    after-is []       c first = refl
    after-is {q} (e ∷ es) c first with guarded while-able tree first q e c
    ... | o charging n leaving c′ = after-is es c′ first

    charges-is : (es : List Event) (c : Client Answer) (first : Nat) → charges {q} es (c from-first first) ≡ G.charged-all while-able tree first q es c
    charges-is []       c first = refl
    charges-is {q} (e ∷ es) c first with guarded while-able tree first q e c
    ... | o charging n leaving c′ = cong (n +_) (charges-is es c′ first)

    see-is : (es : List Event) (c : Client Answer) (first : Nat) → see Q {q} es (c from-first first) ≡ CA24A.Declining.see-all while-able tree first q es c
    see-is []       c first = refl
    see-is {q} (e ∷ es) c first with guarded while-able tree first q e c
    ... | o charging n leaving c′ = cong ((o , n) ∷_) (see-is es c′ first)

  -- Deleting the declined moves gives CA24O's search.
  record Recovered (es : List Event) (r : Funded Q q) : Set where
    field
      same-seen    : without-declined (see Q es r) ≡ F.shows Q (history es r) r
      same-charges : charges es r ≡ F.charges Q (history es r) r
      same-after   : after es r ≡ F.after Q (history es r) r
      same-credit  : credit-of (after es r) ≡ F.credit Q (F.after Q (history es r) r)
      same-text    : text-of Q (after es r) ≡ text-of Q (F.after Q (history es r) r)

  recovered : (es : List Event) (r : Funded Q q) → Recovered es r
  recovered {q} es r@(c from-first first) = record
    { same-seen    = trans (cong without-declined (see-is es c first)) (G.seen-as while-able tree first q es c)
    ; same-charges = trans (charges-is es c first) (G.charged-as while-able tree first q es c)
    ; same-after   = arrives
    ; same-credit  = trans (cong credit-of arrives) (is-credit (F.after Q (history es r) r))
    ; same-text    = cong (text-of Q) arrives
    }
    where
    arrives : after es r ≡ F.after Q (history es r) r
    arrives = trans (after-is es c first) (cong (_from-first first) (G.as-accepted while-able tree first q es c))
    is-credit : (r : Funded Q q) → credit-of r ≡ F.credit Q r
    is-credit (_ from-first _) = refl

  ----------------------------------------------------------------------
  -- The first limit

  first-kept : (es : List Event) (r : Funded Q q) → first-of (after es r) ≡ first-of r
  first-kept {q} es (c from-first first) = cong first-of (after-is es c first)

  private
    begun-at : (C : Nat) (q : Query) (h : Keeping) (first T : Nat) → Funded Q q
    begun-at C q h first T = begun tree first q h T C from-first first

    opened-for : (C limit : Nat) (w : First) (q : Query) (h : Keeping) (text : List Symbol) {f T : Nat} → admit limit w (owner-of Q q) text ≡ admitted f T
               → open-funded Q C limit w q h text ≡ opened (begun-at C q h f T)
    opened-for C limit w q h text {f} {T} e with admit limit w (owner-of Q q) text
    opened-for C limit w q h text {f} {T} refl | .(admitted f T) = cong (λ c → opened (c from-first f)) (F.funds tree f q h T C)

  Again : (C limit : Nat) (h : Keeping) (w : First) (text : List Symbol) → Funded Q q → Set
  Again {q} C limit h w text r = open-funded Q C limit w q h text ≡ opened (begun-at C q h (first-of r) (number-of r))

  -- What is stored at some time opens again at the number of that time, by either policy and
  -- with a credit of its own.
  opens-again : (r : Funded Q q) (text : List Symbol) → text-of Q r ≡ just text → (limit : Nat) → within limit text ≡ true → (C : Nat) (h : Keeping)
              → Again C limit h as-stored text r × Again C limit h (exactly (first-of r)) text r
  opens-again {q} (client T credit (ready h₀ x) from-first first) text e limit s C h =
    subst (λ t → within limit t ≡ true → Again C limit h as-stored t r × Again C limit h (exactly first) t r) (cong the-text e)
      (λ s → opened-for C limit as-stored q h its-own (own limit as-stored (owner-of Q q) first T s) , opened-for C limit (exactly first) q h its-own (own-exactly limit (owner-of Q q) first T s)) s
    where
    r : Funded Q q
    r = client T credit (ready h₀ x) from-first first
    its-own = save (owner-of Q q) first T
    the-text : Maybe (List Symbol) → List Symbol
    the-text (just t) = t
    the-text nothing  = []
  opens-again (client _ _ (replaying _ _ _) from-first _) text ()
  opens-again (client _ _ refused           from-first _) text ()

  ----------------------------------------------------------------------
  -- A declined move

  Declined : Event → Funded Q q → Set
  Declined e (c from-first _) = declines while-able e c ≡ true

  stays : (e : Event) (r : Funded Q q) → Declined e r → handle Q e r ≡ (declined (number-of r) (credit-of r) charging 0 and r)
  stays {q} e (c from-first first) p with guarded while-able tree first q e c | G.stays while-able tree first q e c p
  ... | _ | refl = refl

  no-change : (e : Event) (es : List Event) (r : Funded Q q) → Declined e r → see Q (e ∷ es) r ≡ (declined (number-of r) (credit-of r) , 0) ∷ see Q es r
  no-change e es r p = cong (see-then Q es) (stays e r p)

  still-stored : (e : Event) (r : Funded Q q) → Declined e r → text-of Q (next (handle Q e r)) ≡ text-of Q r
  still-stored e r p = cong (λ m → text-of Q (next m)) (stays e r p)

  ----------------------------------------------------------------------
  -- From a text

  -- The text is judged by Saved and nothing else, whatever the credit.
  judged-first : (C limit : Nat) (w : First) (q : Query) (h : Keeping) (text : List Symbol) {why : Refusal} → S.open-text Q limit w q h text ≡ S.refused why → open-funded Q C limit w q h text ≡ refused why
  judged-first = F.text-first Q

  module _ {h : Keeping} {text : List Symbol} {C : Nat} {r : Funded Q q} (o : F.Opening Q q h text C r) (es : List Event) where
    open F.Opening o
    private
      module R = Recovered (recovered es r)
      hs = history es r

    accounts : charges es r + credit-of (after es r) ≡ C
    accounts = trans (cong (_+ credit-of (after es r)) R.same-charges) (trans (cong (F.charges Q hs r +_) R.same-credit) (F.accounts Q o hs))

    never-more : charges es r ≤ C
    never-more = subst (_≤ C) (sym R.same-charges) (F.never-more Q o hs)

    -- With enough credit for the accepted events it is Saved's own search on them.
    agrees : F.needs Q hs its-plain ≤ C
           → (F.shown-by (without-declined (see Q es r)) ≡ SR.shows Q (F.plain-all hs) its-plain) × (text-of Q (after es r) ≡ S.text-of Q (SR.after Q (F.plain-all hs) its-plain))
    agrees p = let shown , (stored , _) = F.agrees Q o hs p in trans (cong F.shown-by R.same-seen) shown , trans R.same-text stored

    never-refused : number ≤ all-of-it first (tree q) → F.standing Q (after es r) ≡ refused → ⊥
    never-refused p e = F.never-refused Q o p hs (trans (cong (F.standing Q) (sym R.same-after)) e)

    -- A number past the end gets no page.
    no-pages : suc (all-of-it first (tree q)) ≤ number → F.pages Q hs r ≡ []
    no-pages p = F.no-pages Q o p hs

    -- If the credit covers the number of the text, no order of events takes that away.
    decides : number ≤ C → (ws : List Nat) → G.missing (F.standing Q (after es r)) ≤ W.sum tree first q ws → W.Decided tree first q (F.standing Q (after (F.calls ws) (after es r)))
    decides p ws = by r its-start
      where
      by : (r : Funded Q q) → r ≡ begun-at C q h first number → G.missing (F.standing Q (after es r)) ≤ W.sum tree first q ws → W.Decided tree first q (F.standing Q (after (F.calls ws) (after es r)))
      by .(begun-at C q h first number) refl k = subst (λ r → W.Decided tree first q (F.standing Q r)) (sym at-end) (G.decides tree first q h number C p es ws (subst (λ r → G.missing (F.standing Q r) ≤ W.sum tree first q ws) (after-is es c first) k))
        where
        c = begun tree first q h number C
        c′ = G.guarded-all while-able tree first q es c
        same-calls : (ws : List Nat) → F.calls ws ≡ W.works tree first q ws
        same-calls []       = refl
        same-calls (w ∷ ws) = cong (work w ∷_) (same-calls ws)
        at-end : after (F.calls ws) (after es (c from-first first)) ≡ (G.guarded-all while-able tree first q (W.works tree first q ws) c′ from-first first)
        at-end = trans (cong (after (F.calls ws)) (after-is es c first)) (trans (after-is (F.calls ws) c′ first) (cong (λ vs → G.guarded-all while-able tree first q vs c′ from-first first) (same-calls ws)))
