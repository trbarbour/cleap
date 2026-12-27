{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27I, what holds of an opening whose output is bounded, for every client of Saved.Opening,
-- query, text, store, credit, room, way of writing replies, notice and list of events.
--
--   `within-room`   all that is sent, the text at the end included, fits in the room given;
--   `adds-up`       the replies and notices sent, and the room left, are the room given;
--   `can-store`     once the search was ready, its text can be sent after any events;
--   `opens-again`   and that text opens again, at the position it was sent for, which the search has;
--   `not-passed`    a notice leaves the text to store as it was, and `same-search` after a page all
--                   the rest: the search from before it. `nothing-taken` is this for a command that
--                   isn't taken;
--   `recovered`     it is CA25T's search on the events without those pages: the same charged, the
--                   same credit left, the same position, and the same pages. So
--   `accounts`      the credit for replays adds up as in CA25T, and
--   `one-search`    the pages that were sent are, with no gap, those of one search on the list
--                   which began at the text's number, and by
--   `position-told` the text to store goes on from the number on the last page sent. So no answer
--                   that wasn't sent is ever passed;
--   `agrees`        with enough room nothing is withheld, and it is CA25T's search.
module CA27I.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_; ≤-refl)
open import Agda.Builtin.Nat using (_-_; _<_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request)
open import CA11J.RoundsStores using (Keeping; by-rounds-in)
open import CA19J.Runs using (+-zero; +-suc; ≤-trans; ≤-both; ≤-is)
open import CA20J.Checkpoint using (all-of-it)
open import CA21A.Counting using (reply-in; more-counted-in)
open import CA21B.Exact using (read)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (Event; work; page; move-to; Client; client; Standing; replaying; ready; refused; whole; granted; answered; there; suspended; out-of-credit; no-such-number)
import CA23D.Within as W
open import CA24A.Declining using (while-able; declines; Seen; passed; declined; guarded; _charging_leaving_)
import CA24A.Right as G
open import CA24O.Opening as O using (Funded; _from-first_; open-funded)
import CA24O.Right as F
open import CA25T.Opening as T using (Handled; _charging_and_)
import CA25T.Right as TR
open import Saved.Header using (First; as-stored; exactly; save; within)
open import Saved.Opening using (Queries; owner-of)
open import CA27I.Bounded

private variable
  A : Set

------------------------------------------------------------------------
-- Numbers and lists

private
  assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  assoc zero    b c = refl
  assoc (suc a) b c = cong suc (assoc a b c)

  not-less : (a b : Nat) → (a < b) ≡ false → b ≤ a
  not-less a       zero    e = tt
  not-less (suc a) (suc b) e = not-less a b e

  is-not-less : (a b : Nat) → b ≤ a → (a < b) ≡ false
  is-not-less zero    zero    p = refl
  is-not-less (suc a) zero    p = refl
  is-not-less (suc a) (suc b) p = is-not-less a b p

  on-left : (a b : Nat) → a ≤ a + b
  on-left zero    b = tt
  on-left (suc a) b = on-left a b

  and-rest : (u R : Nat) → u ≤ R → u + (R - u) ≡ R
  and-rest zero    R       p = refl
  and-rest (suc u) (suc R) p = cong suc (and-rest u R p)

  -- What is left of the room holds the rest.
  rest-fits : (u m R : Nat) → u + m ≤ R → m ≤ R - u
  rest-fits zero    m R       p = p
  rest-fits (suc u) m (suc R) p = rest-fits u m R p

  swap : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
  swap zero    b c = refl
  swap (suc a) b c = trans (cong suc (swap a b c)) (sym (+-suc b (a + c)))

  both-same : {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
  both-same refl refl = refl

length-++ : (xs ys : List A) → length (xs ++ ys) ≡ length xs + length ys
length-++ []       ys = refl
length-++ (x ∷ xs) ys = cong suc (length-++ xs ys)

private
  ++-assoc : (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-assoc []       ys zs = refl
  ++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

-- The number on the last of some pages, or the one before them.
last-number : Nat → List (List A × Nat) → Nat
last-number n []             = n
last-number n ((_ , m) ∷ ps) = last-number m ps

module _ (Q : Queries) where
  open Queries Q

  private variable
    q : Query

  ----------------------------------------------------------------------
  -- One step of CA25T's search

  private
    Good : Funded Q q → Set
    Good {q} (c from-first first) = W.Good tree first q c

    seen : Handled Q q → Seen Answer
    seen (o charging _ and _) = o

    then-of : Event → Funded Q q → Funded Q q
    then-of e r = TR.next Q (T.handle Q e r)

    position-is : (r : Funded Q q) → position Q r ≡ save (owner-of Q q) (TR.first-of Q r) (TR.number-of Q r)
    position-is (client _ _ _ from-first _) = refl

    same-numbers : (r r′ : Funded Q q) → TR.first-of Q r′ ≡ TR.first-of Q r → TR.number-of Q r′ ≡ TR.number-of Q r → position Q r′ ≡ position Q r
    same-numbers {q} r r′ e i = trans (position-is r′) (trans (cong (λ f → save (owner-of Q q) f (TR.number-of Q r′)) e) (trans (cong (save (owner-of Q q) (TR.first-of Q r)) i) (sym (position-is r))))

    good-then : (e : Event) (r : Funded Q q) → Good r → Good (then-of e r)
    good-then {q} e (c from-first first) f = subst Good (sym is) (G.good-after while-able tree first q (e ∷ []) c f)
      where
      is : then-of {q} e (c from-first first) ≡ (G.guarded-all while-able tree first q (e ∷ []) c from-first first)
      is with guarded while-able tree first q e c
      ... | _ charging _ leaving _ = refl

    -- Only a page changes the number, and only if the search is ready.
    moved : (e : Event) (r : Funded Q q) → (is-ready Q (then-of e r) ≡ true) ⊎ (TR.number-of Q (then-of e r) ≡ TR.number-of Q r)
    moved (work w) (client T C (replaying h r x) from-first first) with more-counted-in h (whole (granted w C (suc r))) x
    ... | reply-in _ _ _ = inr refl
    moved (work w) (client T C (ready _ _) from-first first) = inr refl
    moved (work w) (client T C refused     from-first first) = inr refl
    moved (page k) (client T C (replaying _ _ _) from-first first) = inr refl
    moved (page k) (client T C (ready h x)       from-first first) with more-counted-in h k x
    ... | reply-in _ _ _ = inl refl
    moved (page k) (client T C refused           from-first first) = inr refl
    moved (move-to h) (client T C z from-first first) with declines while-able (move-to h) (client T C z)
    ... | true = inr refl
    moved (move-to h) (client T C (replaying _ _ _) from-first first) | false = inr refl
    moved (move-to h) (client T C (ready _ _)       from-first first) | false = inr refl
    moved (move-to h) (client T C refused           from-first first) | false = inr refl

    -- The search before a page is kept, and no other.
    spare : Event → Funded Q q → Maybe (Funded Q q)
    spare (page _)    r = just r
    spare (work _)    r = nothing
    spare (move-to _) r = nothing

    number-kept : (e : Event) (r : Funded Q q) → TR.number-of Q (behind Q (spare e r) (then-of e r)) ≡ TR.number-of Q r
    number-kept (page k) r = refl
    number-kept (work w) (client T C (replaying h r x) from-first first) with more-counted-in h (whole (granted w C (suc r))) x
    ... | reply-in _ _ _ = refl
    number-kept (work w) (client T C (ready _ _) from-first first) = refl
    number-kept (work w) (client T C refused     from-first first) = refl
    number-kept (move-to h) (client T C z from-first first) with declines while-able (move-to h) (client T C z)
    ... | true = refl
    number-kept (move-to h) (client T C (replaying _ _ _) from-first first) | false = refl
    number-kept (move-to h) (client T C (ready _ _)       from-first first) | false = refl
    number-kept (move-to h) (client T C refused           from-first first) | false = refl

    first-behind : (e : Event) (r : Funded Q q) → TR.first-of Q (behind Q (spare e r) (then-of e r)) ≡ TR.first-of Q r
    first-behind (page k)    r = refl
    first-behind (work w)    r = TR.first-kept Q (work w ∷ []) r
    first-behind (move-to h) r = TR.first-kept Q (move-to h ∷ []) r

    position-behind : (e : Event) (r : Funded Q q) → position Q (behind Q (spare e r) (then-of e r)) ≡ position Q r
    position-behind e r = same-numbers r (behind Q (spare e r) (then-of e r)) (first-behind e r) (number-kept e r)

    good-behind : (e : Event) (r : Funded Q q) → Good r → Good (behind Q (spare e r) (then-of e r))
    good-behind (page k)    r f = f
    good-behind (work w)    r f = good-then (work w) r f
    good-behind (move-to h) r f = good-then (move-to h) r f

    -- A page has no charge.
    page-free : (k : Request) (r : Funded Q q) → TR.charge Q (T.handle Q (page k) r) ≡ 0
    page-free k (client T C (replaying _ _ _) from-first first) = refl
    page-free k (client T C (ready h x)       from-first first) with more-counted-in h k x
    ... | reply-in _ _ _ = refl
    page-free k (client T C refused           from-first first) = refl

  -- Only a page has answers. These are the pages in what CA25T's client sees, with their numbers.
  page-of : Seen Answer → List (List Answer × Nat) → List (List Answer × Nat)
  page-of (passed (answered vs T _)) ps = (vs , T) ∷ ps
  page-of _                          ps = ps

  pages-in : List (Seen Answer × Nat) → List (List Answer × Nat)
  pages-in []             = []
  pages-in ((o , _) ∷ os) = page-of o (pages-in os)

  -- And those in the replies that were sent.
  pages-sent : List (Reply Q × Nat) → List (List Answer × Nat)
  pages-sent []                   = []
  pages-sent ((given o  , _) ∷ os) = page-of o (pages-sent os)
  pages-sent ((withheld , _) ∷ os) = pages-sent os

  private
    pages-are : (first : Nat) (q : Query) (os : List (Seen Answer × Nat)) → pages-in os ≡ G.pages-seen while-able tree first q os
    pages-are first q [] = refl
    pages-are first q ((passed (answered vs T _) , _) ∷ os)  = cong ((vs , T) ∷_) (pages-are first q os)
    pages-are first q ((passed there , _) ∷ os)              = pages-are first q os
    pages-are first q ((passed (suspended _) , _) ∷ os)      = pages-are first q os
    pages-are first q ((passed (out-of-credit _) , _) ∷ os)  = pages-are first q os
    pages-are first q ((passed no-such-number , _) ∷ os)     = pages-are first q os
    pages-are first q ((declined _ _ , _) ∷ os)              = pages-are first q os

    told-no-page : (C : Nat) (z : Standing Answer) (ps : List (List Answer × Nat)) → page-of (passed (CA23D.Limited.verdict C z)) ps ≡ ps
    told-no-page C       (ready _ _)       ps = refl
    told-no-page zero    (replaying _ _ _) ps = refl
    told-no-page (suc _) (replaying _ _ _) ps = refl
    told-no-page C       refused           ps = refl

    Not-a-page : Event → Set
    Not-a-page (page _) = ⊥
    Not-a-page _        = ⊤

    no-page : (e : Event) (r : Funded Q q) → Not-a-page e → (ps : List (List Answer × Nat)) → page-of (seen (T.handle Q e r)) ps ≡ ps
    no-page (work w) (client T C (replaying h r x) from-first first) _ ps with more-counted-in h (whole (granted w C (suc r))) x
    ... | reply-in _ y n = told-no-page (C - n) (CA23D.Limited.settled h (suc r - n) y) ps
    no-page (work w) (client T C (ready _ _) from-first first) _ ps = refl
    no-page (work w) (client T C refused     from-first first) _ ps = refl
    no-page (move-to h) (client T C z from-first first) _ ps with declines while-able (move-to h) (client T C z)
    ... | true = refl
    no-page {q} (move-to h) (client T C (replaying _ _ _) from-first first) _ ps | false = told-no-page C (CA23D.Limited.missing-from h T (by-rounds-in h first (tree q))) ps
    no-page {q} (move-to h) (client T C (ready _ _)       from-first first) _ ps | false = told-no-page C (CA23D.Limited.missing-from h T (by-rounds-in h first (tree q))) ps
    no-page (move-to h) (client T C refused           from-first first) _ ps | false = refl

    all-seen : (es : List Event) (H : Handled Q q) → T.see-then Q es H ≡ (seen H , TR.charge Q H) ∷ T.see Q es (TR.next Q H)
    all-seen es (_ charging _ and _) = refl

  -- The search has its number.
  Has : Funded Q q → Set
  Has {q} r = TR.number-of Q r ≤ all-of-it (TR.first-of Q r) (tree q)

  private
    ready-has : (r : Funded Q q) → Good r → is-ready Q r ≡ true → Has r
    ready-has {q} (client T C (ready h x) from-first first) f e = W.within-all first (tree q) f
    ready-has (client T C (replaying _ _ _) from-first first) f ()
    ready-has (client T C refused           from-first first) f ()

    has-by : (r r′ : Funded Q q) → TR.first-of Q r′ ≡ TR.first-of Q r → TR.number-of Q r′ ≡ TR.number-of Q r → Has r → Has r′
    has-by {q} r r′ e i p = subst (_≤ all-of-it (TR.first-of Q r′) (tree q)) (sym i) (subst (λ f → TR.number-of Q r ≤ all-of-it f (tree q)) (sym e) p)

    has-then : (e : Event) (r : Funded Q q) → Good r → Has r → Has (then-of e r)
    has-then e r f p = by (moved e r)
      where
      by : (is-ready Q (then-of e r) ≡ true) ⊎ (TR.number-of Q (then-of e r) ≡ TR.number-of Q r) → Has (then-of e r)
      by (inl i) = ready-has (then-of e r) (good-then e r f) i
      by (inr i) = has-by r (then-of e r) (TR.first-kept Q (e ∷ []) r) i p

  search-of : Bounded Q q → Funded Q q
  search-of (r with-room _ confirmed _) = r
  room-of : Bounded Q q → Nat
  room-of (_ with-room R confirmed _) = R
  known-of : Bounded Q q → Bool
  known-of (_ with-room _ confirmed k) = k

  private
    marked-is : (r : Funded Q q) (R : Nat) (k : Bool) → marked Q r R k ≡ (r with-room R confirmed k)
    marked-is r R true  = refl
    marked-is r R false = refl

  -- What holds at all times.
  record Sound (b : Bounded Q q) : Set where
    constructor sound
    field
      reserved : length (position Q (search-of b)) ≤ room-of b
      goes     : Good (search-of b)
      known    : known-of b ≡ true → Has (search-of b)

  module _ (wire : Seen Answer → List Symbol) (notice : List Symbol) where
    open Sending Q wire notice

    -- The three things that can come of an event.
    private
      data Case (e : Event) (r : Funded Q q) (R : Nat) (k : Bool) (H : Handled Q q) : Sent q → Set where
        closed : (R < length notice + length (position Q r)) ≡ true → Case e r R k H (shut (r with-room R confirmed k))
        sent   : length (wire (seen H)) + length (position Q (TR.next Q H)) ≤ R
               → Case e r R k H (given (seen H) charging TR.charge Q H and (TR.next Q H with-room (R - length (wire (seen H))) confirmed either Q k (is-ready Q (TR.next Q H))))
        held   : length notice + length (position Q r) ≤ R → (R < length (wire (seen H)) + length (position Q (TR.next Q H))) ≡ true
               → Case e r R k H (withheld charging TR.charge Q H and (behind Q (spare e r) (TR.next Q H) with-room (R - length notice) confirmed either Q k (is-ready Q (behind Q (spare e r) (TR.next Q H)))))

      settle-case : (e : Event) (r : Funded Q q) (R : Nat) (k : Bool) (H : Handled Q q) → length notice + length (position Q r) ≤ R → Case e r R k H (taken (spare e r) R k H)
      settle-case e r R k (o charging n and r′) p = settled-is (R < length (wire o) + length (position Q r′)) refl
        where
        settled-is : (short : Bool) → (R < length (wire o) + length (position Q r′)) ≡ short → Case e r R k (o charging n and r′) (settle short (spare e r) R k o n r′)
        settled-is true  d = subst (λ b → Case e r R k (o charging n and r′) (withheld charging n and b)) (sym (marked-is _ _ _)) (held p d)
        settled-is false d = subst (λ b → Case e r R k (o charging n and r′) (given o charging n and b)) (sym (marked-is _ _ _)) (sent (not-less R (length (wire o) + length (position Q r′)) d))

      unless-is : (e : Event) (r : Funded Q q) (R : Nat) (k : Bool) → unless false e r R k ≡ taken (spare e r) R k (T.handle Q e r)
      unless-is (page _)    r R k = refl
      unless-is (work _)    r R k = refl
      unless-is (move-to _) r R k = refl

      case : (e : Event) (r : Funded Q q) (R : Nat) (k : Bool) → Case e r R k (T.handle Q e r) (handle e (r with-room R confirmed k))
      case e r R k = by (R < length notice + length (position Q r)) refl
        where
        by : (c : Bool) → (R < length notice + length (position Q r)) ≡ c → Case e r R k (T.handle Q e r) (unless c e r R k)
        by true  c = closed c
        by false c = subst (Case e r R k (T.handle Q e r)) (sym (unless-is e r R k)) (settle-case e r R k (T.handle Q e r) (not-less R (length notice + length (position Q r)) c))

    ----------------------------------------------------------------------
    -- After some events

    after      : List Event → Bounded Q q → Bounded Q q
    after-then : List Event → Sent q → Bounded Q q
    after []       b = b
    after (e ∷ es) b = after-then es (handle e b)
    after-then es (shut b)            = b
    after-then es (_ charging _ and b) = after es b

    -- The replies and notices, without the text at the end.
    replies      : List Event → Bounded Q q → List Symbol
    replies-then : List Event → Sent q → List Symbol
    replies []       b = []
    replies (e ∷ es) b = replies-then es (handle e b)
    replies-then es (shut _)              = []
    replies-then es (o charging _ and b′) = written o ++ replies es b′

    charges      : List Event → Bounded Q q → Nat
    charges-then : List Event → Sent q → Nat
    charges []       b = 0
    charges (e ∷ es) b = charges-then es (handle e b)
    charges-then es (shut _)              = 0
    charges-then es (_ charging n and b′) = n + charges es b′

    -- The events that CA25T's search has gone through: those that were taken, but no page
    -- whose answers weren't sent.
    unless-page : Event → List Event → List Event
    unless-page (page _) es = es
    unless-page e        es = e ∷ es

    kept      : List Event → Bounded Q q → List Event
    kept-then : Event → List Event → Sent q → List Event
    kept []       b = []
    kept (e ∷ es) b = kept-then e es (handle e b)
    kept-then e es (shut _)                   = []
    kept-then e es (given _ charging _ and b)  = e ∷ kept es b
    kept-then e es (withheld charging _ and b) = unless-page e (kept es b)

    -- In both.
    output-is : (es : List Event) (b : Bounded Q q) → output es b ≡ replies es b ++ last-text (after es b)
    output-is []       b = refl
    output-is (e ∷ es) b = by (handle e b)
      where
      by : (m : Sent _) → output-then es m ≡ replies-then es m ++ last-text (after-then es m)
      by (shut _)              = refl
      by (o charging _ and b′) = trans (cong (written o ++_) (output-is es b′)) (sym (++-assoc (written o) (replies es b′) _))

    ----------------------------------------------------------------------
    -- The room

    private
      u-fits : (u m R : Nat) → u + m ≤ R → u ≤ R
      u-fits u m R p = ≤-trans u (u + m) R (on-left u m) p

      paid : (os rs : List Symbol) (R left : Nat) → length os ≤ R → length rs + left ≡ R - length os → length (os ++ rs) + left ≡ R
      paid os rs R left p e = trans (cong (_+ left) (length-++ os rs)) (trans (assoc (length os) (length rs) left) (trans (cong (length os +_) e) (and-rest (length os) R p)))

    adds-up : (es : List Event) (b : Bounded Q q) → length (replies es b) + room-of (after es b) ≡ room-of b
    adds-up []       b = refl
    adds-up (e ∷ es) b@(r with-room R confirmed k) = by (case e r R k)
      where
      by : {m : Sent _} → Case e r R k (T.handle Q e r) m → length (replies-then es m) + room-of (after-then es m) ≡ R
      by (closed _) = refl
      by (sent p)   = paid (wire (seen (T.handle Q e r))) (replies es b′) R (room-of (after es b′)) (u-fits (length (wire (seen (T.handle Q e r)))) (length (position Q (then-of e r))) R p) (adds-up es b′)
        where b′ = then-of e r with-room (R - length (wire (seen (T.handle Q e r)))) confirmed either Q k (is-ready Q (then-of e r))
      by (held p _) = paid notice (replies es b′) R (room-of (after es b′)) (u-fits (length notice) (length (position Q r)) R p) (adds-up es b′)
        where b′ = behind Q (spare e r) (then-of e r) with-room (R - length notice) confirmed either Q k (is-ready Q (behind Q (spare e r) (then-of e r)))

    private
      known-then : (k : Bool) (r r′ : Funded Q q) → Good r′ → (Has r → Has r′) → (k ≡ true → Has r) → either Q k (is-ready Q r′) ≡ true → Has r′
      known-then true  r r′ f g p e = g (p refl)
      known-then false r r′ f g p e = ready-has r′ f e

    sound-after : (es : List Event) (b : Bounded Q q) → Sound b → Sound (after es b)
    sound-after []       b s = s
    sound-after (e ∷ es) b@(r with-room R confirmed k) s@(sound reserved goes known) = by (case e r R k)
      where
      by : {m : Sent _} → Case e r R k (T.handle Q e r) m → Sound (after-then es m)
      by (closed _) = s
      by (sent p)   = sound-after es _ (sound (rest-fits (length (wire (seen (T.handle Q e r)))) (length (position Q (then-of e r))) R p) (good-then e r goes) (known-then k r (then-of e r) (good-then e r goes) (has-then e r goes) known))
      by (held p _) = sound-after es _ (sound (subst (λ t → length t ≤ R - length notice) (sym (position-behind e r)) (rest-fits (length notice) (length (position Q r)) R p)) (good-behind e r goes)
        (known-then k r (behind Q (spare e r) (then-of e r)) (good-behind e r goes) (has-by r (behind Q (spare e r) (then-of e r)) (first-behind e r) (number-kept e r)) known))

    private
      no-longer : (b : Bounded Q q) → length (last-text b) ≤ length (position Q (search-of b))
      no-longer (r with-room _ confirmed true)  = ≤-refl (length (position Q r))
      no-longer (r with-room _ confirmed false) = tt

    -- All that is sent, whatever the events.
    within-room : (es : List Event) (b : Bounded Q q) → Sound b → length (output es b) ≤ room-of b
    within-room es b s = subst (_≤ room-of b) (sym (trans (cong length (output-is es b)) (length-++ (replies es b) (last-text (after es b)))))
      (subst (length (replies es b) + length (last-text (after es b)) ≤_) (adds-up es b)
        (≤-both (length (replies es b)) (length (replies es b)) (length (last-text (after es b))) (room-of (after es b)) (≤-refl (length (replies es b)))
          (≤-trans (length (last-text (after es b))) (length (position Q (search-of (after es b)))) (room-of (after es b)) (no-longer (after es b)) (Sound.reserved (sound-after es b s)))))

    ----------------------------------------------------------------------
    -- The text to store

    still-known : (es : List Event) (b : Bounded Q q) → known-of b ≡ true → known-of (after es b) ≡ true
    still-known []       b e = e
    still-known (e ∷ es) b@(r with-room R confirmed .true) refl = by (case e r R true)
      where
      by : {m : Sent _} → Case e r R true (T.handle Q e r) m → known-of (after-then es m) ≡ true
      by (closed _) = refl
      by (sent _)   = still-known es _ refl
      by (held _ _) = still-known es _ refl

    -- It is never too late for the text.
    can-store : (es : List Event) (b : Bounded Q q) → known-of b ≡ true → last-text (after es b) ≡ position Q (search-of (after es b))
    can-store es b e = by (after es b) (still-known es b e)
      where
      by : (b : Bounded Q _) → known-of b ≡ true → last-text b ≡ position Q (search-of b)
      by (_ with-room _ confirmed true) _ = refl

    -- And it opens, by either policy, with any credit, at a position that the search has.
    opens-again : (b : Bounded Q q) → Sound b → known-of b ≡ true → (limit : Nat) → within limit (last-text b) ≡ true → (C : Nat) (h : Keeping)
                → Has (search-of b) × (TR.Again Q C limit h as-stored (last-text b) (search-of b) × TR.Again Q C limit h (exactly (TR.first-of Q (search-of b))) (last-text b) (search-of b))
    opens-again {q} b@(client T C₀ z from-first first with-room _ confirmed true) s e limit w C h =
      Sound.known s e , TR.opens-again Q {q} (client T C₀ (ready h (by-rounds-in h first (tree q))) from-first first) (save (owner-of Q q) first T) refl limit w C h

    ----------------------------------------------------------------------
    -- What wasn't sent

    private
      Then : (Bounded Q q → Set) → Sent q → Set
      Then P (shut _)                   = ⊤
      Then P (given _ charging _ and _)  = ⊤
      Then P (withheld charging _ and b) = P b

      held-is : (P : Bounded Q q → Set) {m : Sent q} {n : Nat} {b′ : Bounded Q q} → m ≡ (withheld charging n and b′) → Then P m → P b′
      held-is P refl p = p

      then-by : (e : Event) (b : Bounded Q q) (P : Bounded Q q → Set)
              → let r = search-of b in P (behind Q (spare e r) (then-of e r) with-room (room-of b - length notice) confirmed either Q (known-of b) (is-ready Q (behind Q (spare e r) (then-of e r))))
              → Then P (handle e b)
      then-by e (r with-room R confirmed k) P p = by (case e r R k)
        where
        by : {m : Sent _} → Case e r R k (T.handle Q e r) m → Then P m
        by (closed _) = tt
        by (sent _)   = tt
        by (held _ _) = p

    -- A notice leaves the position where it was. No answer that wasn't sent is before it.
    not-passed : (e : Event) (b : Bounded Q q) {n : Nat} {b′ : Bounded Q q} → handle e b ≡ (withheld charging n and b′)
               → (position Q (search-of b′) ≡ position Q (search-of b)) × (known-of b ≡ true → last-text b′ ≡ last-text b)
    not-passed e b {n} {b′} i = held-is Same i (then-by e b Same (position-behind e (search-of b) , same b))
      where
      Same : Bounded Q _ → Set
      Same b′ = (position Q (search-of b′) ≡ position Q (search-of b)) × (known-of b ≡ true → last-text b′ ≡ last-text b)
      same : (b : Bounded Q _) → let r = search-of b in known-of b ≡ true
           → last-text (behind Q (spare e r) (then-of e r) with-room (room-of b - length notice) confirmed either Q (known-of b) (is-ready Q (behind Q (spare e r) (then-of e r)))) ≡ last-text b
      same (r with-room _ confirmed true) _ = position-behind e r

    -- After a page it is the same search altogether.
    same-search : (k : Request) (b : Bounded Q q) {n : Nat} {b′ : Bounded Q q} → handle (page k) b ≡ (withheld charging n and b′) → search-of b′ ≡ search-of b
    same-search k b i = held-is (λ b′ → search-of b′ ≡ search-of b) i (then-by (page k) b (λ b′ → search-of b′ ≡ search-of b) refl)

    -- If a command isn't taken, no later one is, and the text is the same.
    nothing-taken : (e : Event) (b : Bounded Q q) {b′ : Bounded Q q} → handle e b ≡ shut b′ → (es : List Event) → (b′ ≡ b) × ((after (e ∷ es) b ≡ b) × (output (e ∷ es) b ≡ last-text b))
    nothing-taken e b@(r with-room R confirmed k) {b′} i es = same , (trans (cong (after-then es) i) same , trans (cong (output-then es) i) (cong last-text same))
      where
      shut-as : Bounded Q _ → Sent _ → Bounded Q _
      shut-as b (shut b′) = b′
      shut-as b _         = b
      by : {m : Sent _} → Case e r R k (T.handle Q e r) m → shut-as b m ≡ b
      by (closed _) = refl
      by (sent _)   = refl
      by (held _ _) = refl
      same : b′ ≡ b
      same = trans (cong (shut-as b) (sym i)) (by (case e r R k))

    ----------------------------------------------------------------------
    -- It is CA25T's search

    record Recovered (es : List Event) (b : Bounded Q q) : Set where
      field
        same-after   : search-of (after es b) ≡ TR.after Q (kept es b) (search-of b)
        same-charges : charges es b ≡ TR.charges Q (kept es b) (search-of b)
        same-pages   : pages-sent (see es b) ≡ pages-in (T.see Q (kept es b) (search-of b))

    recovered : (es : List Event) (b : Bounded Q q) → Recovered es b
    recovered []       b = record { same-after = refl ; same-charges = refl ; same-pages = refl }
    recovered {q} (e ∷ es) b@(r with-room R confirmed k) = by (case e r R k)
      where
      record Rec (m : Sent q) : Set where
        constructor rec
        field
          a : search-of (after-then es m) ≡ TR.after Q (kept-then e es m) r
          c : charges-then es m ≡ TR.charges Q (kept-then e es m) r
          p : pages-sent (see-then es m) ≡ pages-in (T.see Q (kept-then e es m) r)
      H = T.handle Q e r
      seen-one : (hs : List Event) → pages-in (T.see Q (e ∷ hs) r) ≡ page-of (seen H) (pages-in (T.see Q hs (TR.next Q H)))
      seen-one hs = cong pages-in (all-seen hs H)
      after-held : (e : Event) (b′ : Bounded Q q) → search-of b′ ≡ behind Q (spare e r) (then-of e r) → (hs : List Event) → TR.after Q hs (search-of b′) ≡ TR.after Q (unless-page e hs) r
      after-held (page _)    b′ i hs = cong (TR.after Q hs) i
      after-held (work _)    b′ i hs = cong (TR.after Q hs) i
      after-held (move-to _) b′ i hs = cong (TR.after Q hs) i
      charges-held : (e : Event) (b′ : Bounded Q q) → search-of b′ ≡ behind Q (spare e r) (then-of e r) → (hs : List Event) → TR.charge Q (T.handle Q e r) + TR.charges Q hs (search-of b′) ≡ TR.charges Q (unless-page e hs) r
      charges-held (page j)    b′ i hs = both-same (page-free j r) (cong (TR.charges Q hs) i)
      charges-held (work w)    b′ i hs = cong (λ r′ → TR.charge Q (T.handle Q (work w) r) + TR.charges Q hs r′) i
      charges-held (move-to h) b′ i hs = cong (λ r′ → TR.charge Q (T.handle Q (move-to h) r) + TR.charges Q hs r′) i
      pages-held : (e : Event) (b′ : Bounded Q q) → search-of b′ ≡ behind Q (spare e r) (then-of e r) → (hs : List Event) → pages-in (T.see Q hs (search-of b′)) ≡ pages-in (T.see Q (unless-page e hs) r)
      pages-held (page _) b′ i hs = cong (λ r → pages-in (T.see Q hs r)) i
      pages-held (work w) b′ i hs = trans (cong (λ r → pages-in (T.see Q hs r)) i) (sym (trans (cong pages-in (all-seen hs (T.handle Q (work w) r))) (no-page (work w) r tt _)))
      pages-held (move-to h) b′ i hs = trans (cong (λ r → pages-in (T.see Q hs r)) i) (sym (trans (cong pages-in (all-seen hs (T.handle Q (move-to h) r))) (no-page (move-to h) r tt _)))
      rec-of : {m : Sent q} → Case e r R k H m → Rec m
      rec-of (closed _) = rec refl refl refl
      rec-of (sent _)   = rec I.same-after (cong (TR.charge Q H +_) I.same-charges) (trans (cong (page-of (seen H)) I.same-pages) (sym (seen-one (kept es b′))))
        where
        b′ = TR.next Q H with-room (R - length (wire (seen H))) confirmed either Q k (is-ready Q (TR.next Q H))
        module I = Recovered (recovered es b′)
      rec-of (held _ _) = rec (trans I.same-after (after-held e b′ refl hs)) (trans (cong (TR.charge Q H +_) I.same-charges) (charges-held e b′ refl hs)) (trans I.same-pages (pages-held e b′ refl hs))
        where
        b′ = behind Q (spare e r) (TR.next Q H) with-room (R - length notice) confirmed either Q k (is-ready Q (behind Q (spare e r) (TR.next Q H)))
        hs = kept es b′
        module I = Recovered (recovered es b′)
      by : Case e r R k H (handle e b) → Recovered (e ∷ es) b
      by c = record { same-after = Rec.a (rec-of c) ; same-charges = Rec.c (rec-of c) ; same-pages = Rec.p (rec-of c) }

    -- The pages that were sent, all together: one search on the list from the number on.
    one-search : (es : List Event) (b : Bounded Q q) → Sound b → let r = search-of b in
                 Σ (List Request) λ rs → pages-sent (see es b) ≡ read rs (TR.number-of Q r) (W.left-after (TR.first-of Q r) (tree q) (TR.number-of Q r))
    one-search {q} es b@(r@(c from-first first) with-room R confirmed k) s = _ ,
      trans (Recovered.same-pages (recovered es b)) (trans (cong pages-in (see-is (kept es b) c)) (trans (pages-are first q (CA24A.Declining.see-all while-able tree first q (kept es b) c)) (G.one-search while-able tree first q (kept es b) c (Sound.goes s))))
      where
      see-is : (hs : List Event) (c : Client Answer) → T.see Q {q} hs (c from-first first) ≡ CA24A.Declining.see-all while-able tree first q hs c
      see-is []       c = refl
      see-is (e ∷ hs) c with guarded while-able tree first q e c
      ... | o charging n leaving c′ = cong ((o , n) ∷_) (see-is hs c′)

    private
      told-number : (e : Event) (r : Funded Q q) (ps : List (List Answer × Nat)) → last-number (TR.number-of Q r) (page-of (seen (T.handle Q e r)) ps) ≡ last-number (TR.number-of Q (then-of e r)) ps
      told-number (page k) (client T C (replaying _ _ _) from-first first) ps = cong (last-number T) (told-no-page C (replaying _ _ _) ps)
      told-number (page k) (client T C (ready h x)       from-first first) ps with more-counted-in h k x
      ... | reply-in _ _ _ = refl
      told-number (page k) (client T C refused           from-first first) ps = refl
      told-number (work w) r ps = trans (cong (last-number (TR.number-of Q r)) (no-page (work w) r tt ps)) (cong (λ n → last-number n ps) (sym (number-kept (work w) r)))
      told-number (move-to h) r ps = trans (cong (last-number (TR.number-of Q r)) (no-page (move-to h) r tt ps)) (cong (λ n → last-number n ps) (sym (number-kept (move-to h) r)))

    -- The number to go on from is the one on the last page that was sent. So by `one-search` all
    -- answers before it were sent.
    position-told : (es : List Event) (b : Bounded Q q) → TR.number-of Q (search-of (after es b)) ≡ last-number (TR.number-of Q (search-of b)) (pages-sent (see es b))
    position-told []       b = refl
    position-told (e ∷ es) b@(r with-room R confirmed k) = by (case e r R k)
      where
      by : {m : Sent _} → Case e r R k (T.handle Q e r) m → TR.number-of Q (search-of (after-then es m)) ≡ last-number (TR.number-of Q r) (pages-sent (see-then es m))
      by (closed _) = refl
      by (sent _)   = trans (position-told es b′) (sym (told-number e r (pages-sent (see es b′))))
        where b′ = then-of e r with-room (R - length (wire (seen (T.handle Q e r)))) confirmed either Q k (is-ready Q (then-of e r))
      by (held _ _) = trans (position-told es b′) (cong (λ n → last-number n (pages-sent (see es b′))) (number-kept e r))
        where b′ = behind Q (spare e r) (then-of e r) with-room (R - length notice) confirmed either Q k (is-ready Q (behind Q (spare e r) (then-of e r)))

    ----------------------------------------------------------------------
    -- With enough room

    givens : List (Seen Answer × Nat) → List (Reply Q × Nat)
    givens []             = []
    givens ((o , n) ∷ os) = (given o , n) ∷ givens os

    all-wires : List (Seen Answer × Nat) → Nat
    all-wires []             = 0
    all-wires ((o , _) ∷ os) = length (wire o) + all-wires os

    -- No position on the way is longer than P. A number can get shorter when it grows, because
    -- of its check number, so the last one alone doesn't tell.
    At-most : Nat → List Event → Funded Q q → Set
    At-most P []       r = length (position Q r) ≤ P
    At-most P (e ∷ es) r = (length (position Q r) ≤ P) × At-most P es (then-of e r)

    private
      at-first : (P : Nat) (es : List Event) (r : Funded Q q) → At-most P es r → length (position Q r) ≤ P
      at-first P []       r p = p
      at-first P (e ∷ es) r p = fst p

    agrees : (P : Nat) (es : List Event) (b : Bounded Q q) → let r = search-of b in At-most P es r → length notice + (P + all-wires (T.see Q es r)) ≤ room-of b
           → (see es b ≡ givens (T.see Q es r)) × (search-of (after es b) ≡ TR.after Q es r)
    agrees P []       b p l = refl , refl
    agrees {q} P (e ∷ es) b@(r with-room R confirmed k) (p , ps) l = subst Goal (sym is) (all (agrees P es b′ ps fits-then))
      where
      H  = T.handle Q e r
      r′ = TR.next Q H
      u  = length (wire (seen H))
      ws = all-wires (T.see Q es r′)
      b′ = r′ with-room (R - u) confirmed either Q k (is-ready Q r′)
      l′ : length notice + (P + (u + ws)) ≤ R
      l′ = subst (λ os → length notice + (P + all-wires os) ≤ R) (all-seen es H) l
      open-still : (R < length notice + length (position Q r)) ≡ false
      open-still = is-not-less R (length notice + length (position Q r)) (≤-trans (length notice + length (position Q r)) (length notice + (P + (u + ws))) R
        (≤-both (length notice) (length notice) (length (position Q r)) (P + (u + ws)) (≤-refl (length notice)) (≤-trans (length (position Q r)) P (P + (u + ws)) p (on-left P (u + ws)))) l′)
      turn : length notice + (P + (u + ws)) ≡ u + (length notice + (P + ws))
      turn = trans (cong (length notice +_) (swap P u ws)) (swap (length notice) u (P + ws))
      l″ : u + (length notice + (P + ws)) ≤ R
      l″ = subst (_≤ R) turn l′
      after-notice : (a : Nat) → P + ws ≤ a + (P + ws)
      after-notice zero    = ≤-refl (P + ws)
      after-notice (suc a) = ≤-trans (P + ws) (a + (P + ws)) (suc (a + (P + ws))) (after-notice a) (up (a + (P + ws)))
        where
        up : (n : Nat) → n ≤ suc n
        up zero    = tt
        up (suc n) = up n
      not-short : (R < u + length (position Q r′)) ≡ false
      not-short = is-not-less R (u + length (position Q r′)) (≤-trans (u + length (position Q r′)) (u + (length notice + (P + ws))) R
        (≤-both u u (length (position Q r′)) (length notice + (P + ws)) (≤-refl u) (≤-trans (length (position Q r′)) P (length notice + (P + ws)) (at-first P es r′ ps) (≤-trans P (P + ws) (length notice + (P + ws)) (on-left P ws) (after-notice (length notice))))) l″)
      fits-then : length notice + (P + ws) ≤ R - u
      fits-then = rest-fits u (length notice + (P + ws)) R l″
      taken-is : (H : Handled Q q) → (R < length (wire (seen H)) + length (position Q (TR.next Q H))) ≡ false
               → taken (spare e r) R k H ≡ (given (seen H) charging TR.charge Q H and (TR.next Q H with-room (R - length (wire (seen H))) confirmed either Q k (is-ready Q (TR.next Q H))))
      taken-is (o charging n and r′) d = trans (cong (λ short → settle short (spare e r) R k o n r′) d) (cong (λ b → given o charging n and b) (marked-is _ _ _))
      is : handle e b ≡ (given (seen H) charging TR.charge Q H and b′)
      is = trans (cong (λ c → unless c e r R k) open-still) (trans (unless-is e r R k) (taken-is H not-short))
      Goal : Sent q → Set
      Goal m = (see-then es m ≡ givens (T.see Q (e ∷ es) r)) × (search-of (after-then es m) ≡ TR.after Q (e ∷ es) r)
      all : (see es b′ ≡ givens (T.see Q es r′)) × (search-of (after es b′) ≡ TR.after Q es r′) → Goal (given (seen H) charging TR.charge Q H and b′)
      all (i , j) = trans (cong ((given (seen H) , TR.charge Q H) ∷_) i) (sym (cong givens (all-seen es H))) , j

  ----------------------------------------------------------------------
  -- From a text

  -- What is opened is CA25T's opening of the same text, and holds what has to hold.
  opened-sound : (C R limit : Nat) (w : First) (q : Query) (h : Keeping) (text : List Symbol) {b : Bounded Q q} → open-bounded Q C R limit w q h text ≡ opened b
               → Sound b × ((room-of b ≡ R) × F.Opening Q q h text C (search-of b))
  opened-sound C R limit w q h text {b} e = by (open-funded Q C limit w q h text) refl e
    where
    same : {b b′ : Bounded Q q} → opened b ≡ opened {Q} b′ → b ≡ b′
    same {b} = cong (λ { (opened b) → b ; _ → b })
    good : (r : Funded Q q) → F.Opening Q q h text C r → Good r
    good r o = subst Good (sym (F.Opening.its-start o)) (W.good-begun tree (F.Opening.first o) q h (F.Opening.number o) C)
    fitting : (short : Bool) (r : Funded Q q) → (R < length (position Q r)) ≡ short → F.Opening Q q h text C r → if-fits Q short R r ≡ opened b
            → Sound b × ((room-of b ≡ R) × F.Opening Q q h text C (search-of b))
    fitting true  r c o ()
    fitting false r c o i = subst (λ b → Sound b × ((room-of b ≡ R) × F.Opening Q q h text C (search-of b))) (trans (sym (marked-is _ _ _)) (same i))
      (sound (not-less R (length (position Q r)) c) (good r o) (ready-has r (good r o)) , (refl , o))
    by : (o : O.Opened Q q) → open-funded Q C limit w q h text ≡ o → bounded Q R o ≡ opened b → Sound b × ((room-of b ≡ R) × F.Opening Q q h text C (search-of b))
    by (O.refused _) i ()
    by (O.opened r) i j = fitting (R < length (position Q r)) r refl (F.opened-funded Q C limit w q h text i) j

  -- And if it isn't opened, that is Saved's refusal, or the text itself is longer than the room.
  judged-first : (C R limit : Nat) (w : First) (q : Query) (h : Keeping) (text : List Symbol) {why : _} → open-funded Q C limit w q h text ≡ O.refused why → open-bounded Q C R limit w q h text ≡ refused why
  judged-first C R limit w q h text e = cong (bounded Q R) e

  module _ (wire : Seen Answer → List Symbol) (notice : List Symbol) {C R limit : Nat} {w : First} {h : Keeping} {text : List Symbol} {b : Bounded Q q}
           (e : open-bounded Q C R limit w q h text ≡ opened b) (es : List Event) where
    open Sending Q wire notice
    private
      facts = opened-sound C R limit w q h text e
      o     = snd (snd facts)

    -- All that is sent fits in the room that the caller gave.
    never-longer : length (output es b) ≤ R
    never-longer = subst (length (output es b) ≤_) (fst (snd facts)) (within-room wire notice es b (fst facts))

    -- The credit for replays adds up, whatever was withheld.
    accounts : charges wire notice es b + TR.credit-of Q (search-of (after wire notice es b)) ≡ C
    accounts = trans (both-same I.same-charges (cong (TR.credit-of Q) I.same-after)) (TR.accounts Q o (kept wire notice es b))
      where module I = Recovered (recovered wire notice es b)
