{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28R, what holds of an opening with a credit, an allowance and a room, for every client of
-- Saved.Opening, query, text, store, all three numbers, way of writing replies, notice and list of
-- events. A caller that decides by what it was told makes one such list, so this covers it too.
--
--   `is-bounded`      each event is one of CA27I's, with a quota cut down to the allowance. What
--                     follows is by its theorems for one event, and by CA26H's and CA25T's;
--   `held-page`       a page that doesn't fit leaves the search and its text as they were, and makes
--                     no replay, and just what it tried is taken from the allowance;
--   `tried-is`        all new transitions, withheld pages included, and the allowance left are the
--                     allowance given;
--   `sent-or-held`, `number-is`   they are those of the pages sent and of those withheld, and the
--                     number goes on by the first only;
--   `few-tries`       at most as many withheld pages did any work as there was allowance, and
--   `few-notices`     there are at most as many notices as symbols, however often a caller tries;
--   `recovered`, `one-search`   the search is Saved.Funded's on the events without the withheld
--                     pages, and the pages sent have no gap;
--   `position-told`   the text to store goes on from the last page that was sent;
--   `within-room`, `adds-up`, `can-store`, `opens-again`   as at CA27I;
--   `after-tries`     after withheld pages in a row, what follows is that of a session which never
--                     tried, with less room and allowance;
--   `agrees`          if the allowance and the room are large enough, all is shown as Saved.Funded
--                     shows it;
--   `both-accounts`   from a text, the credit and the allowance add up;
--   `all-within`      with the opening, everything that is sent fits in the room, a refusal included.
module CA28R.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_; ≤-refl; ≤-suc)
open import Agda.Builtin.Nat using (_-_; _<_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request; _answers-within_)
open import CA11J.RoundsStores using (Keeping)
open import CA19J.Runs using (≤-trans; ≤-both; +-zero; +-suc)
open import CA21B.Exact using (read)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (Client; client; Standing; replaying; ready; _costing_then_; step) renaming (refused to is-refused)
import CA23D.Within as W
import CA24A.Declining as D
import CA24A.Right as G
import CA25T.Opening
open import CA25T.Right as TR using ()
open import CA24O.Opening using (_from-first_)
import CA24O.Right as FR
open import CA26H.Paged as P using (within-pages; gone)
import CA26H.Right as HR
open import CA27I.Bounded as B using (Bounded; _with-room_confirmed_)
import CA27I.Right as BR
open import Saved.Funded as F using (Event; work; page; move-to; Seen; passed; declined; Funded; _charging_and_)
open import Saved.Header using (First; as-stored; exactly; within)
open import Saved.Opening using (Queries)
open import CA28R.Session

private
  variable
    A : Set

  assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  assoc zero    b c = refl
  assoc (suc a) b c = cong suc (assoc a b c)

  swap : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
  swap zero    b c = refl
  swap (suc a) b c = trans (cong suc (swap a b c)) (sym (+-suc b (a + c)))

  and-rest : (n C : Nat) → n ≤ C → n + (C - n) ≡ C
  and-rest zero    C       p = refl
  and-rest (suc n) (suc C) p = cong suc (and-rest n C p)

  up-to : (a n : Nat) → a ≤ a + n
  up-to zero    n = tt
  up-to (suc a) n = up-to a n

  not-less : (a b : Nat) → (a < b) ≡ false → b ≤ a
  not-less a       zero    e = tt
  not-less (suc a) (suc b) e = not-less a b e

  ++-nil : (xs : List A) → xs ++ [] ≡ xs
  ++-nil []       = refl
  ++-nil (x ∷ xs) = cong (x ∷_) (++-nil xs)

  ++-assoc : (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-assoc []       ys zs = refl
  ++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

module _ (Q : Queries) where
  open Queries Q

  private variable
    q : Query

  bounded-in : Session Q q → Bounded Q q
  bounded-in (b with-pages _) = b
  allowance-in : Session Q q → Nat
  allowance-in (_ with-pages P) = P
  search-of : Session Q q → Funded Q q
  search-of s = BR.search-of Q (bounded-in s)
  number-now : Session Q q → Nat
  number-now s = TR.number-of Q (search-of s)

  room-now : Session Q q → Nat
  room-now s = BR.room-of Q (bounded-in s)
  Sound : Session Q q → Set
  Sound s = BR.Sound Q (bounded-in s)
  known : Session Q q → Bool
  known s = BR.known-of Q (bounded-in s)

  seen-in : F.Handled Q q → Seen Answer
  seen-in (o charging _ and _) = o

  -- What Saved.Funded makes of the event.
  made-of : Event → Session Q q → F.Handled Q q
  made-of e s = F.handle Q (within-pages (allowance-in s) e) (search-of s)

  -- The new transitions that this makes, whatever is sent.
  new-of : Event → Session Q q → Nat
  new-of e@(page _)    s = tried (number-now s) (seen-in (made-of e s))
  new-of e@(work _)    s = 0
  new-of e@(move-to _) s = 0

  ----------------------------------------------------------------------
  -- One step of Saved.Funded, with the quota cut down

  private
    -- No more than was left, and the number goes on by just that.
    Facts : Event → Session Q q → Set
    Facts e s = (new-of e s ≤ allowance-in s) × (TR.number-of Q (TR.next Q (made-of e s)) ≡ number-now s + new-of e s)

    zero-of : (n : Nat) → n ≤ 0 → n ≡ 0
    zero-of zero p = refl

    facts : (e : Event) (s : Session Q q) → Facts e s
    facts {q} e@(page k) (client T C z from-first first with-room R confirmed b with-pages P)
      with step tree first q (within-pages P e) (client T C z) | HR.step-within tree first q P e T C z | HR.step-number tree first q (within-pages P e) T C z
    ... | o costing n then client _ _ _ | p | i = p , i
    facts {q} e@(work w) (client T C z from-first first with-room R confirmed b with-pages P)
      with step tree first q e (client T C z) | HR.step-within tree first q 0 e T C z | HR.step-number tree first q e T C z
    ... | o costing n then client _ _ _ | p | i = tt , trans i (cong (T +_) (zero-of _ p))
    facts {q} e@(move-to h) (client T C z from-first first with-room R confirmed b with-pages P) with D.declines D.while-able e (client T C z)
    ... | true  = tt , sym (+-zero T)
    ... | false with step tree first q e (client T C z) | HR.step-within tree first q 0 e T C z | HR.step-number tree first q e T C z
    ... | o costing n then client _ _ _ | p | i = tt , trans i (cong (T +_) (zero-of _ p))

  -- The answers and the number of a page, whatever it is called.
  page-shown : Shows Answer → List (List Answer × Nat) → List (List Answer × Nat)
  page-shown (shown (P.passed o))          ps = BR.page-of Q (passed o) ps
  page-shown (shown (P.out-of-pages vs T)) ps = (vs , T) ∷ ps
  page-shown (declined _ _)                ps = ps

  private
    page-named : (P : Nat) (e : Event) (o : Seen Answer) (ps : List (List Answer × Nat)) → page-shown (named P e o) ps ≡ BR.page-of Q o ps
    page-named P e (declined _ _) ps = refl
    page-named P e (passed o)     ps = by (P.clipped P e) (P.wanted-by e) o
      where
      by : (a : Bool) (k : Nat) (o : F.Shown Answer) → page-shown (shown (P.judged a k o)) ps ≡ BR.page-of Q (passed o) ps
      by a k (F.answered vs T st) = named-so a (length vs < k) st
        where
        open import Kics.Runtime using (Status; cut; exhausted)
        named-so : (a b : Bool) (st : Status) → page-shown (shown (P.stopped a b vs T st)) ps ≡ (vs , T) ∷ ps
        named-so true  true  cut       = refl
        named-so true  true  exhausted = refl
        named-so true  false st        = refl
        named-so false b     st        = refl
      by a k F.there             = refl
      by a k (F.suspended _)     = refl
      by a k (F.out-of-credit _) = refl
      by a k F.no-such-number    = refl

  module _ (frame : Shows Answer → List Symbol) (notice : List Symbol) where
    open Sending Q frame notice

    -- CA27I's client for one event, with the replies written as they are here.
    wire : Nat → Event → Seen Answer → List Symbol
    wire P e o = frame (named P e o)
    module One (P : Nat) (e : Event) = B.Sending Q (wire P e) notice

    data Alike (P : Nat) (e : Event) (b₀ : Bounded Q q) (o : Seen Answer) (m : Nat) : Sent q → One.Sent P e q → Set where
      neither : Alike P e b₀ o m (shut (b₀ with-pages P)) (One.shut b₀)
      sent    : (n : Nat) (b : Bounded Q q) → Alike P e b₀ o m (given (named P e o) again n new m then (b with-pages (P - m))) (One._charging_and_ (B.given o) n b)
      held    : (n : Nat) (b : Bounded Q q) → Alike P e b₀ o m (withheld again n new m then (b with-pages (P - m))) (One._charging_and_ B.withheld n b)

    taken-alike : (P : Nat) (e : Event) (b₀ : Bounded Q q) (count : Seen Answer → Nat) (old : Maybe (Funded Q q)) (R : Nat) (k : Bool) (h : F.Handled Q q)
                → Alike P e b₀ (seen-in h) (count (seen-in h)) (taken count e old R k P h) (One.taken P e old R k h)
    taken-alike P e b₀ count old R k (o charging n and r′) = by (R < length (wire P e o) + length (B.position Q r′))
      where
      by : (short : Bool) → Alike P e b₀ o (count o) (settle short old R k P (named P e o) n (count o) r′) (One.settle P e short old R k o n r′)
      by true  = held n _
      by false = sent n _

    -- Each event is one of CA27I's, with a quota cut down to the allowance.
    is-bounded : (e : Event) (s : Session Q q) → let P = allowance-in s in
                 Alike P e (bounded-in s) (seen-in (made-of e s)) (new-of e s) (handle e s) (One.handle P e (within-pages P e) (bounded-in s))
    is-bounded e@(page _) (r@(client _ _ _ from-first _) with-room R confirmed k with-pages P) with R < length notice + length (B.position Q r)
    ... | true  = neither
    ... | false = taken-alike P e _ _ (just r) R k (F.handle Q (within-pages P e) r)
    is-bounded e@(work _) (r with-room R confirmed k with-pages P) with R < length notice + length (B.position Q r)
    ... | true  = neither
    ... | false = taken-alike P e _ _ nothing R k (F.handle Q e r)
    is-bounded e@(move-to _) (r with-room R confirmed k with-pages P) with R < length notice + length (B.position Q r)
    ... | true  = neither
    ... | false = taken-alike P e _ _ nothing R k (F.handle Q e r)

    -- The part of an event that Saved.Funded's search has gone through: nothing, if it wasn't
    -- taken, or was a page whose answers weren't sent.
    unless-page : Event → List Event
    unless-page e@(page _)    = []
    unless-page e@(work _)    = e ∷ []
    unless-page e@(move-to _) = e ∷ []

    part : Nat → Event → Sent q → List Event
    part P e (shut _)                       = []
    part P e (given _ again _ new _ then _)  = within-pages P e ∷ []
    part P e (withheld again _ new _ then _) = unless-page e

    page-in : Reply Q → List (List Answer × Nat) → List (List Answer × Nat)
    page-in (given o) ps = page-shown o ps
    page-in withheld  ps = ps

    -- All that one event does.
    record Step (e : Event) (s : Session Q q) (o : Reply Q) (n m : Nat) (s′ : Session Q q) (hs : List Event) : Set where
      field
        its-new      : m ≡ new-of e s
        room-paid    : length (written o) + room-now s′ ≡ room-now s
        still-sound  : Sound s → Sound s′
        still-known  : known s ≡ true → known s′ ≡ true
        allowed      : allowance-in s′ ≡ allowance-in s - m
        no-more      : m ≤ allowance-in s
        search-is    : search-of s′ ≡ TR.after Q hs (search-of s)
        charge-is    : n ≡ TR.charges Q hs (search-of s)
        pages-are    : BR.pages-in Q (F.see Q hs (search-of s)) ≡ page-in o []
        told         : number-now s′ ≡ BR.last-number (number-now s) (page-in o [])

    data Went (e : Event) (s : Session Q q) : Sent q → Set where
      stays : Went e s (shut s)
      sent  : {o : Shows Answer} {n m : Nat} {s′ : Session Q q} → Step e s (given o) n m s′ (within-pages (allowance-in s) e ∷ []) → number-now s′ ≡ number-now s + m → Went e s (given o again n new m then s′)
      held  : {n m : Nat} {s′ : Session Q q} → Step e s withheld n m s′ (unless-page e) → number-now s′ ≡ number-now s → (BR.known-of Q (bounded-in s) ≡ true → last-text s′ ≡ last-text s) → Went e s (withheld again n new m then s′)

    private
      -- What CA27I proves of the same event, written for either client's reply.
      record Known (P : Nat) (e : Event) (b₀ : Bounded Q q) (x : One.Sent P e q) : Set where
        e′ = within-pages P e
        w  = wire P e
        field
          room  : length (BR.replies-then Q w notice [] x) + BR.room-of Q (BR.after-then Q w notice [] x) ≡ BR.room-of Q b₀
          sound : BR.Sound Q b₀ → BR.Sound Q (BR.after-then Q w notice [] x)
          mark  : BR.known-of Q b₀ ≡ true → BR.known-of Q (BR.after-then Q w notice [] x) ≡ true
          state : BR.search-of Q (BR.after-then Q w notice [] x) ≡ TR.after Q (BR.kept-then Q w notice e′ [] x) (BR.search-of Q b₀)
          cost  : BR.charges-then Q w notice [] x ≡ TR.charges Q (BR.kept-then Q w notice e′ [] x) (BR.search-of Q b₀)
          pages : BR.pages-sent Q (One.see-then P e [] x) ≡ BR.pages-in Q (F.see Q (BR.kept-then Q w notice e′ [] x) (BR.search-of Q b₀))
          told  : TR.number-of Q (BR.search-of Q (BR.after-then Q w notice [] x)) ≡ BR.last-number (TR.number-of Q (BR.search-of Q b₀)) (BR.pages-sent Q (One.see-then P e [] x))

      known-of : (P : Nat) (e : Event) (b₀ : Bounded Q q) → Known P e b₀ (One.handle P e (within-pages P e) b₀)
      known-of P e b₀ = record
        { room  = BR.adds-up Q w notice es b₀
        ; sound = BR.sound-after Q w notice es b₀
        ; mark  = BR.still-known Q w notice es b₀
        ; state = BR.Recovered.same-after rec
        ; cost  = BR.Recovered.same-charges rec
        ; pages = BR.Recovered.same-pages rec
        ; told  = BR.position-told Q w notice es b₀
        }
        where
        w   = wire P e
        es  = within-pages P e ∷ []
        rec = BR.recovered Q w notice es b₀

      same-part : (P : Nat) (e : Event) → BR.unless-page Q (wire P e) notice (within-pages P e) [] ≡ unless-page e
      same-part P (page _)    = refl
      same-part P (work _)    = refl
      same-part P (move-to _) = refl

      number-is-in : (r r′ : Funded Q q) → r ≡ r′ → TR.number-of Q r ≡ TR.number-of Q r′
      number-is-in r r′ = cong (TR.number-of Q)

    went : (e : Event) (s : Session Q q) → Went e s (handle e s)
    went e s@(b₀ with-pages P) = by (is-bounded e s) (known-of P e b₀) refl (λ i → BR.not-passed Q (wire P e) notice (within-pages P e) b₀ i)
      where
      F′ = facts e s
      by : {x : Sent _} {y : One.Sent P e _} → Alike P e b₀ (seen-in (made-of e s)) (new-of e s) x y → Known P e b₀ y → One.handle P e (within-pages P e) b₀ ≡ y
         → ({n : Nat} {b′ : Bounded Q _} → One.handle P e (within-pages P e) b₀ ≡ (One._charging_and_ B.withheld n b′)
            → (B.position Q (BR.search-of Q b′) ≡ B.position Q (BR.search-of Q b₀)) × (BR.known-of Q b₀ ≡ true → One.last-text P e b′ ≡ One.last-text P e b₀)) → Went e s x
      by neither    k i t = stays
      by (sent n b) k i t = sent (record
        { its-new = refl
        ; room-paid = trans (cong (λ os → length os + BR.room-of Q b) (sym (++-nil (wire P e (seen-in (made-of e s)))))) (Known.room k)
        ; still-sound = Known.sound k ; still-known = Known.mark k ; allowed = refl ; no-more = fst F′
        ; search-is = Known.state k ; charge-is = trans (sym (+-zero n)) (Known.cost k)
        ; pages-are = trans (sym (Known.pages k)) (sym (page-named P e (seen-in (made-of e s)) []))
        ; told = trans (Known.told k) (cong (BR.last-number (TR.number-of Q (BR.search-of Q b₀))) (sym (page-named P e (seen-in (made-of e s)) []))) })
        (trans (cong (TR.number-of Q) (Known.state k)) (snd F′))
      by (held n b) k i t = held (record
        { its-new = refl
        ; room-paid = trans (cong (λ os → length os + BR.room-of Q b) (sym (++-nil notice))) (Known.room k)
        ; still-sound = Known.sound k ; still-known = Known.mark k ; allowed = refl ; no-more = fst F′
        ; search-is = subst (λ hs → BR.search-of Q b ≡ TR.after Q hs (BR.search-of Q b₀)) (same-part P e) (Known.state k)
        ; charge-is = trans (sym (+-zero n)) (subst (λ hs → n + 0 ≡ TR.charges Q hs (BR.search-of Q b₀)) (same-part P e) (Known.cost k))
        ; pages-are = subst (λ hs → BR.pages-in Q (F.see Q hs (BR.search-of Q b₀)) ≡ []) (same-part P e) (sym (Known.pages k)) ; told = Known.told k })
        (Known.told k) (λ p → text-same b b₀ (snd (t i) p))
        where
        text-same : (b b′ : Bounded Q _) → One.last-text P e b ≡ One.last-text P e b′ → last-text (b with-pages (P - new-of e s)) ≡ last-text (b′ with-pages P)
        text-same (_ with-room _ confirmed true)  (_ with-room _ confirmed true)  p = p
        text-same (_ with-room _ confirmed true)  (_ with-room _ confirmed false) p = p
        text-same (_ with-room _ confirmed false) (_ with-room _ confirmed true)  p = p
        text-same (_ with-room _ confirmed false) (_ with-room _ confirmed false) p = p

    ----------------------------------------------------------------------
    -- A page that doesn't fit

    -- The session after a step, whatever was said.
    next : Sent q → Session Q q
    next (shut s)                 = s
    next (_ again _ new _ then s) = s

    -- The search and its text are those from before it, and nothing is replayed. Just what the page
    -- had made is taken from the allowance, and just the notice from the room.
    record Held (k : Request) (s : Session Q q) (n m : Nat) (s′ : Session Q q) : Set where
      field
        same-search : search-of s′ ≡ search-of s
        same-text   : known s ≡ true → last-text s′ ≡ last-text s
        no-replay   : n ≡ 0
        its-work    : m ≡ new-of (page k) s
        work-paid   : m + allowance-in s′ ≡ allowance-in s
        room-left   : length notice + room-now s′ ≡ room-now s

    private
      split : (a m left : Nat) → m ≤ a → left ≡ a - m → m + left ≡ a
      split a m left p e = trans (cong (m +_) e) (and-rest m a p)

      Is-held : (Nat → Nat → Session Q q → Set) → Sent q → Set
      Is-held G (shut _)                       = ⊤
      Is-held G (given _ again _ new _ then _)  = ⊤
      Is-held G (withheld again n new m then s) = G n m s

    held-page : (k : Request) (s : Session Q q) {n m : Nat} {s′ : Session Q q} → handle (page k) s ≡ (withheld again n new m then s′) → Held k s n m s′
    held-page k s i = subst (Is-held (Held k s)) i (by (went (page k) s))
      where
      by : {x : Sent _} → Went (page k) s x → Is-held (Held k s) x
      by stays        = tt
      by (sent _ _)   = tt
      by (held {m = m} {s′ = s′} f _ t) = record
        { same-search = Step.search-is f ; same-text = t ; no-replay = Step.charge-is f ; its-work = Step.its-new f
        ; work-paid = split (allowance-in s) m (allowance-in s′) (Step.no-more f) (Step.allowed f) ; room-left = Step.room-paid f }

    ----------------------------------------------------------------------
    -- Any events

    after      : List Event → Session Q q → Session Q q
    after-then : List Event → Sent q → Session Q q
    after []       s = s
    after (e ∷ es) s = after-then es (handle e s)
    after-then es (shut s)                 = s
    after-then es (_ again _ new _ then s) = after es s

    -- The replies and notices, without the text at the end.
    replies : List Line → List Symbol
    replies []             = []
    replies ((o , _) ∷ ls) = written o ++ replies ls

    -- Sums of what is said: the transitions made again, all new ones, and the new ones of
    -- replies that were sent and that were not.
    replayed all-tried of-sent of-held : List Line → Nat
    replayed  []                            = 0
    replayed  ((_ , (n , _)) ∷ ls)          = n + replayed ls
    all-tried []                            = 0
    all-tried ((_ , (_ , m)) ∷ ls)          = m + all-tried ls
    of-sent   []                            = 0
    of-sent   ((given _ , (_ , m)) ∷ ls)    = m + of-sent ls
    of-sent   ((withheld , _) ∷ ls)         = of-sent ls
    of-held   []                            = 0
    of-held   ((given _ , _) ∷ ls)          = of-held ls
    of-held   ((withheld , (_ , m)) ∷ ls)   = m + of-held ls

    pages-sent : List Line → List (List Answer × Nat)
    pages-sent []             = []
    pages-sent ((o , _) ∷ ls) = page-in o (pages-sent ls)

    -- The events that Saved.Funded's search has gone through, with each quota cut down to what was
    -- left then.
    kept      : List Event → Session Q q → List Event
    kept-then : List Event → Nat → Event → Sent q → List Event
    kept []       s = []
    kept (e ∷ es) s = part (allowance-in s) e (handle e s) ++ kept-then es (allowance-in s) e (handle e s)
    kept-then es P e (shut _)                 = []
    kept-then es P e (_ again _ new _ then s) = kept es s

    -- What the caller sends is what it is told, and the text.
    output-is : (es : List Event) (s : Session Q q) → output es s ≡ replies (see es s) ++ last-text (after es s)
    output-is []       s = refl
    output-is (e ∷ es) s = by (handle e s)
      where
      by : (x : Sent _) → output-then es x ≡ replies (see-then es x) ++ last-text (after-then es x)
      by (shut _)                 = refl
      by (o again _ new _ then s) = trans (cong (written o ++_) (output-is es s)) (sym (++-assoc (written o) (replies (see es s)) _))

    private
      paid : (os rs : List Symbol) (left mid R : Nat) → length os + mid ≡ R → length rs + left ≡ mid → length (os ++ rs) + left ≡ R
      paid os rs left mid R a b = trans (cong (_+ left) (BR.length-++ os rs)) (trans (assoc (length os) (length rs) left) (trans (cong (length os +_) b) a))

      after-++ : (xs ys : List Event) (r : Funded Q q) → TR.after Q (xs ++ ys) r ≡ TR.after Q ys (TR.after Q xs r)
      after-++ []       ys r = refl
      after-++ (x ∷ xs) ys r = after-++ xs ys (TR.next Q (F.handle Q x r))
      charges-++ : (xs ys : List Event) (r : Funded Q q) → TR.charges Q (xs ++ ys) r ≡ TR.charges Q xs r + TR.charges Q ys (TR.after Q xs r)
      charges-++ []       ys r = refl
      charges-++ (x ∷ xs) ys r = trans (cong (TR.charge Q (F.handle Q x r) +_) (charges-++ xs ys (TR.next Q (F.handle Q x r)))) (sym (assoc (TR.charge Q (F.handle Q x r)) _ _))

    -- One invariant for all that follows.
    record Along (es : List Event) (s : Session Q q) (ls : List Line) (s′ : Session Q q) (hs : List Event) : Set where
      field
        room-paid   : length (replies ls) + room-now s′ ≡ room-now s
        still-sound : Sound s → Sound s′
        still-known : known s ≡ true → known s′ ≡ true
        work-paid   : all-tried ls + allowance-in s′ ≡ allowance-in s
        goes-on     : number-now s′ ≡ number-now s + of-sent ls
        search-is   : search-of s′ ≡ TR.after Q hs (search-of s)
        charge-is   : replayed ls ≡ TR.charges Q hs (search-of s)

    along : (es : List Event) (s : Session Q q) → Along es s (see es s) (after es s) (kept es s)
    along []       s = record { room-paid = refl ; still-sound = λ p → p ; still-known = λ p → p ; work-paid = refl ; goes-on = sym (+-zero (number-now s)) ; search-is = refl ; charge-is = refl }
    along (e ∷ es) s = by (went e s)
      where
      P = allowance-in s
      on : (o : Reply Q) (n m : Nat) (s′ : Session Q _) (hs : List Event) → Step e s o n m s′ hs
         → number-now s′ + of-sent (see es s′) ≡ number-now s + of-sent ((o , (n , m)) ∷ see es s′)
         → Along (e ∷ es) s ((o , (n , m)) ∷ see es s′) (after es s′) (hs ++ kept es s′)
      on o n m s′ hs f g = record
        { room-paid   = paid (written o) (replies (see es s′)) (room-now (after es s′)) (room-now s′) (room-now s) (Step.room-paid f) A.room-paid
        ; still-sound = λ p → A.still-sound (Step.still-sound f p)
        ; still-known = λ p → A.still-known (Step.still-known f p)
        ; work-paid   = trans (assoc m _ _) (split P m _ (Step.no-more f) (trans A.work-paid (Step.allowed f)))
        ; goes-on     = trans A.goes-on g
        ; search-is   = trans A.search-is (trans (cong (TR.after Q (kept es s′)) (Step.search-is f)) (sym (after-++ hs (kept es s′) (search-of s))))
        ; charge-is   = trans (trans (cong (n +_) A.charge-is) (trans (cong (_+ TR.charges Q (kept es s′) (search-of s′)) (Step.charge-is f)) (cong (λ r → TR.charges Q hs (search-of s) + TR.charges Q (kept es s′) r) (Step.search-is f)))) (sym (charges-++ hs (kept es s′) (search-of s)))
        }
        where module A = Along (along es s′)
      by : {x : Sent _} → Went e s x → Along (e ∷ es) s (see-then es x) (after-then es x) (part P e x ++ kept-then es P e x)
      by stays = record { room-paid = refl ; still-sound = λ p → p ; still-known = λ p → p ; work-paid = refl ; goes-on = sym (+-zero (number-now s)) ; search-is = refl ; charge-is = refl }
      by (sent {o} {n} {m} {s′} f i)   = on (given o) n m s′ _ f (trans (cong (_+ of-sent (see es s′)) i) (assoc (number-now s) m _))
      by (held {n} {m} {s′} f i t) = on withheld n m s′ _ f (cong (_+ of-sent (see es s′)) i)

    -- What was tried, and what is left.
    tried-is : (es : List Event) (s : Session Q q) → all-tried (see es s) + allowance-in (after es s) ≡ allowance-in s
    tried-is es s = Along.work-paid (along es s)

    adds-up : (es : List Event) (s : Session Q q) → length (replies (see es s)) + room-now (after es s) ≡ room-now s
    adds-up es s = Along.room-paid (along es s)

    -- Only the work for pages that were sent moves the search on.
    number-is : (es : List Event) (s : Session Q q) → number-now (after es s) ≡ number-now s + of-sent (see es s)
    number-is es s = Along.goes-on (along es s)

    sent-or-held : (ls : List Line) → all-tried ls ≡ of-sent ls + of-held ls
    sent-or-held []                            = refl
    sent-or-held ((given _ , (_ , m)) ∷ ls)    = trans (cong (m +_) (sent-or-held ls)) (sym (assoc m (of-sent ls) (of-held ls)))
    sent-or-held ((withheld , (_ , m)) ∷ ls)   = trans (cong (m +_) (sent-or-held ls)) (swap m (of-sent ls) (of-held ls))

    ----------------------------------------------------------------------
    -- Tries again and again

    notices costly : List Line → Nat
    notices []                              = 0
    notices ((given _ , _) ∷ ls)            = notices ls
    notices ((withheld , _) ∷ ls)           = suc (notices ls)
    costly  []                              = 0
    costly  ((given _ , _) ∷ ls)            = costly ls
    costly  ((withheld , (_ , zero)) ∷ ls)  = costly ls
    costly  ((withheld , (_ , suc _)) ∷ ls) = suc (costly ls)

    private
      later : (a n b : Nat) → a ≤ b → a ≤ n + b
      later a zero    b p = p
      later a (suc n) b p = ≤-suc′ a (n + b) (later a n b p)
        where
        ≤-suc′ : (a b : Nat) → a ≤ b → a ≤ suc b
        ≤-suc′ zero    b       p = tt
        ≤-suc′ (suc a) (suc b) p = ≤-suc′ a b p

      costly-tried : (ls : List Line) → costly ls ≤ all-tried ls
      costly-tried []                              = tt
      costly-tried ((given _ , (_ , m)) ∷ ls)      = later (costly ls) m (all-tried ls) (costly-tried ls)
      costly-tried ((withheld , (_ , zero)) ∷ ls)  = costly-tried ls
      costly-tried ((withheld , (_ , suc m)) ∷ ls) = later (costly ls) m (all-tried ls) (costly-tried ls)

      noted : 1 ≤ length notice → (ls : List Line) → notices ls ≤ length (replies ls)
      noted p []                     = tt
      noted p ((given o , _) ∷ ls)   = subst (notices ls ≤_) (sym (BR.length-++ (frame o) (replies ls))) (later (notices ls) (length (frame o)) (length (replies ls)) (noted p ls))
      noted p ((withheld , _) ∷ ls)  = subst (suc (notices ls) ≤_) (sym (BR.length-++ notice (replies ls))) (≤-both 1 (length notice) (notices ls) (length (replies ls)) p (noted p ls))

    -- Withheld pages that did any work are at most as many as there was allowance.
    few-tries : (es : List Event) (s : Session Q q) → costly (see es s) ≤ allowance-in s
    few-tries es s = subst (costly (see es s) ≤_) (tried-is es s) (≤-trans (costly (see es s)) (all-tried (see es s)) _ (costly-tried (see es s)) (up-to (all-tried (see es s)) _))

    -- And notices of any kind end by the room, also those that did no work.
    few-notices : 1 ≤ length notice → (es : List Event) (s : Session Q q) → notices (see es s) ≤ room-now s
    few-notices p es s = subst (notices (see es s) ≤_) (adds-up es s) (≤-trans (notices (see es s)) (length (replies (see es s))) _ (noted p (see es s)) (up-to (length (replies (see es s))) _))

    Pages : List Event → Set
    Pages []               = ⊤
    Pages (page _ ∷ es)    = Pages es
    Pages (work _ ∷ es)    = ⊥
    Pages (move-to _ ∷ es) = ⊥

    All-held : List Line → Set
    All-held []                   = ⊤
    All-held ((given _ , _) ∷ ls)  = ⊥
    All-held ((withheld , _) ∷ ls) = All-held ls

    -- After any number of pages that weren't sent it is the search from before the first of them.
    after-tries : (es : List Event) (s : Session Q q) → Pages es → All-held (see es s) → search-of (after es s) ≡ search-of s
    after-tries []            s p h = refl
    after-tries (page k ∷ es) s p h = by (went (page k) s) h
      where
      by : {x : Sent _} → Went (page k) s x → All-held (see-then es x) → search-of (after-then es x) ≡ search-of s
      by stays                  h = refl
      by (sent _ _)             ()
      by (held {s′ = s′} f _ _) h = trans (after-tries es s′ p h) (Step.search-is f)

    ----------------------------------------------------------------------
    -- The room

    private
      no-longer : (s : Session Q q) → length (last-text s) ≤ length (B.position Q (search-of s))
      no-longer (r with-room _ confirmed true  with-pages _) = ≤-refl (length (B.position Q r))
      no-longer (r with-room _ confirmed false with-pages _) = tt

    sound-after : (es : List Event) (s : Session Q q) → Sound s → Sound (after es s)
    sound-after es s = Along.still-sound (along es s)

    -- All that is sent, whatever the events.
    within-room : (es : List Event) (s : Session Q q) → Sound s → length (output es s) ≤ room-now s
    within-room es s p = subst (_≤ room-now s) (sym (trans (cong length (output-is es s)) (BR.length-++ (replies (see es s)) (last-text (after es s)))))
      (subst (length (replies (see es s)) + length (last-text (after es s)) ≤_) (adds-up es s)
        (≤-both (length (replies (see es s))) (length (replies (see es s))) (length (last-text (after es s))) (room-now (after es s)) (≤-refl (length (replies (see es s))))
          (≤-trans (length (last-text (after es s))) (length (B.position Q (search-of (after es s)))) (room-now (after es s)) (no-longer (after es s)) (BR.Sound.reserved (sound-after es s p)))))

    -- Once the search was ready its text can be sent, after any events.
    can-store : (es : List Event) (s : Session Q q) → known s ≡ true → last-text (after es s) ≡ B.position Q (search-of (after es s))
    can-store es s e = by (after es s) (Along.still-known (along es s) e)
      where
      by : (s : Session Q _) → known s ≡ true → last-text s ≡ B.position Q (search-of s)
      by (_ with-room _ confirmed true with-pages _) _ = refl

    -- And Saved.Funded opens it, by either policy for the first limit.
    opens-again : (s : Session Q q) → Sound s → known s ≡ true → (limit : Nat) → within limit (last-text s) ≡ true → (C : Nat) (h : Keeping)
                → TR.Again Q C limit h as-stored (last-text s) (search-of s) × TR.Again Q C limit h (exactly (TR.first-of Q (search-of s))) (last-text s) (search-of s)
    opens-again (b@(_ with-room _ confirmed true) with-pages _) p e limit w C h = snd (BR.opens-again Q (λ _ → []) notice b p e limit w C h)

    ----------------------------------------------------------------------
    -- It is Saved.Funded's search

    private
      pages-++ : (xs ys : List (Seen Answer × Nat)) → BR.pages-in Q (xs ++ ys) ≡ BR.pages-in Q xs ++ BR.pages-in Q ys
      pages-++ []                                    ys = refl
      pages-++ ((passed (F.answered vs T _) , _) ∷ xs)  ys = cong ((vs , T) ∷_) (pages-++ xs ys)
      pages-++ ((passed F.there , _) ∷ xs)              ys = pages-++ xs ys
      pages-++ ((passed (F.suspended _) , _) ∷ xs)      ys = pages-++ xs ys
      pages-++ ((passed (F.out-of-credit _) , _) ∷ xs)  ys = pages-++ xs ys
      pages-++ ((passed F.no-such-number , _) ∷ xs)     ys = pages-++ xs ys
      pages-++ ((declined _ _ , _) ∷ xs)                ys = pages-++ xs ys

      see-++ : (xs ys : List Event) (r : Funded Q q) → F.see Q (xs ++ ys) r ≡ F.see Q xs r ++ F.see Q ys (TR.after Q xs r)
      see-++ []       ys r = refl
      see-++ {q} (x ∷ xs) ys r = by (F.handle Q x r)
        where
        by : (h : F.Handled Q q) → CA25T.Opening.see-then Q (xs ++ ys) h ≡ CA25T.Opening.see-then Q xs h ++ F.see Q ys (TR.after Q xs (TR.next Q h))
        by (o charging n and r′) = cong ((o , n) ∷_) (see-++ xs ys r′)

      in-front : (o : Reply Q) (ps : List (List Answer × Nat)) → page-in o ps ≡ page-in o [] ++ ps
      in-front withheld                                        ps = refl
      in-front (given (shown (P.passed (F.answered _ _ _))))   ps = refl
      in-front (given (shown (P.passed F.there)))              ps = refl
      in-front (given (shown (P.passed (F.suspended _))))      ps = refl
      in-front (given (shown (P.passed (F.out-of-credit _))))  ps = refl
      in-front (given (shown (P.passed F.no-such-number)))     ps = refl
      in-front (given (shown (P.out-of-pages _ _)))            ps = refl
      in-front (given (declined _ _))                          ps = refl

      last-++ : (n : Nat) (ps rs : List (List Answer × Nat)) → BR.last-number n (ps ++ rs) ≡ BR.last-number (BR.last-number n ps) rs
      last-++ n []             rs = refl
      last-++ n ((_ , m) ∷ ps) rs = last-++ m ps rs

    -- On the events without the withheld pages: the same state, charges and pages.
    record Recovered (es : List Event) (s : Session Q q) : Set where
      field
        same-state   : search-of (after es s) ≡ TR.after Q (kept es s) (search-of s)
        same-charges : replayed (see es s) ≡ TR.charges Q (kept es s) (search-of s)
        same-pages   : pages-sent (see es s) ≡ BR.pages-in Q (F.see Q (kept es s) (search-of s))

    private
      pages-same : (es : List Event) (s : Session Q q) → pages-sent (see es s) ≡ BR.pages-in Q (F.see Q (kept es s) (search-of s))
      pages-same []       s = refl
      pages-same (e ∷ es) s = by (went e s)
        where
        P = allowance-in s
        on : (o : Reply Q) {n m : Nat} (s′ : Session Q _) (hs : List Event) → Step e s o n m s′ hs → page-in o (pages-sent (see es s′)) ≡ BR.pages-in Q (F.see Q (hs ++ kept es s′) (search-of s))
        on o s′ hs f = trans (in-front o _) (trans (trans (cong (_++ pages-sent (see es s′)) (sym (Step.pages-are f))) (cong (BR.pages-in Q (F.see Q hs (search-of s)) ++_) (trans (pages-same es s′) (cong (λ r → BR.pages-in Q (F.see Q (kept es s′) r)) (Step.search-is f)))))
          (sym (trans (cong (BR.pages-in Q) (see-++ hs (kept es s′) (search-of s))) (pages-++ (F.see Q hs (search-of s)) _))))
        by : {x : Sent _} → Went e s x → pages-sent (see-then es x) ≡ BR.pages-in Q (F.see Q (part P e x ++ kept-then es P e x) (search-of s))
        by stays                       = refl
        by (sent {o} {s′ = s′} f _)    = on (given o) s′ _ f
        by (held {s′ = s′} f _ _)      = on withheld s′ _ f

    recovered : (es : List Event) (s : Session Q q) → Recovered es s
    recovered es s = record { same-state = Along.search-is (along es s) ; same-charges = Along.charge-is (along es s) ; same-pages = pages-same es s }

    -- The number to go on from is the one on the last page that was sent.
    position-told : (es : List Event) (s : Session Q q) → number-now (after es s) ≡ BR.last-number (number-now s) (pages-sent (see es s))
    position-told []       s = refl
    position-told (e ∷ es) s = by (went e s)
      where
      on : (o : Reply Q) {n m : Nat} (s′ : Session Q _) {hs : List Event} → Step e s o n m s′ hs → number-now (after es s′) ≡ BR.last-number (number-now s) (page-in o (pages-sent (see es s′)))
      on o s′ f = trans (position-told es s′) (trans (cong (λ n → BR.last-number n (pages-sent (see es s′))) (Step.told f)) (sym (trans (cong (BR.last-number (number-now s)) (in-front o _)) (last-++ (number-now s) (page-in o []) _))))
      by : {x : Sent _} → Went e s x → number-now (after-then es x) ≡ BR.last-number (number-now s) (pages-sent (see-then es x))
      by stays                    = refl
      by (sent {o} {s′ = s′} f _) = on (given o) s′ f
      by (held {s′ = s′} f _ _)   = on withheld s′ f

    -- The pages that were sent are those of one search that never stopped, from the number on.
    one-search : (es : List Event) (s : Session Q q) → Sound s → let r = search-of s in
                 Σ (List Request) λ rs → pages-sent (see es s) ≡ read rs (TR.number-of Q r) (W.left-after (TR.first-of Q r) (tree q) (TR.number-of Q r))
    one-search {q} es s@(client T C z from-first first with-room _ confirmed _ with-pages _) p = _ ,
      trans (pages-same es s) (trans (cong (BR.pages-in Q) (see-is (kept es s) (client T C z)))
        (trans (pages-are (D.see-all D.while-able tree first q (kept es s) (client T C z))) (G.one-search D.while-able tree first q (kept es s) (client T C z) (BR.Sound.goes p))))
      where
      see-is : (hs : List Event) (c : Client Answer) → F.see Q {q} hs (c from-first first) ≡ D.see-all D.while-able tree first q hs c
      see-is []       c = refl
      see-is (e ∷ hs) c with D.guarded D.while-able tree first q e c
      ... | o D.charging n leaving c′ = cong ((o , n) ∷_) (see-is hs c′)
      pages-are : (os : List (Seen Answer × Nat)) → BR.pages-in Q os ≡ G.pages-seen D.while-able tree first q os
      pages-are []                                       = refl
      pages-are ((passed (F.answered vs T _) , _) ∷ os)  = cong ((vs , T) ∷_) (pages-are os)
      pages-are ((passed F.there , _) ∷ os)              = pages-are os
      pages-are ((passed (F.suspended _) , _) ∷ os)      = pages-are os
      pages-are ((passed (F.out-of-credit _) , _) ∷ os)  = pages-are os
      pages-are ((passed F.no-such-number , _) ∷ os)     = pages-are os
      pages-are ((declined _ _ , _) ∷ os)                = pages-are os

  ----------------------------------------------------------------------
  -- With enough of everything

  -- The new transitions of an event for Saved.Funded, with its own quota.
  fresh : Event → Funded Q q → Nat
  fresh e@(page _) r = tried (TR.number-of Q r) (seen-in (F.handle Q e r))
  fresh (work _)    r = 0
  fresh (move-to _) r = 0

  all-fresh : List Event → Funded Q q → Nat
  all-fresh []       r = 0
  all-fresh (e ∷ es) r = fresh e r + all-fresh es (TR.next Q (F.handle Q e r))

  -- No text to store on the way is longer than Z. One for a larger number can be shorter, because
  -- of its check number, so the last alone doesn't tell.
  At-most : Nat → List Event → Funded Q q → Set
  At-most Z []       r = length (B.position Q r) ≤ Z
  At-most Z (e ∷ es) r = (length (B.position Q r) ≤ Z) × At-most Z es (TR.next Q (F.handle Q e r))

  as-told : Seen Answer → Shows Answer
  as-told (passed o)     = shown (P.passed o)
  as-told (declined T C) = declined T C

  private
    -- An event whose new work is covered is the same as without an allowance, and is so called.
    covered : (e : Event) (r : Funded Q q) (P : Nat) → fresh e r ≤ P → (F.handle Q (within-pages P e) r ≡ F.handle Q e r) × (named P e (seen-in (F.handle Q e r)) ≡ as-told (seen-in (F.handle Q e r)))
    covered {q} e@(page k) (client T C z from-first first) P p with step tree first q e (client T C z) | step tree first q (within-pages P e) (client T C z) | HR.step-same tree first q P e T C z
    ... | o costing n then c | m | same with same p
    ... | refl , called = refl , cong shown called
    covered {q} e@(work w) (client T C z from-first first) P p with step tree first q e (client T C z) | HR.step-within tree first q 0 e T C z | HR.step-same tree first q 0 e T C z
    ... | o costing n then c | i | same = refl , cong shown (snd (same i))
    covered {q} e@(move-to h) (client T C z from-first first) P p with D.declines D.while-able e (client T C z)
    ... | true  = refl , refl
    ... | false with step tree first q e (client T C z) | HR.step-within tree first q 0 e T C z | HR.step-same tree first q 0 e T C z
    ... | o costing n then c | i | same = refl , cong shown (snd (same i))

    first-of-two : (u m C : Nat) → u + m ≤ C → u ≤ C
    first-of-two u m C p = ≤-trans u (u + m) C (up-to u m) p
    rest-of-two : (u m C : Nat) → u + m ≤ C → m ≤ C - u
    rest-of-two zero    m C       p = p
    rest-of-two (suc u) m (suc C) p = rest-of-two u m C p
    cancel : (u a b : Nat) → u + a ≤ u + b → a ≤ b
    cancel zero    a b p = p
    cancel (suc u) a b p = cancel u a b p

  module _ (frame : Shows Answer → List Symbol) (notice : List Symbol) where
    open Sending Q frame notice

    told-all : List Event → Funded Q q → List Line
    told-all []       r = []
    told-all (e ∷ es) r = let h = F.handle Q e r in (given (as-told (seen-in h)) , (TR.charge Q h , fresh e r)) ∷ told-all es (TR.next Q h)

    all-frames : List Event → Funded Q q → Nat
    all-frames []       r = 0
    all-frames (e ∷ es) r = let h = F.handle Q e r in length (frame (as-told (seen-in h))) + all-frames es (TR.next Q h)

    -- Room for a notice, for the longest text on the way, and for all replies.
    agrees : (Z : Nat) (es : List Event) (s : Session Q q) → let r = search-of s in At-most Z es r → all-fresh es r ≤ allowance-in s → length notice + (Z + all-frames es r) ≤ room-now s
           → (see es s ≡ told-all es r) × (search-of (after frame notice es s) ≡ TR.after Q es r)
    agrees Z []       s a p l = refl , refl
    agrees {q} Z (e ∷ es) s@(r with-room R confirmed k with-pages P) (a , as) p l = by (is-bounded frame notice e s) (if-given (went frame notice e s)) one
      where
      h  = F.handle Q e r
      r′ = TR.next Q h
      o  = seen-in h
      w : Seen Answer → List Symbol
      w o = frame (named P e o)
      cov = covered e r P (first-of-two (fresh e r) (all-fresh es r′) P p)
      u  = length (frame (as-told o))
      u-is : length (w o) ≡ u
      u-is = cong (λ x → length (frame x)) (snd cov)
      made : F.handle Q (within-pages P e) r ≡ h
      made = fst cov
      at : (es : List Event) (r : Funded Q q) → At-most Z es r → length (B.position Q r) ≤ Z
      at []      r a       = a
      at (_ ∷ _) r (a , _) = a
      shuffle : length notice + (Z + (u + all-frames es r′)) ≡ u + (length notice + (Z + all-frames es r′))
      shuffle = trans (cong (length notice +_) (swap Z u (all-frames es r′))) (swap (length notice) u (Z + all-frames es r′))
      room-for-one : length notice + (Z + (length (w o) + 0)) ≤ R
      room-for-one = subst (λ n → length notice + (Z + n) ≤ R) (sym (trans (+-zero (length (w o))) u-is))
        (≤-trans (length notice + (Z + u)) (length notice + (Z + (u + all-frames es r′))) R
          (≤-both (length notice) (length notice) (Z + u) (Z + (u + all-frames es r′)) (≤-refl (length notice)) (≤-both Z Z u (u + all-frames es r′) (≤-refl Z) (up-to u (all-frames es r′)))) l)
      wires : (h : F.Handled Q q) → BR.all-wires Q w notice (CA25T.Opening.see-then Q [] h) ≡ length (w (seen-in h)) + 0
      wires (_ charging _ and _) = refl
      givens-of : (h : F.Handled Q q) → BR.givens Q w notice (CA25T.Opening.see-then Q [] h) ≡ (B.given (seen-in h) , TR.charge Q h) ∷ []
      givens-of (_ charging _ and _) = refl
      -- CA27I's theorem, for this one event.
      one : B.Sending.see-then Q w notice [] (B.Sending.handle Q w notice (within-pages P e) (r with-room R confirmed k)) ≡ (B.given o , TR.charge Q h) ∷ []
      one = trans (fst (BR.agrees Q w notice Z (within-pages P e ∷ []) (r with-room R confirmed k)
                    (a , subst (λ h → length (B.position Q (TR.next Q h)) ≤ Z) (sym made) (at es r′ as))
                    (subst (λ n → length notice + (Z + n) ≤ R) (sym (trans (cong (λ h → BR.all-wires Q w notice (CA25T.Opening.see-then Q [] h)) made) (wires h))) room-for-one)))
              (trans (cong (λ h → BR.givens Q w notice (CA25T.Opening.see-then Q [] h)) made) (givens-of h))
      first-charge : List (B.Reply Q × Nat) → Nat
      first-charge []            = 0
      first-charge ((_ , n) ∷ _) = n
      was-given : List (B.Reply Q × Nat) → Set
      was-given ((B.given _ , _) ∷ _) = ⊤
      was-given _                     = ⊥
      fresh-is : new-of e s ≡ fresh e r
      fresh-is = by-event e refl
        where
        by-event : (e′ : Event) → e ≡ e′ → new-of e′ s ≡ fresh e′ r
        by-event (page _)    i = cong (λ h → tried (TR.number-of Q r) (seen-in h)) (subst (λ e → F.handle Q (within-pages P e) r ≡ F.handle Q e r) i made)
        by-event (work _)    i = refl
        by-event (move-to _) i = refl
      Goal : Sent q → Set
      Goal x = (see-then es x ≡ told-all (e ∷ es) r) × (search-of (after-then frame notice es x) ≡ TR.after Q es r′)
      on : (n : Nat) (s′ : Session Q q) → Step frame notice e s (given (named P e (seen-in (made-of e s)))) n (new-of e s) s′ (within-pages P e ∷ []) → n ≡ TR.charge Q h → Goal (given (named P e (seen-in (made-of e s))) again n new new-of e s then s′)
      on n s′ f i = trans (cong (_∷ see es s′) line) (cong (_ ∷_) (trans (fst rest) (cong (told-all es) search))) , trans (snd rest) (cong (TR.after Q es) search)
        where
        search : search-of s′ ≡ r′
        search = trans (Step.search-is f) (cong (TR.next Q) made)
        line : (given (named P e (seen-in (made-of e s))) , (n , new-of e s)) ≡ (given (as-told o) , (TR.charge Q h , fresh e r))
        line = trans (cong (λ x → given x , (n , new-of e s)) (trans (cong (λ h → named P e (seen-in h)) made) (snd cov))) (trans (cong (λ n → given (as-told o) , (n , new-of e s)) i) (cong (λ m → given (as-told o) , (TR.charge Q h , m)) fresh-is))
        room-then : length (frame (named P e (seen-in (made-of e s)))) + room-now s′ ≡ R
        room-then = Step.room-paid f
        rest = agrees Z es s′ (subst (At-most Z es) (sym search) as)
          (subst (λ r → all-fresh es r ≤ allowance-in s′) (sym search) (subst (all-fresh es r′ ≤_) (sym (trans (Step.allowed f) (cong (P -_) fresh-is))) (rest-of-two (fresh e r) (all-fresh es r′) P p)))
          (subst (λ r → length notice + (Z + all-frames es r) ≤ room-now s′) (sym search)
            (cancel u _ (room-now s′) (subst (u + (length notice + (Z + all-frames es r′)) ≤_) (sym (trans (cong (_+ room-now s′) (sym (trans (cong (λ h → length (w (seen-in h))) made) u-is))) room-then)) (subst (_≤ R) shuffle l))))
      If-given : Sent q → Set
      If-given (shut _)                        = ⊤
      If-given (withheld again _ new _ then _)  = ⊤
      If-given (given o again n new m then s′)  = Step frame notice e s (given o) n m s′ (within-pages P e ∷ [])
      if-given : {x : Sent q} → Went frame notice e s x → If-given x
      if-given stays        = tt
      if-given (sent f _)   = f
      if-given (held _ _ _) = tt
      by : {x : Sent q} {y : B.Sending.Sent Q w notice q} → Alike frame notice P e (r with-room R confirmed k) (seen-in (made-of e s)) (new-of e s) x y → If-given x
         → B.Sending.see-then Q w notice [] y ≡ (B.given o , TR.charge Q h) ∷ [] → Goal x
      by neither    _            i = ⊥-elim (subst was-given (sym i) tt)
      by (held n b) _            i = ⊥-elim (subst was-given (sym i) tt)
      by (sent n b) f            i = on n _ f (cong first-charge i)

  ----------------------------------------------------------------------
  -- From a text

  -- What is opened is Saved.Funded's opening of the same text, with the numbers that were given.
  record Start (C P R : Nat) (q : Query) (h : Keeping) (text : List Symbol) (s : Session Q q) : Set where
    field
      its-start  : FR.Opening Q q h text C (search-of s)
      its-sound  : Sound s
      its-room   : room-now s ≡ R
      its-pages  : allowance-in s ≡ P

  starts : (C P R limit : Nat) (w : First) (q : Query) (h : Keeping) (text : List Symbol) {s : Session Q q} → open-session Q C P R limit w q h text ≡ opened s → Start C P R q h text s
  starts C P R limit w q h text {s} e = by (B.open-bounded Q C R limit w q h text) refl e
    where
    same : {s′ : Session Q q} → opened s′ ≡ opened {Q} s → s′ ≡ s
    same {s′} = cong (λ { (opened s) → s ; (closed _) → s′ })
    by : (o : B.Opened Q q) → B.open-bounded Q C R limit w q h text ≡ o → with-allowance Q P o ≡ opened s → Start C P R q h text s
    by (B.refused _) i ()
    by (B.no-room _) i ()
    by (B.opened b)  i j = subst (Start C P R q h text) (same j) (let good , (room , start) = BR.opened-sound Q C R limit w q h text i in record { its-start = start ; its-sound = good ; its-room = room ; its-pages = refl })

  -- A text is judged by Saved first, and then by its own length.
  judged-first : (C P R limit : Nat) (w : First) (q : Query) (h : Keeping) (text : List Symbol) {why : _} → F.open-funded Q C limit w q h text ≡ F.refused why → open-session Q C P R limit w q h text ≡ closed (refused why)
  judged-first C P R limit w q h text e = cong (with-allowance Q P) (BR.judged-first Q C R limit w q h text e)

  module _ (frame : Shows Answer → List Symbol) (notice : List Symbol) (closing : Closed Q → List Symbol)
           (C P R limit : Nat) (w : First) (q : Query) (h : Keeping) (text : List Symbol) (es : List Event) where
    open Sending Q frame notice
    open Whole Q frame notice closing

    -- Everything that is sent for a text, a refusal of it included.
    all-within : length (all-output R es (open-session Q C P R limit w q h text)) ≤ R
    all-within = by (open-session Q C P R limit w q h text) refl
      where
      by : (o : Opened Q q) → open-session Q C P R limit w q h text ≡ o → length (all-output R es o) ≤ R
      by (closed why) e = fits (R < length (closing why)) refl
        where
        fits : (short : Bool) → (R < length (closing why)) ≡ short → length (if-room short (closing why)) ≤ R
        fits true  i = tt
        fits false i = not-less R (length (closing why)) i
      by (opened s)   e = let module S = Start (starts C P R limit w q h text e) in subst (length (output es s) ≤_) S.its-room (within-room frame notice es s S.its-sound)

    -- Both kinds of work, whatever was sent.
    both-accounts : {s : Session Q q} → open-session Q C P R limit w q h text ≡ opened s
                  → (replayed frame notice (see es s) + TR.credit-of Q (search-of (after frame notice es s)) ≡ C) × (all-tried frame notice (see es s) + allowance-in (after frame notice es s) ≡ P)
    both-accounts {s} e = trans (cong (_+ TR.credit-of Q (search-of (after frame notice es s))) A.same-charges) (trans (cong (λ r → TR.charges Q (kept frame notice es s) (search-of s) + TR.credit-of Q r) A.same-state) (TR.accounts Q S.its-start (kept frame notice es s)))
                        , trans (tried-is frame notice es s) S.its-pages
      where
      module S = Start (starts C P R limit w q h text e)
      module A = Recovered (recovered frame notice es s)

    never-more : {s : Session Q q} → open-session Q C P R limit w q h text ≡ opened s → replayed frame notice (see es s) + all-tried frame notice (see es s) ≤ C + P
    never-more {s} e = let a , b = both-accounts e ; ls = see es s in
      ≤-both (replayed frame notice ls) C (all-tried frame notice ls) P (subst (replayed frame notice ls ≤_) a (up-to (replayed frame notice ls) _)) (subst (all-tried frame notice ls ≤_) b (up-to (all-tried frame notice ls) _))
