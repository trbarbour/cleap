{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28I, what holds of an opening whose pages may be vetoed, for every client of Saved.Opening,
-- query, text, store, both numbers, and every caller with whatever admission functions.
--
--   `attempted-is` all new transitions, those of vetoed pages included, and the allowance left are
--                  the allowance given;
--   `sent-or-lost` they are those of the pages passed on and those of the vetoed ones, and the
--                  number goes on by the first only (`number-is`);
--   `few-vetoes`   at most as many vetoed pages did any work as there was allowance;
--   `resumed`      the search is CA24O's after the admitted events alone (`kept`): the same state,
--                  the same charges, and so the same text to store (`same-text`);
--   `same-pages`, `one-search`   the pages passed on are those of one search on the list that
--                  never stopped, with no gap;
--   `veto-keeps`   one veto leaves the search and its text just as they were;
--   `after-vetoes`, `as-if-none`   after any number of vetoes in a row, what follows is as if they
--                  hadn't been, if what is left covers it;
--   `always`       if all is admitted it is CA26H's opening;
--   `both-accounts`   from a text, both balances add up.
module CA28I.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (Status; cut; exhausted; _≤_; ≤-refl; ≤-suc)
open import Agda.Builtin.Nat using (_-_; _<_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request; _answers-within_)
open import CA11J.RoundsStores using (Keeping)
open import CA19J.Runs using (≤-trans; ≤-both; +-zero; +-suc)
open import CA20J.Checkpoint using (all-of-it)
open import CA21A.Counting using (reply-in; more-counted-in; ReplyIn)
open import CA21B.Exact using (read)
open import CA21D.Checking using (smaller)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (Event; work; page; move-to; Client; client; Standing; replaying; ready; Shown; answered; there; suspended; out-of-credit; no-such-number; Step; _costing_then_; step; turned; begun) renaming (refused to is-refused)
open import CA23D.Within as W using (client-of; cost-of; shown-of; left-after)
open import CA24O.Opening as O using (Funded; _from-first_)
import CA24O.Right as F
import CA26H.Paged as H
open H using (Paged; _with-pages_; within-pages; gone)
import CA26H.Right as HR
open import Saved.Opening using (Queries)
open import CA28I.Veto

private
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

-- The answers, number and status of a page, whatever it is called.
plain : {A : Set} → H.Seen A → Shown A
plain (H.passed o)          = o
plain (H.out-of-pages vs T) = answered vs T cut

private
  plain-is : {A : Set} (short : Bool) (k : Nat) (o : Shown A) → plain (H.judged short k o) ≡ o
  plain-is {A} short k (answered vs T st) = by short (length vs < k) st
    where
    by : (a b : Bool) (st : Status) → plain (H.stopped {A} a b vs T st) ≡ answered vs T st
    by true  true  cut       = refl
    by true  true  exhausted = refl
    by true  false st        = refl
    by false b     st        = refl
  plain-is short k there             = refl
  plain-is short k (suspended _)     = refl
  plain-is short k (out-of-credit _) = refl
  plain-is short k no-such-number    = refl

module _ (Q : Queries) where
  open Queries Q

  private variable
    q : Query

  sight : Handled Q q → Said Answer
  sight (o again _ new _ then _) = o

  cost-in made-in : Handled Q q → Nat
  cost-in (_ again n new _ then _) = n
  made-in (_ again _ new m then _) = m

  next : Handled Q q → Paged Q q
  next (_ again _ new _ then r) = r

  -- Is an event passed on? Work and moves always are.
  admits : Admission Answer → Event → H.Seen Answer → Bool
  admits admit (page _)    o = admit o
  admits admit (work _)    o = true
  admits admit (move-to _) o = true

  -- What CA26H makes of the event.
  tries : Event → Paged Q q → H.Handled Q q
  tries = H.handle Q

  private
    chosen : Bool → Paged Q q → H.Handled Q q → Handled Q q
    chosen true  r                 h = untried Q h
    chosen false (old with-pages P) h = vetoed again HR.again Q h new HR.new Q h then (old with-pages (P - HR.new Q h))

    passes : (admit : Admission Answer) → Event → Paged Q q → Bool
    passes admit e r = admits admit e (HR.sight Q (tries e r))

    is-chosen : (admit : Admission Answer) (e : Event) (r : Paged Q q) → handle Q admit e r ≡ chosen (passes admit e r) r (tries e r)
    is-chosen admit e@(work _)    r                    = refl
    is-chosen admit e@(move-to _) r                    = refl
    is-chosen admit e@(page _)    r@(old with-pages P) = by (tries e r)
      where
      by : (h : H.Handled Q _) → tried Q admit old P h ≡ chosen (admit (HR.sight Q h)) r h
      by (o H.replaying n adding m and r′) with admit o
      ... | true  = refl
      ... | false = refl

    -- One step of CA23D's client, with the quota cut down.
    inner : Event → Paged Q q → Step Answer
    inner {q} e (c from-first first with-pages P) = step tree first q (within-pages P e) c

    record Facts (e : Event) (r : Paged Q q) (h : H.Handled Q q) (m : Step Answer) (f : Funded Q q) : Set where
      field
        cost   : HR.again Q h ≡ cost-of m
        gets   : HR.next Q h ≡ (f with-pages (HR.allowance-in Q r - HR.new Q h))
        shown  : plain (HR.sight Q h) ≡ shown-of m
        within : HR.new Q h ≤ HR.allowance-in Q r
        moves  : HR.number-now Q (HR.next Q h) ≡ HR.number-now Q r + HR.new Q h

    facts : (e : Event) {T C : Nat} {z : Standing Answer} {first P : Nat} → let r = client T C z from-first first with-pages P in
            Facts {q} e r (tries e r) (inner e r) (client-of (inner e r) from-first first)
    facts {q} e {T} {C} {z} {first} {P} with step tree first q (within-pages P e) (client T C z) | HR.step-within tree first q P e T C z | HR.step-number tree first q (within-pages P e) T C z
    ... | o costing n then client T′ _ _ | p | i = record { cost = refl ; gets = refl ; shown = plain-is (H.clipped P e) (H.wanted-by e) o ; within = p ; moves = i }

    -- A page replays nothing.
    page-free : (r : Request) (T C : Nat) (z : Standing Answer) (first : Nat) → cost-of (step tree first q (page r) (client T C z)) ≡ 0
    page-free r T C (replaying _ _ _) first = refl
    page-free r T C is-refused        first = refl
    page-free {q} r T C (ready h x)   first = by (more-counted-in h r x)
      where
      by : (m : ReplyIn h Answer) → cost-of (turned h T C m) ≡ 0
      by (reply-in _ _ _) = refl

    -- Only pages are vetoed, and so nothing is replayed in vain.
    vetoed-free : (admit : Admission Answer) (e : Event) (r : Paged Q q) → passes admit e r ≡ false → HR.again Q (tries e r) ≡ 0
    vetoed-free {q} admit e@(page (k answers-within n)) r@(client T C z from-first first with-pages P) i = trans (Facts.cost (facts {q} e {T} {C} {z} {first} {P})) (page-free {q} (k answers-within smaller n P) T C z first)

  ----------------------------------------------------------------------
  -- One veto

  veto-keeps : (admit : Admission Answer) (e : Event) (r : Paged Q q) → sight (handle Q admit e r) ≡ vetoed
             → (HR.funded-in Q (next (handle Q admit e r)) ≡ HR.funded-in Q r) × ((H.text-of Q (next (handle Q admit e r)) ≡ H.text-of Q r) × (cost-in (handle Q admit e r) ≡ 0))
  veto-keeps {q} admit e r@(old with-pages P) i = subst Result (sym (is-chosen admit e r)) (by (passes admit e r) refl (trans (cong sight (sym (is-chosen admit e r))) i))
    where
    Result : Handled Q q → Set
    Result s = (HR.funded-in Q (next s) ≡ old) × ((H.text-of Q (next s) ≡ O.text-of Q old) × (cost-in s ≡ 0))
    no-veto : (h : H.Handled Q q) → sight (untried Q h) ≡ vetoed → ⊥
    no-veto (_ H.replaying _ adding _ and _) ()
    by : (b : Bool) → passes admit e r ≡ b → sight (chosen b r (tries e r)) ≡ vetoed → Result (chosen b r (tries e r))
    by true  j i = ⊥-elim (no-veto (tries e r) i)
    by false j i = refl , (refl , vetoed-free admit e r j)

  ----------------------------------------------------------------------
  -- All that a caller does

  final : Caller Q → Paged Q q → Paged Q q
  final done            r = r
  final (ask e admit k) r = let s = handle Q admit e r in final (k (sight s)) (next s)

  add : Bool → Event → List Event → List Event
  add true  e es = e ∷ es
  add false e es = es

  -- The events that were passed on, with each quota cut down to what was left then.
  kept : Caller Q → Paged Q q → List Event
  kept done            r = []
  kept (ask e admit k) r = let s = handle Q admit e r in add (passes admit e r) (within-pages (HR.allowance-in Q r) e) (kept (k (sight s)) (next s))

  -- Sums of what is printed. The new transitions are those of pages that were passed on or not.
  replays attempted sent lost : List (Line Q) → Nat
  replays   []                          = 0
  replays   ((_ , (n , _)) ∷ ls)        = n + replays ls
  attempted []                          = 0
  attempted ((_ , (_ , m)) ∷ ls)        = m + attempted ls
  sent      []                          = 0
  sent      ((passed _ , (_ , m)) ∷ ls) = m + sent ls
  sent      ((vetoed , _) ∷ ls)         = sent ls
  lost      []                          = 0
  lost      ((passed _ , _) ∷ ls)       = lost ls
  lost      ((vetoed , (_ , m)) ∷ ls)   = m + lost ls

  -- The vetoed pages that made any new transition.
  costly-vetoes : List (Line Q) → Nat
  costly-vetoes []                              = 0
  costly-vetoes ((vetoed , (_ , suc _)) ∷ ls)   = suc (costly-vetoes ls)
  costly-vetoes ((vetoed , (_ , zero)) ∷ ls)    = costly-vetoes ls
  costly-vetoes ((passed _ , _) ∷ ls)           = costly-vetoes ls

  private
    see-is : (k : Said Answer → Caller Q) (s : Handled Q q) → see-then Q k s ≡ (sight s , (cost-in s , made-in s)) ∷ see Q (k (sight s)) (next s)
    see-is k (_ again _ new _ then _) = refl

  sent-or-lost : (ls : List (Line Q)) → attempted ls ≡ sent ls + lost ls
  sent-or-lost []                          = refl
  sent-or-lost ((passed _ , (_ , m)) ∷ ls) = trans (cong (m +_) (sent-or-lost ls)) (sym (assoc m (sent ls) (lost ls)))
  sent-or-lost ((vetoed , (_ , m)) ∷ ls)   = trans (cong (m +_) (sent-or-lost ls)) (swap m (sent ls) (lost ls))

  private
    costly : (ls : List (Line Q)) → costly-vetoes ls ≤ lost ls
    costly []                              = tt
    costly ((vetoed , (_ , suc m)) ∷ ls)   = ≤-trans (costly-vetoes ls) (lost ls) (m + lost ls) (costly ls) (up m (lost ls))
      where
      up : (n a : Nat) → a ≤ n + a
      up zero    a = ≤-refl a
      up (suc n) a = ≤-suc a (n + a) (up n a)
    costly ((vetoed , (_ , zero)) ∷ ls)    = costly ls
    costly ((passed _ , _) ∷ ls)           = costly ls

    step-spent : (admit : Admission Answer) (e : Event) (r : Paged Q q) → let s = handle Q admit e r in made-in s + HR.allowance-in Q (next s) ≡ HR.allowance-in Q r
    step-spent {q} admit e r@(client T C z from-first first with-pages P) = subst (λ s → made-in s + HR.allowance-in Q (next s) ≡ P) (sym (is-chosen admit e r)) (by (passes admit e r) (tries e r) (cong (HR.allowance-in Q) (Facts.gets f)) (Facts.within f))
      where
      f = facts {q} e {T} {C} {z} {first} {P}
      by : (b : Bool) (h : H.Handled Q q) → HR.allowance-in Q (HR.next Q h) ≡ P - HR.new Q h → HR.new Q h ≤ P → made-in (chosen b r h) + HR.allowance-in Q (next (chosen b r h)) ≡ P
      by true  (_ H.replaying _ adding m and r′) i p = trans (cong (m +_) i) (and-rest m P p)
      by false h                                 i p = and-rest (HR.new Q h) P p

  attempted-is : (k : Caller Q) (r : Paged Q q) → attempted (see Q k r) + HR.allowance-in Q (final k r) ≡ HR.allowance-in Q r
  attempted-is done            r = refl
  attempted-is (ask e admit k) r = let s = handle Q admit e r in
    trans (cong (λ ls → attempted ls + HR.allowance-in Q (final (k (sight s)) (next s))) (see-is k s))
      (trans (assoc (made-in s) _ _) (trans (cong (made-in s +_) (attempted-is (k (sight s)) (next s))) (step-spent admit e r)))

  few-vetoes : (k : Caller Q) (r : Paged Q q) → costly-vetoes (see Q k r) ≤ HR.allowance-in Q r
  few-vetoes k r = ≤-trans (costly-vetoes ls) (lost ls) (HR.allowance-in Q r) (costly ls) (≤-trans (lost ls) (attempted ls) (HR.allowance-in Q r)
    (subst (lost ls ≤_) (sym (sent-or-lost ls)) (up-from (sent ls) (lost ls))) (subst (attempted ls ≤_) (attempted-is k r) (up-to (attempted ls) (HR.allowance-in Q (final k r)))))
    where
    ls = see Q k r
    up-from : (n a : Nat) → a ≤ n + a
    up-from zero    a = ≤-refl a
    up-from (suc n) a = ≤-suc a (n + a) (up-from n a)

  number-is : (k : Caller Q) (r : Paged Q q) → HR.number-now Q (final k r) ≡ HR.number-now Q r + sent (see Q k r)
  number-is done            r = sym (+-zero (HR.number-now Q r))
  number-is {q} (ask e admit k) r@(client T C z from-first first with-pages P) =
    trans (number-is (k (sight s)) (next s)) (trans (cong (λ s → HR.number-now Q (next s) + sent (see Q (k (sight s)) (next s))) (is-chosen admit e r))
      (trans (by (passes admit e r) (tries e r) (Facts.moves f)) (trans (cong (λ s → T + sent ((sight s , (cost-in s , made-in s)) ∷ see Q (k (sight s)) (next s))) (sym (is-chosen admit e r))) (cong (λ ls → T + sent ls) (sym (see-is k s))))))
    where
    s = handle Q admit e r
    f = facts {q} e {T} {C} {z} {first} {P}
    by : (b : Bool) (h : H.Handled Q q) → HR.number-now Q (HR.next Q h) ≡ T + HR.new Q h
       → let s = chosen b r h in HR.number-now Q (next s) + sent (see Q (k (sight s)) (next s)) ≡ T + sent ((sight s , (cost-in s , made-in s)) ∷ see Q (k (sight s)) (next s))
    by true  (o H.replaying _ adding m and r′) i = trans (cong (_+ sent (see Q (k (passed o)) r′)) i) (assoc T m (sent (see Q (k (passed o)) r′)))
    by false h                                 i = refl

  ----------------------------------------------------------------------
  -- The search after the admitted events alone

  client-in : Funded Q q → Client Answer
  client-in (c from-first _) = c

  -- The pages that were passed on, each with its number.
  page-of : Shown Answer → List (List Answer × Nat) → List (List Answer × Nat)
  page-of (answered vs T _) ps = (vs , T) ∷ ps
  page-of there             ps = ps
  page-of (suspended _)     ps = ps
  page-of (out-of-credit _) ps = ps
  page-of no-such-number    ps = ps

  pages-in : List (Line Q) → List (List Answer × Nat)
  pages-in []                    = []
  pages-in ((passed o , _) ∷ ls) = page-of (plain o) (pages-in ls)
  pages-in ((vetoed , _) ∷ ls)   = pages-in ls

  record Resumed (k : Caller Q) (r : Paged Q q) : Set where
    field
      same-state   : HR.funded-in Q (final k r) ≡ F.after Q (kept k r) (HR.funded-in Q r)
      same-charges : replays (see Q k r) ≡ F.charges Q (kept k r) (HR.funded-in Q r)
      same-pages   : pages-in (see Q k r) ≡ F.pages Q (kept k r) (HR.funded-in Q r)

  private
    page-is : (first : Nat) (q : Query) (o : Shown Answer) (ps : List (List Answer × Nat)) → page-of o ps ≡ W.answered-of tree first q o ps
    page-is first q (answered _ _ _)  ps = refl
    page-is first q there             ps = refl
    page-is first q (suspended _)     ps = refl
    page-is first q (out-of-credit _) ps = refl
    page-is first q no-such-number    ps = refl

  resumed : (k : Caller Q) (r : Paged Q q) → Resumed k r
  resumed done            (_ from-first _ with-pages _) = record { same-state = refl ; same-charges = refl ; same-pages = refl }
  resumed {q} (ask e admit k) r@(c@(client T C z) from-first first with-pages P) = by (passes admit e r) refl
    where
    h = tries e r
    f = facts {q} e {T} {C} {z} {first} {P}
    Result : Bool → Handled Q q → Set
    Result b s = let es = kept (k (sight s)) (next s) ; events = add b (within-pages P e) es ; ls = (sight s , (cost-in s , made-in s)) ∷ see Q (k (sight s)) (next s) in
      (HR.funded-in Q (final (k (sight s)) (next s)) ≡ F.after Q events (c from-first first))
      × ((replays ls ≡ F.charges Q events (c from-first first)) × (pages-in ls ≡ F.pages Q events (c from-first first)))
    went : (h : H.Handled Q q) → Facts e r h (inner e r) (client-of (inner e r) from-first first) → Result true (untried Q h)
    went (o H.replaying n adding m and r′) f with Facts.gets f
    ... | refl = let i = resumed (k (passed o)) r′ in
      Resumed.same-state i
      , (trans (cong (_+ replays (see Q (k (passed o)) r′)) (Facts.cost f)) (cong (cost-of (inner e r) +_) (Resumed.same-charges i))
      , trans (cong (λ s → page-of s (pages-in (see Q (k (passed o)) r′))) (Facts.shown f)) (trans (page-is first q (shown-of (inner e r)) (pages-in (see Q (k (passed o)) r′))) (cong (W.answered-of tree first q (shown-of (inner e r))) (Resumed.same-pages i))))
    stayed : passes admit e r ≡ false → Result false (chosen false r h)
    stayed j = let i = resumed (k vetoed) (c from-first first with-pages (P - HR.new Q h)) in
      Resumed.same-state i , (trans (cong (_+ replays (see Q (k vetoed) (c from-first first with-pages (P - HR.new Q h)))) (vetoed-free admit e r j)) (Resumed.same-charges i) , Resumed.same-pages i)
    by : (b : Bool) → passes admit e r ≡ b → Resumed (ask e admit k) r
    by b j = record { same-state = fst every ; same-charges = trans (cong replays (see-is k (handle Q admit e r))) (fst (snd every)) ; same-pages = trans (cong pages-in (see-is k (handle Q admit e r))) (snd (snd every)) }
      where
      chosen-one : (b : Bool) → passes admit e r ≡ b → Result b (chosen b r h)
      chosen-one true  j = went h f
      chosen-one false j = stayed j
      every : Result (passes admit e r) (handle Q admit e r)
      every = subst (Result (passes admit e r)) (sym (is-chosen admit e r)) (chosen-one (passes admit e r) refl)

  same-text : (k : Caller Q) (r : Paged Q q) → H.text-of Q (final k r) ≡ O.text-of Q (F.after Q (kept k r) (HR.funded-in Q r))
  same-text k r = trans (text-is (final k r)) (cong (O.text-of Q) (Resumed.same-state (resumed k r)))
    where
    text-is : (r : Paged Q q) → H.text-of Q r ≡ O.text-of Q (HR.funded-in Q r)
    text-is (_ with-pages _) = refl

  ----------------------------------------------------------------------
  -- Vetoes in a row

  Pages : List Event → Set
  Pages []                = ⊤
  Pages (page _ ∷ es)     = Pages es
  Pages (work _ ∷ es)     = ⊥
  Pages (move-to _ ∷ es)  = ⊥

  after-vetoes : (es : List Event) (r : Paged Q q) → Pages es → final (asks Q none es) r ≡ (HR.funded-in Q r with-pages HR.allowance-in Q (final (asks Q none es) r))
  after-vetoes []            (_ with-pages _)      p = refl
  after-vetoes (page x ∷ es) r@(old with-pages P) p = by (tries (page x) r)
    where
    by : (h : H.Handled Q _) → let r′ = final (asks Q none es) (next (tried Q none old P h)) in r′ ≡ (old with-pages HR.allowance-in Q r′)
    by (_ H.replaying _ adding m and _) = after-vetoes es (old with-pages (P - m)) p

  -- What is asked after them is answered as if there had been no veto and no limit, if what is
  -- left covers it.
  as-if-none : (vs es : List Event) (r : Paged Q q) → Pages vs → let r′ = final (asks Q none vs) r in HR.new-work Q es (HR.funded-in Q r) ≤ HR.allowance-in Q r′
             → H.see Q es r′ ≡ HR.unlimited Q es (HR.funded-in Q r)
  as-if-none vs es r p c = trans (cong (H.see Q es) (after-vetoes vs r p)) (HR.Agrees.seen-as (HR.agrees Q es (HR.funded-in Q r) (HR.allowance-in Q (final (asks Q none vs) r)) c))

  ----------------------------------------------------------------------
  -- Without a veto

  as-passed : H.Line Q → Line Q
  as-passed (o , (n , m)) = passed o , (n , m)

  always : (es : List Event) (r : Paged Q q) → see Q (asks Q all es) r ≡ HR.mapped as-passed (H.see Q es r)
  always []       r = refl
  always (e ∷ es) r = trans (cong (see-then Q (λ _ → asks Q all es)) (trans (is-chosen all e r) (cong (λ b → chosen b r (tries e r)) (yes e (HR.sight Q (tries e r)))))) (by (tries e r))
    where
    yes : (e : Event) (o : H.Seen Answer) → admits all e o ≡ true
    yes (page _)    o = refl
    yes (work _)    o = refl
    yes (move-to _) o = refl
    by : (h : H.Handled Q _) → see-then Q (λ _ → asks Q all es) (untried Q h) ≡ HR.mapped as-passed (H.see-then Q es h)
    by (o H.replaying n adding m and r′) = cong ((passed o , (n , m)) ∷_) (always es r′)

  ----------------------------------------------------------------------
  -- From a text

  module _ {q : Query} {h : Keeping} {text : List Symbol} {C : Nat} {r : Funded Q q} (o : F.Opening Q q h text C r) (P : Nat) (k : Caller Q) where
    open F.Opening o using (first; number; its-start)

    private
      start = r with-pages P
      hs = kept k start
      module Same = Resumed (resumed k start)

    both-accounts : (replays (see Q k start) + HR.credit-in Q (final k start) ≡ C) × (attempted (see Q k start) + HR.allowance-in Q (final k start) ≡ P)
    both-accounts = trans (cong (_+ HR.credit-in Q (final k start)) Same.same-charges) (trans (cong (F.charges Q hs r +_) (trans (credit-is (final k start)) (cong (F.credit Q) Same.same-state))) (F.accounts Q o hs)) , attempted-is k start
      where
      credit-is : (r : Paged Q q) → HR.credit-in Q r ≡ F.credit Q (HR.funded-in Q r)
      credit-is (_ with-pages _) = refl

    -- No more transitions of either kind than both numbers, however often the caller vetoes.
    never-more : replays (see Q k start) + attempted (see Q k start) ≤ C + P
    never-more = let a , b = both-accounts ; ls = see Q k start in
      ≤-both (replays ls) C (attempted ls) P (subst (replays ls ≤_) a (up-to (replays ls) _)) (subst (attempted ls ≤_) b (up-to (attempted ls) _))

    -- The pages passed on are those of one search that made `number` transitions and never
    -- stopped, asked only for these. So the vetoed ones leave no gap, and no answer comes twice.
    one-search : let c = client-in r in pages-in (see Q k start) ≡ read (W.served tree first q hs c) (W.number-of c) (left-after first (tree q) (W.number-of c))
    one-search = trans Same.same-pages (by r its-start)
      where
      by : (r : Funded Q q) → r ≡ (begun tree first q h number C from-first first)
         → F.pages Q hs r ≡ read (W.served tree first q hs (client-in r)) (W.number-of (client-in r)) (left-after first (tree q) (W.number-of (client-in r)))
      by _ refl = W.one-search tree first q hs (begun tree first q h number C) (W.good-begun tree first q h number C)
