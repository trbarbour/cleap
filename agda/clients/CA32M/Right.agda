{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32M, what holds of a search that goes on at a second desk, for every client of Saved.Opening,
-- all limits, both ways without credit, every store, and every way of writing.
--
--   `frame-at-end`   the last frames of a desk have the text of every open search that has its number;
--   `after-decline`  so also if its page was declined, and the caller has no more commands;
--   `goes-on`        with that text, and enough of all six numbers, the second desk says that it is opened,
--                    that it is at T, and then just the pages of `suffix`. All charges are given, too;
--   `never-stopped`  `suffix` is what the search that never stopped says after the pages before;
--   `one-short`      with less credit than T, T and the credit are said, and nothing else is done;
--   `declined-again` with T, but with less than T left after the replay, a desk that declines pages
--                    declines the first one again;
--   `in-vain`        and however often it is asked, no page comes;
--   `other-query`    a text is never opened for another query, whatever the room is;
--   `accounts`       all desks together, those that failed included, replay, make, read, send and take no
--                    more than all their budgets.
module CA32M.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_; ≤-refl)
open import Agda.Builtin.Nat using (_-_; _<_; _==_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request; _answers-within_; Session; more)
open import CA11J.RoundsStores using (SessionIn) renaming (Keeping to Store)
open import CA19J.Runs using (≤-trans; ≤-both; +-zero; used-by; spent; spent-within; quotas)
open import CA20J.Checkpoint using (all-of-it)
open import CA21D.Checking using (smaller)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (Standing; client; ready; replaying; work; page; move-to; there) renaming (refused to is-refused)
open import CA23D.Within as W using (At)
open import CA24A.Declining as G using ()
open import CA25I.Desk using (Held; held; Command; open-text; tell; count)
import CA26Q.Desk as D
import CA26Q.Right as R
open D using (reserving)
open import CA27Q.Shared as S using (seen_replaying_adding_reading_leaving_; _with-pages_)
import CA27Q.Right as SR
import CA29K.Right as KR
open import CA29K.Room as Room using (Shows; passed; withheld; Line; Caller; done; ask; table-of; _with-room_; larger; charged)
open import CA30M.Returning as M using (When-short; keep-it; refuse-it; module Returning)
import CA30S.Joined as J
import CA30S.Right as JR
import CA31M.Right as AR
open import CA31M.Adding using (module Adding)
open import Saved.Header using (Owner; Admitted; as-stored; admitted; admit; save; within) renaming (refused to is-not)
open import Saved.HeaderRight using (only-own; one-text)
open import Saved.Opening using (Queries; owner-of)
open import CA32M.Moving
open import CA32M.Steps
open Numbers

module _ (Q : Queries) (σ : When-short) (wire : S.Seen Q → List Symbol) (notice full : List Symbol) where
  open Queries Q
  open Returning Q σ wire notice full
  open Room.Sending Q wire notice full using (as-lines; settle)
  private
    module Inner = S.Serving Q reserving
    module Now   = Adding Q σ wire notice full

  -- All that is said by the desk of CA31M is said by CA30M's, which scans.
  as-scanned : (m C P R I S : Nat) (k : Caller Q) → Now.all-lines m k (Now.start C P R I S) ≡ all-lines m k (start C P R I S)
  as-scanned m C P R I S k = trans (AR.same-lines Q σ wire notice full m C P R I S k) (JR.same-lines Q σ wire notice full m C P R I S k)

  ----------------------------------------------------------------------
  -- The last frames

  private
    in-just : {A : Set} {x y : A} → just x ≡ just y → x ≡ y
    in-just {A} {x} = cong by
      where
      by : Maybe A → A
      by (just y) = y
      by nothing  = x

    absurd : {A B : Set} {x : A} → nothing ≡ just x → B
    absurd {A} {B} e = ⊥-elim (subst by e tt)
      where
      by : Maybe A → Set
      by nothing  = ⊤
      by (just _) = ⊥

    text-in : Held Q → List Symbol
    text-in (held q first T _) = save (owner-of Q q) first T

    Has-it : Held Q → Set
    Has-it (held q first T _) = T ≤ all-of-it first (tree q)

    no-less : (a b : Nat) → suc a ≤ b → b ≤ a → ⊥
    no-less zero    (suc b) p ()
    no-less (suc a) (suc b) p q = no-less a b p q

    frame-in : (n : Nat) {hs : D.Table Q} {ls : List (S.Line Q)} (y : Held Q) → SR.Each Q hs ls → D.at Q n hs ≡ just y → Has-it y → frame-of Q n (as-lines ls) ≡ just (text-in y)
    frame-in n y SR.[] i v = absurd i
    frame-in n y (SR.each {n = m} (SR.has-text p) _ e) i v with m == n
    ... | true  = cong (λ y → just (text-in y)) (in-just i)
    ... | false = frame-in n y e i v
    frame-in n y (SR.each {n = m} {T = T} (SR.is-wrong p) _ e) i v with m == n
    ... | true  = ⊥-elim (no-less _ T p (subst Has-it (sym (in-just i)) v))
    ... | false = frame-in n y e i v

  frame-at-end : {why : Shows Q} → KR.Ends Q wire notice full why → (n : Nat) (d : S.Desk Q) → SR.AllRight Q d → {q : Query} {first T : Nat} {z : Standing Answer} → D.at Q n (table-of Q d) ≡ just (held q first T z) → T ≤ all-of-it first (tree q)
               → frame-of Q n (closing why d) ≡ just (save (owner-of Q q) first T)
  frame-at-end KR.by-commands n (D.desk C _ _ _ hs with-pages _) f i v = frame-in n _ (SR.at-cap Q C hs f) i v
  frame-at-end KR.by-room     n (D.desk C _ _ _ hs with-pages _) f i v = frame-in n _ (SR.at-cap Q C hs f) i v

  -- It goes on asking, whatever is said.
  data Asks : Caller Q → Set where
    asks : {c : Command Q} {k : Shows Q → Caller Q} → Asks (ask c k)

  private
    way-short : (n : Nat) (C P I S N T : Nat) (hs : D.Table Q) {q : Query} {first : Nat} {h : Store} {x : SessionIn h Answer} → D.at Q n hs ≡ just (held q first T (ready h x)) → suc C ≤ T
              → way-back n (D.desk C I S N hs with-pages P) ≡ M.not-paid T C
    way-short n C P I S N T hs i p rewrite i | below C T p = refl

  private
    declines-it : (σ′ : When-short) → σ′ ≡ refuse-it → (T C n : Nat) (r : Request) (d : S.Desk Q) (R : Nat)
                → page-with (M.not-paid T C) σ′ n r d R ≡ taken (just d) R (declined T C d)
    declines-it refuse-it _ T C n r d R = refl
    declines-it keep-it   j T C n r d R = ⊥-elim (subst Kept j tt)
      where
      Kept : When-short → Set
      Kept keep-it   = ⊤
      Kept refuse-it = ⊥

    none-at-end : (C : Nat) (hs : D.Table Q) → a-page Q (as-lines (S.Serving.at-the-cap Q reserving C hs)) ≡ false
    none-at-end C []                            = refl
    none-at-end C ((n , held q first T z) ∷ hs) = by (S.Serving.settled Q reserving q first T C z)
      where
      by : (g : G.Guarded Answer) → a-page Q (as-lines (S.Serving.then-on Q reserving n q first hs g)) ≡ false
      by (_ G.charging _ leaving client _ C (ready _ _))       = none-at-end C hs
      by (_ G.charging _ leaving client _ C is-refused)        = none-at-end C hs
      by (_ G.charging _ leaving client _ C (replaying _ _ _)) = none-at-end C hs

  -- Too little is free for the page, and it was the last command. Whatever fits into the room, the desk
  -- ends with the text at T.
  after-decline : σ ≡ refuse-it → (n : Nat) (r : Request) (k : Shows Q → Caller Q) → ((o : Shows Q) → Asks (k o)) → (d : D.Desk Q) (P R : Nat) → R.AllRight Q (R.open-in Q d)
                → {q : Query} {first T : Nat} {h : Store} {x : SessionIn h Answer} → D.at Q n (R.open-in Q d) ≡ just (held q first T (ready h x)) → suc (R.free-in Q d) ≤ T
                → frame-of Q n (serve 1 (ask (tell n (page r)) k) (d with-pages P with-room R)) ≡ just (save (owner-of Q q) first T)
  after-decline refl n r k a d₀@(D.desk C I S N hs) P R f {q} {first} {T} {h} {x} i p = by (R < length notice + owed hs)
    where
    d = d₀ with-pages P
    v : T ≤ all-of-it first (tree q)
    v = W.within-all first (tree q) (found hs f i)
      where
      found : (hs : D.Table Q) → R.AllRight Q hs → D.at Q n hs ≡ just (held q first T (ready h x)) → R.Right Q (held q first T (ready h x))
      found []             f       i = absurd i
      found ((m , y) ∷ hs) (g , f) i with m == n
      ... | true  = subst (R.Right Q) (in-just i) g
      ... | false = found hs f i
    still : (o : Shows Q) (I′ P′ R′ : Nat) → frame-of Q n (serve 0 (k o) (D.desk C I′ S N hs with-pages P′ with-room R′)) ≡ just (save (owner-of Q q) first T)
    still o I′ P′ R′ with k o | a o
    ... | _ | asks = frame-at-end KR.by-commands n (D.desk C I′ S N hs with-pages P′) f i v
    wanted = just (save (owner-of Q q) first T)
    by : (b : Bool) → frame-of Q n (serve-then 0 k (unless′ b (tell n (page r)) d R)) ≡ wanted
    by true  = frame-at-end KR.by-room n d f i v
    by false rewrite way-short n C P I S N T hs i p = said (R < length (wire (S.passed (D.told (G.declined T C)))) + owed hs)
      where
      said : (b : Bool) → frame-of Q n (serve-then 0 k (settle b (just d) R (declined T C d))) ≡ wanted
      said true  = still withheld I P (R - length notice)
      said false = still (passed (S.passed (D.told (G.declined T C)))) I P (R - length (wire (S.passed (D.told (G.declined T C)))))

  ----------------------------------------------------------------------
  -- The pages

  module _ (q : Query) (first : Nat) where
    private t = tree q

    free : Shows Q → Line Q
    free o = o , (0 , (0 , 0))

    -- What all these pages say, with their new transitions, of a search that is at T with y left.
    suffix : List Request → Nat → Session Answer → List (Line Q)
    suffix []       T y = []
    suffix (r ∷ rs) T y = (passed (saying Q q first r T y) , (0 , (used-by r y , 0))) ∷ suffix rs (T + used-by r y) (snd (more r y))

    -- The room for them, with the last frame that is owed all the time.
    owes : Nat → Nat
    owes T = owed ((0 , held q first T is-refused) ∷ [])

    room-for : List Request → Nat → Session Answer → Nat
    room-for []       T y = owes T
    room-for (r ∷ rs) T y = larger (length notice + owes T) (length (wire (saying Q q first r T y)) + room-for rs (T + used-by r y) (snd (more r y)))

    -- The largest number at which a page begins. So much has to be free, if the old search isn't kept.
    reserve : List Request → Nat → Session Answer → Nat
    reserve []       T y = 0
    reserve (r ∷ rs) T y = larger T (reserve rs (T + used-by r y) (snd (more r y)))

    Covers : When-short → (free reserve : Nat) → Set
    Covers keep-it   C n = ⊤
    Covers refuse-it C n = n ≤ C

    private
      kept : S.Served Q → (room : Nat) → Served
      kept (seen o replaying n adding a reading i leaving d) R = passed o again n new a reading i then (d with-room (R - length (wire o)))

      Fits : S.Served Q → (room : Nat) → Set
      Fits (seen o replaying _ adding _ reading _ leaving d) R = length (wire o) + owed (table-of Q d) ≤ R

      taken-is : (old : Maybe (S.Desk Q)) (R : Nat) (s : S.Served Q) → Fits s R → taken old R s ≡ kept s R
      taken-is old R (seen o replaying _ adding _ reading _ leaving d) p rewrite not-below R (length (wire o) + owed (table-of Q d)) p = refl

      covers-both : (σ : When-short) (C a b : Nat) → Covers σ C (larger a b) → Covers σ C a × Covers σ C b
      covers-both keep-it   C a b p = tt , tt
      covers-both refuse-it C a b p = larger-both a b C p

      paged : (σ′ : When-short) → σ ≡ σ′ → (r : Request) (C P I S T R : Nat) (h : Store) (x : SessionIn h Answer) → Covers σ′ C T → let d = alone Q q first C P I S T h x ; s = Inner.serve-one (tell 0 (page r)) d in
              length notice + owes T ≤ R → Fits s R → serve-one (tell 0 (page r)) (d with-room R) ≡ kept s R
      paged σ′ refl r C P I S T R h x c p f rewrite not-below R (length notice + owes T) p with C < T in e
      ... | false = to-there (Inner.serve-one (tell 0 (move-to h)) d)
        where
        d = alone Q q first C P I S T h x
        to-there : (m : S.Served Q) → M.Returning.page-with Q σ wire notice full (set-aside m) σ 0 r d R ≡ kept (Inner.serve-one (tell 0 (page r)) d) R
        to-there (seen _ replaying _ adding _ reading _ leaving (D.desk _ _ _ _ _ with-pages _)) = taken-is _ R (Inner.serve-one (tell 0 (page r)) d) f
      ... | true = unpaid σ refl
        where
        d = alone Q q first C P I S T h x
        unpaid : (σ″ : When-short) → σ″ ≡ σ → M.Returning.page-with Q σ wire notice full (M.not-paid T C) σ″ 0 r d R ≡ kept (Inner.serve-one (tell 0 (page r)) d) R
        unpaid keep-it   j = taken-is _ R (Inner.serve-one (tell 0 (page r)) d) f
        unpaid refuse-it j = ⊥-elim (both (trans (sym e) (not-below C T (subst (λ σ → Covers σ C T) (sym j) c))))
          where
          both : true ≡ false → ⊥
          both ()

    private
      owes-least : (rs : List Request) (T : Nat) (y : Session Answer) → owes T ≤ room-for rs T y
      owes-least []       T y = ≤-refl (owes T)
      owes-least (r ∷ rs) T y = ≤-trans (owes T) (length notice + owes T) (room-for (r ∷ rs) T y) (up-from (length notice) (owes T))
        (fst (larger-both (length notice + owes T) (length (wire (saying Q q first r T y)) + room-for rs (T + used-by r y) (snd (more r y))) (room-for (r ∷ rs) T y) (≤-refl (room-for (r ∷ rs) T y))))

    pages-come : (rs : List Request) (m C P I S R T : Nat) (h : Store) (x : SessionIn h Answer) → At first t h T x → length rs ≤ m → quotas rs ≤ P
               → let y = after-it Q q first T in Covers σ C (reserve rs T y) → room-for rs T y ≤ R
               → serve m (pages-of Q 0 rs) (alone Q q first C P I S T h x with-room R) ≡ suffix rs T y
    pages-come [] zero    C P I S R T h x a l p c f = refl
    pages-come [] (suc m) C P I S R T h x a l p c f = refl
    pages-come (_ ∷ _) zero    C P I S R T h x a () p c f
    pages-come (r@(k answers-within n) ∷ rs) (suc m) C P I S R T h x a l p c f =
      trans (cong (serve-then m (if-paged Q 0 rs)) (paged σ refl r C P I S T R h x (fst c₂) (fst f₂) (subst (λ s → Fits s R) (sym e) fits)))
        (trans (cong (λ s → serve-then m (if-paged Q 0 rs) (kept s R)) e)
          (cong (_ ∷_) (subst (λ y → Covers σ C (reserve rs (T + u) y) → room-for rs (T + u) y ≤ R - w → serve m (pages-of Q 0 rs) (alone Q q first C (P - u) I S (T + u) h x′ with-room (R - w)) ≡ suffix rs (T + u) y)
            (left-later Q q first T r) (pages-come rs m C (P - u) I S (R - w) (T + u) h x′ a′ l few) (snd c₂) (rest-covered w _ R (snd f₂)))))
      where
      y  = after-it Q q first T
      u  = used-by r y
      w  = length (wire (saying Q q first r T y))
      c₂ = covers-both σ C T (reserve rs (T + u) (snd (more r y))) c
      f₂ = larger-both (length notice + owes T) (w + room-for rs (T + u) (snd (more r y))) R f
      g  = page-is Q q first r C P I S T h x a (≤-trans n (n + quotas rs) P (up-to n (quotas rs)) p)
      x′ = fst g
      a′ = fst (snd g)
      e  = snd (snd g)
      few : quotas rs ≤ P - u
      few = rest-covered u (quotas rs) P (≤-trans (u + quotas rs) (n + quotas rs) P (≤-both u n (quotas rs) (quotas rs) (subst (_≤ n) (+-zero u) (subst (u + 0 ≤_) (+-zero n) (spent-within (r ∷ []) y))) (≤-refl (quotas rs))) p)
      fits : w + owes (T + u) ≤ R
      fits = ≤-trans (w + owes (T + u)) (w + room-for rs (T + u) (snd (more r y))) R (≤-both w w _ _ (≤-refl w) (owes-least rs (T + u) (snd (more r y)))) (snd f₂)

    --------------------------------------------------------------------
    -- The second desk

    opened-as there-at : Nat → S.Seen Q
    opened-as T = S.passed (D.opened 0 T)
    there-at  T = S.passed (D.told (G.passed there))

    private
      after-both : (T R k : Nat) → length (wire (opened-as T)) + (length (wire (there-at T)) + k) ≤ R → k ≤ (R - length (wire (opened-as T))) - length (wire (there-at T))
      after-both T R k p = rest-covered b k (R - a) (rest-covered a (b + k) R p)
        where
        a = length (wire (opened-as T))
        b = length (wire (there-at T))

    -- Enough of everything to come to T again: a command for the text and one for the replay, and T credit.
    record Arrives (b : Budget) (limit T : Nat) : Set where
      open Budget b
      field
        two-commands : 2 ≤ commands
        a-slot       : 1 ≤ slots
        readable     : within (smaller limit input) (text Q q first T) ≡ true
        for-replay   : T ≤ credit
        at-first     : length notice + for-end ≤ room
        to-open      : length (wire (opened-as T)) + (length notice + owes T) ≤ room
        to-arrive    : length (wire (opened-as T)) + (length (wire (there-at T)) + owes T) ≤ room

    -- And for these pages.
    record Enough (b : Budget) (limit : Nat) (rs : List Request) (T : Nat) : Set where
      open Budget b
      private y = after-it Q q first T
      field
        arrives       : Arrives b limit T
        some-commands : suc (suc (length rs)) ≤ commands
        for-pages     : Covers σ (credit - T) (reserve rs T y)
        new-work      : quotas rs ≤ allowance
        to-begin      : length (wire (opened-as T)) + (length (wire (there-at T)) + room-for rs T y) ≤ room

    private
      fresh-owes : (C P I S T : Nat) (h : Store) → owed (table-of Q (fresh Q q first C P I S T h)) ≡ owes T
      fresh-owes C P I S zero    h = refl
      fresh-owes C P I S (suc r) h = refl

      opens : (limit C P I S R : Nat) (h : Store) (s : List Symbol) → let c = open-text limit as-stored q h s ; d = S.opening-desk Q C P I S in
              length notice + for-end ≤ R → Fits (Inner.serve-one c d) R → serve-one c (d with-room R) ≡ kept (Inner.serve-one c d) R
      opens limit C P I S R h s p f rewrite not-below R (length notice + for-end) p = taken-is _ R (Inner.serve-one (open-text limit as-stored q h s) (S.opening-desk Q C P I S)) f

      works : (w : Nat) (d : S.Desk Q) (R : Nat) → length notice + owed (table-of Q d) ≤ R → Fits (Inner.serve-one (tell 0 (work w)) d) R → serve-one (tell 0 (work w)) (d with-room R) ≡ kept (Inner.serve-one (tell 0 (work w)) d) R
      works w d R p f rewrite not-below R (length notice + owed (table-of Q d)) p = taken-is nothing R (Inner.serve-one (tell 0 (work w)) d) f

      starts : (m C P R I S : Nat) (k : Caller Q) → for-end ≤ R → all-lines m k (start C P R I S) ≡ serve m k (S.opening-desk Q C P I S with-room R)
      starts m C P R I S k p rewrite not-below R for-end p = refl

    -- After two commands the search is ready at T, and all that is left is for its pages.
    record Arrived (b : Budget) (limit : Nat) (rs : List Request) (T : Nat) (h : Store) : Set where
      open Budget b
      field
        {session}  : SessionIn h Answer
        {less-one} : Nat
        in-place   : At first t h T session
        says       : Desks.at-desk Q σ wire notice full b (going-on Q limit q h (text Q q first T) rs)
                     ≡ (passed (opened-as T) , (0 , (0 , count Q (text Q q first T)))) ∷ (passed (there-at T) , (T , (0 , 0)))
                       ∷ serve (commands - 2) (pages-of Q 0 rs) (alone Q q first (credit - T) allowance (input - count Q (text Q q first T)) less-one T h session with-room ((room - length (wire (opened-as T))) - length (wire (there-at T))))

    arrives-there : (b : Budget) (limit : Nat) (rs : List Request) (T : Nat) (h : Store) → T ≤ all-of-it first t → Arrives b limit T → Arrived b limit rs T h
    arrives-there (budget C P R I zero m)             limit rs T h v e = ⊥-elim (Arrives.a-slot e)
    arrives-there (budget C P R I (suc S) zero)       limit rs T h v e = ⊥-elim (Arrives.two-commands e)
    arrives-there (budget C P R I (suc S) (suc zero)) limit rs T h v e = ⊥-elim (Arrives.two-commands e)
    arrives-there (budget C P R I (suc S) (suc (suc m))) limit rs T h v e = record { in-place = fst (snd g) ; says =
      trans (as-scanned (suc (suc m)) C P R I (suc S) k) (trans (starts (suc (suc m)) C P R I (suc S) k (≤-trans for-end (length notice + for-end) R (up-from (length notice) for-end) at-first))
        (trans (cong (serve-then (suc m) (if-opened Q rs)) (trans (opens limit C P I (suc S) R h (text Q q first T) at-first (subst (λ s → Fits s R) (sym o) (subst (λ n → a + n ≤ R) (sym (fresh-owes C P I₁ S T h)) fits₁))) (cong (λ s → kept s R) o)))
          (cong (_ ∷_) (cong (serve-then m (if-there Q 0 rs)) (trans (works T d₁ (R - a) (subst (λ n → length notice + n ≤ R - a) (sym (fresh-owes C P I₁ S T h)) (rest-covered a _ R to-open)) (subst (λ s → Fits s (R - a)) (sym w) (rest-covered a _ R to-arrive))) (cong (λ s → kept s (R - a)) w)))))) }
      where
      open Arrives e
      k  = going-on Q limit q h (text Q q first T) rs
      I₁ = I - count Q (text Q q first T)
      a  = length (wire (opened-as T))
      d₁ = fresh Q q first C P I₁ S T h
      o  = opening-is Q q first limit C P I S T h readable for-replay
      g  = replay-is Q q first C P I₁ S T h v for-replay
      w  = snd (snd g)
      fits₁ : a + owes T ≤ R
      fits₁ = ≤-trans (a + owes T) (a + (length notice + owes T)) R (≤-both a a (owes T) (length notice + owes T) (≤-refl a) (up-from (length notice) (owes T))) to-open

    goes-on : (b : Budget) (limit : Nat) (rs : List Request) (T : Nat) (h : Store) → T ≤ all-of-it first t → Enough b limit rs T
            → Desks.at-desk Q σ wire notice full b (going-on Q limit q h (text Q q first T) rs)
              ≡ (passed (opened-as T) , (0 , (0 , count Q (text Q q first T)))) ∷ (passed (there-at T) , (T , (0 , 0))) ∷ suffix rs T (after-it Q q first T)
    goes-on b@(budget C P R I S m) limit rs T h v e = trans (Arrived.says g) (cong (λ ls → _ ∷ _ ∷ ls)
      (pages-come rs (m - 2) (C - T) P _ _ _ T h _ (Arrived.in-place g) (rest-covered 2 (length rs) m some-commands) new-work for-pages (after-both T R (room-for rs T (after-it Q q first T)) to-begin)))
      where
      open Enough e
      g = arrives-there b limit rs T h v arrives

    -- The declined page again: a desk that has T, but not T more after the replay, and declines pages.
    declined-again : σ ≡ refuse-it → (b : Budget) (limit : Nat) (r : Request) (rs : List Request) (T : Nat) (h : Store) → T ≤ all-of-it first t → Arrives b limit T
                   → let open Budget b ; no = S.passed (D.told (G.declined T (credit - T))) in
                     3 ≤ commands → suc (credit - T) ≤ T → length (wire (opened-as T)) + (length (wire (there-at T)) + (length notice + owes T)) ≤ room → length (wire (opened-as T)) + (length (wire (there-at T)) + (length (wire no) + owes T)) ≤ room
                   → Desks.at-desk Q σ wire notice full b (going-on Q limit q h (text Q q first T) (r ∷ rs))
                     ≡ (passed (opened-as T) , (0 , (0 , count Q (text Q q first T)))) ∷ (passed (there-at T) , (T , (0 , 0))) ∷ free (passed no) ∷ []
    declined-again j b@(budget C P R I S zero)                limit r rs T h v e () p
    declined-again j b@(budget C P R I S (suc zero))          limit r rs T h v e () p
    declined-again j b@(budget C P R I S (suc (suc zero)))    limit r rs T h v e () p
    declined-again j b@(budget C P R I S (suc (suc (suc m)))) limit r rs T h v e l p f₁ f₂ = trans (Arrived.says g) (cong (λ ls → _ ∷ _ ∷ ls)
        (cong (serve-then m (if-paged Q 0 rs)) (no-page _ _ _ (after-both T R (length notice + owes T) f₁) (after-both T R (length (wire no) + owes T) f₂))))
      where
      g = arrives-there b limit (r ∷ rs) T h v e
      no = S.passed (D.told (G.declined T (C - T)))
      no-page : (I′ S′ R′ : Nat) → length notice + owes T ≤ R′ → length (wire no) + owes T ≤ R′
              → let d = alone Q q first (C - T) P I′ S′ T h (Arrived.session g) in serve-one (tell 0 (page r)) (d with-room R′) ≡ (passed no again 0 new 0 reading 0 then (d with-room (R′ - length (wire no))))
      no-page I′ S′ R′ p₁ p₂ rewrite not-below R′ (length notice + owes T) p₁ | below (C - T) T p =
        trans (declines-it σ j T (C - T) 0 r (alone Q q first (C - T) P I′ S′ T h (Arrived.session g)) R′) (taken-is (just (alone Q q first (C - T) P I′ S′ T h (Arrived.session g))) R′ (declined T (C - T) (alone Q q first (C - T) P I′ S′ T h (Arrived.session g))) p₂)

    -- However often it is asked, whatever the pages are, and whatever the room: no page comes, as nothing at
    -- the desk grows but what was sent.
    insisting : List Request → Caller Q
    insisting []       = done
    insisting (r ∷ rs) = ask (tell 0 (page r)) (λ _ → insisting rs)

    in-vain : σ ≡ refuse-it → (rs : List Request) (m C P I S T R : Nat) (h : Store) (x : SessionIn h Answer) → suc C ≤ T
            → a-page Q (serve m (insisting rs) (alone Q q first C P I S T h x with-room R)) ≡ false
    in-vain j []       m       C P I S T R h x p = refl
    in-vain j (r ∷ rs) zero    C P I S T R h x p = none-at-end C ((0 , held q first T (ready h x)) ∷ [])
    in-vain j (r ∷ rs) (suc m) C P I S T R h x p with R < length notice + owed (table-of Q (alone Q q first C P I S T h x))
    ... | true  = none-at-end C ((0 , held q first T (ready h x)) ∷ [])
    ... | false rewrite below C T p | declines-it σ j T C 0 r (alone Q q first C P I S T h x) R with R < length (wire (S.passed (D.told (G.declined T C)))) + owed (table-of Q (alone Q q first C P I S T h x))
    ...   | true  = in-vain j rs m C P I S T _ h x p
    ...   | false = in-vain j rs m C P I S T _ h x p

    --------------------------------------------------------------------
    -- The search that never stopped

    -- After some pages it is where the number says.
    to : List Request → Session Answer → Session Answer
    to []       y = y
    to (r ∷ rs) y = to rs (snd (more r y))

    in-two : (rs₀ rs : List Request) (T : Nat) (y : Session Answer) → suffix (rs₀ ++ rs) T y ≡ suffix rs₀ T y ++ suffix rs (T + spent rs₀ y) (to rs₀ y)
    in-two []         rs T y = cong (λ T → suffix rs T y) (sym (+-zero T))
    in-two (r ∷ rs₀) rs T y = cong (_ ∷_) (trans (in-two rs₀ rs (T + used-by r y) (snd (more r y))) (cong (λ T′ → suffix rs₀ (T + used-by r y) (snd (more r y)) ++ suffix rs T′ (to rs₀ (snd (more r y)))) (assoc T (used-by r y) (spent rs₀ (snd (more r y))))))
      where
      assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
      assoc zero    b c = refl
      assoc (suc a) b c = cong suc (assoc a b c)

    after-pages : (rs₀ : List Request) (T : Nat) → to rs₀ (after-it Q q first T) ≡ after-it Q q first (T + spent rs₀ (after-it Q q first T))
    after-pages []         T = cong (after-it Q q first) (sym (+-zero T))
    after-pages (r ∷ rs₀) T = subst (λ y → to rs₀ y ≡ after-it Q q first (T + (used-by r (after-it Q q first T) + spent rs₀ y))) (left-later Q q first T r)
      (trans (after-pages rs₀ (T + u)) (cong (after-it Q q first) (assoc T u _)))
      where
      u = used-by r (after-it Q q first T)
      assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
      assoc zero    b c = refl
      assoc (suc a) b c = cong suc (assoc a b c)

    -- If the pages rs₀ led to T, then what the second desk says of rs is what the search says of rs after
    -- rs₀, if it never stops and is asked for all of them.
    never-stopped : (rs₀ rs : List Request) → let x₀ = after-it Q q first 0 ; T = spent rs₀ x₀ in
                    suffix (rs₀ ++ rs) 0 x₀ ≡ suffix rs₀ 0 x₀ ++ suffix rs T (after-it Q q first T)
    never-stopped rs₀ rs = trans (in-two rs₀ rs 0 x₀) (cong (λ y → suffix rs₀ 0 x₀ ++ suffix rs (spent rs₀ x₀) y) (after-pages rs₀ 0))
      where x₀ = after-it Q q first 0

    --------------------------------------------------------------------
    -- Another query

    -- Nothing is replayed or made, and no page is sent.
    record Nothing-made (ls : List (Line Q)) : Set where
      field
        no-replays : KR.all-again Q wire notice full ls ≡ 0
        no-news    : KR.all-new Q wire notice full ls ≡ 0
        no-pages   : a-page Q ls ≡ false

    -- The text of q, offered for another query. Queries.back says that two queries have different numbers.
    other-query : {q′ : Query} → (q ≡ q′ → ⊥) → (b : Budget) (limit : Nat) (rs : List Request) (T : Nat) (h : Store)
                → Nothing-made (Desks.at-desk Q σ wire notice full b (going-on Q limit q′ h (text Q q first T) rs))
    other-query {q′} other (budget C P R I S m) limit rs T h = subst Nothing-made (sym (as-scanned m C P R I S k)) (at-start m)
      where
      k = going-on Q limit q′ h (text Q q first T) rs
      no-lines : Nothing-made []
      no-lines = record { no-replays = refl ; no-news = refl ; no-pages = refl }

      Harmless : Shows Q → (n a : Nat) → Set
      Harmless o n a = (n ≡ 0) × ((a ≡ 0) × ((if-opened Q rs o ≡ done) × (a-page Q ((o , (0 , (0 , 0))) ∷ []) ≡ false)))
      Quiet : S.Served Q → Set
      Quiet (seen o replaying n adding a reading _ leaving _) = Harmless (passed o) n a

      one-line : (m : Nat) (o : Shows Q) (n a i : Nat) (d : Room.Desk Q) → Harmless o n a → Nothing-made ((o , (n , (a , i))) ∷ serve m (if-opened Q rs o) d)
      one-line m o n a i d (e₁ , (e₂ , (e₃ , e₄))) = subst (λ ls → Nothing-made ((o , (n , (a , i))) ∷ ls)) (sym (cong (λ k → serve m k d) e₃))
        (record { no-replays = trans (+-zero n) e₁ ; no-news = trans (+-zero a) e₂ ; no-pages = trans (same-page o) e₄ })
        where
        same-page : (o : Shows Q) → a-page Q ((o , (n , (a , i))) ∷ []) ≡ a-page Q ((o , (0 , (0 , 0))) ∷ [])
        same-page o = refl

      judged : (n S : Nat) (v : Admitted) → ({f T′ : Nat} → v ≡ admitted f T′ → ⊥) → Quiet (S.pass Q P (D.Serving.judged Q reserving q′ h C I S 0 [] n v))
      judged n S (is-not why)    no = refl , (refl , (refl , refl))
      judged n S (admitted f T′) no = ⊥-elim (no refl)

      never : (most : Nat) {f T′ : Nat} → admit most as-stored (owner-of Q q′) (text Q q first T) ≡ admitted f T′ → ⊥
      never most {f} {T′} e = other (in-just (trans (sym (back q)) (trans (cong (λ o → query (Owner.inputs o)) same) (back q′))))
        where same = fst (one-text (owner-of Q q) (owner-of Q q′) first T f T′ (only-own most as-stored (owner-of Q q′) (text Q q first T) e))

      quiet : (S : Nat) → Quiet (Inner.serve-one (open-text limit as-stored q′ h (text Q q first T)) (S.opening-desk Q C P I S))
      quiet zero    = refl , (refl , (refl , refl))
      quiet (suc S) with within (smaller limit I) (text Q q first T)
      ... | true  = judged (count Q (text Q q first T)) S (admit (smaller limit I) as-stored (owner-of Q q′) (text Q q first T)) (never (smaller limit I))
      ... | false with I < limit
      ...   | true  = refl , (refl , (refl , refl))
      ...   | false = refl , (refl , (refl , refl))

      settled : (m : Nat) (short : Bool) (d₀ : S.Desk Q) (R : Nat) (s : S.Served Q) → Quiet s → Nothing-made (serve-then m (if-opened Q rs) (settle short (just d₀) R s))
      settled m false d₀ R (seen o replaying n adding a reading i leaving d) e = one-line m (passed o) n a i (d with-room (R - length (wire o))) e
      settled m true  d₀ R (seen o replaying n adding a reading i leaving d) (e₁ , (e₂ , _)) = one-line m withheld n a i (charged Q d₀ a i with-room (R - length notice)) (e₁ , (e₂ , (refl , refl)))

      took : (m : Nat) (d₀ : S.Desk Q) (R : Nat) (s : S.Served Q) → Quiet s → Nothing-made (serve-then m (if-opened Q rs) (taken (just d₀) R s))
      took m d₀ R s@(seen o replaying _ adding _ reading _ leaving d) e = settled m (R < length (wire o) + owed (table-of Q d)) d₀ R s e

      at-start : (m : Nat) → Nothing-made (all-lines m k (start C P R I S))
      at-start m with R < for-end
      at-start m       | true with R < length notice
      at-start m       | true | true  = no-lines
      at-start m       | true | false = record { no-replays = refl ; no-news = refl ; no-pages = refl }
      at-start zero    | false = record { no-replays = refl ; no-news = refl ; no-pages = refl }
      at-start (suc m) | false with R < length notice + for-end
      ... | true  = record { no-replays = refl ; no-news = refl ; no-pages = refl }
      ... | false = took m (S.opening-desk Q C P I S) R (Inner.serve-one (open-text limit as-stored q′ h (text Q q first T)) (S.opening-desk Q C P I S)) (quiet S)

  ----------------------------------------------------------------------
  -- All desks together

  total : (List (Line Q) → Nat) → List (List (Line Q)) → Nat
  total f []         = 0
  total f (ls ∷ lss) = f ls + total f lss
  granted-in : (Budget → Nat) → List Budget → Nat
  granted-in g []       = 0
  granted-in g (b ∷ bs) = g b + granted-in g bs

  record Accounts (bs : List Budget) (lss : List (List (Line Q))) : Set where
    field
      replays : total (KR.all-again Q wire notice full) lss ≤ granted-in Budget.credit bs
      news    : total (KR.all-new Q wire notice full) lss ≤ granted-in Budget.allowance bs
      symbols : total (KR.all-read Q wire notice full) lss ≤ granted-in Budget.input bs
      lines   : total length lss ≤ granted-in (λ b → Budget.commands b + suc (Budget.slots b)) bs
      room    : total (KR.size Q wire notice full) lss ≤ granted-in Budget.room bs

  -- Whoever asks, at whatever desks, and however each attempt ends.
  accounts : (k : Budget → Caller Q) (bs : List Budget) → Accounts bs (Desks.attempts Q σ wire notice full k bs)
  accounts k []       = record { replays = tt ; news = tt ; symbols = tt ; lines = tt ; room = tt }
  accounts k (b ∷ bs) = by (a-page Q (Desks.at-desk Q σ wire notice full b (k b))) refl
    where
    ls  = Desks.at-desk Q σ wire notice full b (k b)
    L   = AR.limits Q σ wire notice full (Budget.commands b) (Budget.credit b) (Budget.allowance b) (Budget.room b) (Budget.input b) (Budget.slots b) (k b)
    module L = KR.Limits L
    module A = Accounts (accounts k bs)
    and-more : (f : List (Line Q) → Nat) (g : Budget → Nat) (lss : List (List (Line Q))) → f ls ≤ g b → total f lss ≤ granted-in g bs → total f (ls ∷ lss) ≤ granted-in g (b ∷ bs)
    and-more f g lss p r = ≤-both (f ls) (g b) (total f lss) (granted-in g bs) p r
    alone-first : (f : List (Line Q) → Nat) (g : Budget → Nat) → f ls ≤ g b → total f (ls ∷ []) ≤ granted-in g (b ∷ bs)
    alone-first f g p = ≤-both (f ls) (g b) 0 (granted-in g bs) p tt
    by : (sent : Bool) → a-page Q ls ≡ sent → Accounts (b ∷ bs) (Desks.attempts Q σ wire notice full k (b ∷ bs))
    by s e with a-page Q ls
    ... | true  = record { replays = alone-first (KR.all-again Q wire notice full) Budget.credit L.replays ; news = alone-first (KR.all-new Q wire notice full) Budget.allowance L.news
                         ; symbols = alone-first (KR.all-read Q wire notice full) Budget.input L.symbols ; lines = alone-first length (λ b → Budget.commands b + suc (Budget.slots b)) L.lines
                         ; room = alone-first (KR.size Q wire notice full) Budget.room L.room }
    ... | false = record { replays = and-more (KR.all-again Q wire notice full) Budget.credit others L.replays A.replays ; news = and-more (KR.all-new Q wire notice full) Budget.allowance others L.news A.news
                         ; symbols = and-more (KR.all-read Q wire notice full) Budget.input others L.symbols A.symbols ; lines = and-more length (λ b → Budget.commands b + suc (Budget.slots b)) others L.lines A.lines
                         ; room = and-more (KR.size Q wire notice full) Budget.room others L.room A.room }
      where others = Desks.attempts Q σ wire notice full k bs
