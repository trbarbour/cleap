{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30L, what holds of the sums that are kept, for every client of Saved.Opening, every caller,
-- all limits and every way of writing. Nothing is assumed of the desk.
--
--   `step-right`   for every command: the part of its search taken out before, and put in after, give
--                  what a scan of all open searches gives then;
--   `as-scanned`   each command is served as at CA29K's desk, and the sums agree with a scan
--                  afterwards, also if a page or an opening was withheld, or a text refused;
--   `same-lines`   all that is said, sent and charged is what CA29K's desk says. So all that is
--                  proved in CA29K.Right holds here;
--   `books-right`  after every command, and after every last frame, the sums are those of a scan;
--   `ends-at-zero` when all is delivered nothing is owed.
module CA30L.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Agda.Builtin.Nat using (_-_; _<_; _==_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request)
open import CA11J.RoundsStores using () renaming (Keeping to Store)
open import CA21D.Checking using (smaller)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (Client; client; Standing; replaying; ready; Event; work; page; move-to) renaming (refused to is-refused; begun to begins)
open import CA24A.Declining as G using (Guarded; _charging_leaving_)
open import CA25I.Desk using (Held; held; Command; open-text; tell; text-of; close)
open import CA25J.Frugal using (safely)
import CA26Q.Desk as D
import CA26Q.Right as R
import CA27Q.Right as SR
open D using (reserving; aside-for; funded; nowhere; found)
open import CA27Q.Shared as S using (seen_replaying_adding_reading_leaving_; _with-pages_; cut-to)
open import Saved.Header using (First; Admitted; refused; admitted; admit; within)
open import Saved.Opening using (Queries; owner-of)
open import CA29K.Room as Room using (Shows; passed; withheld; out-of-room; Line; Caller; done; ask; table-of; charged; _with-room_)
open import CA30L.Kept

private
  assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  assoc zero    b c = refl
  assoc (suc a) b c = cong suc (assoc a b c)

  swap : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
  swap zero    b c = refl
  swap (suc a) b c = trans (cong suc (swap a b c)) (up b (a + c))
    where
    up : (b n : Nat) → suc (b + n) ≡ b + suc n
    up zero    n = refl
    up (suc b) n = cong suc (up b n)

  taken-out : (a b : Nat) → (a + b) - a ≡ b
  taken-out zero    b = refl
  taken-out (suc a) b = taken-out a b

  itself : (n : Nat) → (n == n) ≡ true
  itself zero    = refl
  itself (suc n) = itself n

  same-name : (m n : Nat) → (m == n) ≡ true → m ≡ n
  same-name zero    zero    e = refl
  same-name (suc m) (suc n) e = cong suc (same-name m n e)

  both : {a b c d : Nat} → a ≡ b → c ≡ d → owing a c ≡ owing b d
  both refl refl = refl

  frames-in asides-in : Sums → Nat
  frames-in (owing f _) = f
  asides-in (owing _ a) = a

  at-once-is : (w : Sums) → at-once w ≡ w
  at-once-is (owing zero    zero)    = refl
  at-once-is (owing zero    (suc _)) = refl
  at-once-is (owing (suc _) zero)    = refl
  at-once-is (owing (suc _) (suc _)) = refl

module _ (Q : Queries) (wire : S.Seen Q → List Symbol) (notice full : List Symbol) where
  open Queries Q
  open Keeping Q wire notice full
  private
    module Inner = D.Serving Q reserving
    module Shared = S.Serving Q reserving

  -- What CA29K's desk computes for each command, and what it has set aside.
  scan : D.Table Q → Sums
  scan hs = owing (Scan.owed hs) (R.aside Q hs)

  private
    ------------------------------------------------------------------
    -- Sums over a table

    sum : (Nat → Held Q → Nat) → Nat → D.Table Q → Nat
    sum f e []             = e
    sum f e ((n , x) ∷ hs) = f n x + sum f e hs

    -- One search, wherever it stands.
    pulled : (f : Nat → Held Q → Nat) (e : Nat) (b : D.Table Q) (n : Nat) (x : Held Q) (hs : D.Table Q) → sum f e (D.back-to Q b ((n , x) ∷ hs)) ≡ f n x + sum f e (D.back-to Q b hs)
    pulled f e []            n x hs = refl
    pulled f e ((m , y) ∷ b) n x hs = trans (pulled f e b m y ((n , x) ∷ hs)) (trans (cong (f m y +_) (pulled f e b n x hs)) (trans (swap (f m y) (f n x) _) (cong (f n x +_) (sym (pulled f e b m y hs)))))

    aside-of : Nat → Held Q → Nat
    aside-of _ (held _ _ _ z) = aside-for reserving z

    owed-is : (hs : D.Table Q) → Scan.owed hs ≡ sum Scan.for-one Scan.for-end hs
    owed-is []             = refl
    owed-is ((n , x) ∷ hs) = cong (Scan.for-one n x +_) (owed-is hs)

    aside-is : (hs : D.Table Q) → R.aside Q hs ≡ sum aside-of 0 hs
    aside-is []                          = refl
    aside-is ((n , held _ _ _ z) ∷ hs) = cong (aside-for reserving z +_) (aside-is hs)

    scan-with : (b : D.Table Q) (n : Nat) (x : Held Q) (hs : D.Table Q) → scan (D.back-to Q b ((n , x) ∷ hs)) ≡ owing (Scan.for-one n x + Scan.owed (D.back-to Q b hs)) (aside-of n x + R.aside Q (D.back-to Q b hs))
    scan-with b n x hs = both (over (Scan.owed) Scan.for-one Scan.for-end owed-is) (over (R.aside Q) aside-of 0 aside-is)
      where
      over : (g : D.Table Q → Nat) (f : Nat → Held Q → Nat) (e : Nat) → ((hs : D.Table Q) → g hs ≡ sum f e hs) → g (D.back-to Q b ((n , x) ∷ hs)) ≡ f n x + g (D.back-to Q b hs)
      over g f e is = trans (is _) (trans (pulled f e b n x hs) (cong (f n x +_) (sym (is _))))

    put-in : (b : D.Table Q) (n : Nat) (x : Held Q) (hs : D.Table Q) → more n (just x) (scan (D.back-to Q b hs)) ≡ scan (D.back-to Q b ((n , x) ∷ hs))
    put-in b n x@(held _ _ _ _) hs = sym (scan-with b n x hs)

    take-out : (b : D.Table Q) (n : Nat) (x : Held Q) (hs : D.Table Q) → less n (just x) (scan (D.back-to Q b ((n , x) ∷ hs))) ≡ scan (D.back-to Q b hs)
    take-out b n x@(held _ _ _ z) hs = trans (cong (less n (just x)) (scan-with b n x hs)) (both (taken-out (Scan.for-one n x) _) (taken-out (aside-for reserving z) _))

    ------------------------------------------------------------------
    -- Where a name is found

    Look : Nat → D.Table Q → D.Found Q → Set
    Look n hs nowhere          = D.at Q n hs ≡ nothing
    Look n hs (found b x bh) = (hs ≡ D.back-to Q b ((n , x) ∷ bh)) × ((y : Held Q) → D.at Q n (D.back-to Q b ((n , y) ∷ bh)) ≡ just y)

    here : (n : Nat) (x : Held Q) (hs : D.Table Q) → D.at Q n ((n , x) ∷ hs) ≡ just x
    here n x hs with n == n | itself n
    ... | true | _ = refl

    past : (n m : Nat) (x : Held Q) (ys : D.Table Q) → (m == n) ≡ false → D.at Q n ((m , x) ∷ ys) ≡ D.at Q n ys
    past n m x ys e with m == n | e
    ... | false | _ = refl

    looks : (b : D.Table Q) (n : Nat) (hs : D.Table Q) → ((ys : D.Table Q) → D.at Q n (D.back-to Q b ys) ≡ D.at Q n ys) → Look n (D.back-to Q b hs) (D.look-up Q b n hs)
    looks b n []             free = free []
    looks b n ((m , x) ∷ hs) free with m == n in e
    ... | true  = (cong (λ m → D.back-to Q b ((m , x) ∷ hs)) (same-name m n e)) , (λ y → trans (free ((n , y) ∷ hs)) (here n y hs))
    ... | false = looks ((m , x) ∷ b) n hs (λ ys → trans (free ((m , x) ∷ ys)) (past n m x ys e))

    ------------------------------------------------------------------
    -- One command, at CA26Q's desk

    said : D.Served Q → D.Seen Q
    said (D.seen o replaying _ reading _ leaving _) = o

    left : D.Served Q → D.Table Q
    left (D.seen _ replaying _ reading _ leaving (D.desk _ _ _ _ hs)) = hs

    leaves : (x : Held Q) (C I S N n : Nat) (b bh : D.Table Q) → R.open-in Q (Inner.leaving-with x C I S N n b bh) ≡ D.back-to Q b ((n , x) ∷ bh)
    leaves (held _ _ _ (replaying _ _ _)) C I S N n b bh = refl
    leaves (held _ _ _ (ready _ _))       C I S N n b bh = refl
    leaves (held _ _ _ is-refused)        C I S N n b bh = refl

    left-is : (o : D.Seen Q) (m i : Nat) (d : D.Desk Q) → left (D.seen o replaying m reading i leaving d) ≡ R.open-in Q d
    left-is o m i (D.desk _ _ _ _ _) = refl

    told-right : (n : Nat) (e : Event) (d : D.Desk Q) → let hs = R.open-in Q d ; hs′ = left (Inner.serve-one (tell n e) d) in more n (D.at Q n hs′) (less n (D.at Q n hs) (scan hs)) ≡ scan hs′
    told-right n e (D.desk C I S N hs) with D.look-up Q [] n hs | looks [] n hs (λ _ → refl)
    ... | nowhere | i = trans (cong (λ x → more n x (less n x (scan hs))) i) refl
    ... | found b (held q first T z) bh | (refl , at) = by (safely tree first q e (funded reserving T C z))
      where
      x = held q first T z
      by : (g : Guarded Answer) → let hs′ = left (Inner.answered-by b q first I S N n bh g) in more n (D.at Q n hs′) (less n (D.at Q n hs) (scan hs)) ≡ scan hs′
      by (o charging m leaving client T′ C′ z′) = subst (λ hs′ → more n (D.at Q n hs′) (less n (D.at Q n hs) (scan hs)) ≡ scan hs′) (sym (trans (left-is (D.told o) m 0 (Inner.leaving-with x′ C′ I S N n b bh)) (leaves x′ C′ I S N n b bh)))
          (trans (cong (λ y → more n y (less n (D.at Q n hs) (scan hs))) (at x′)) (trans (cong (λ y → more n (just x′) (less n y (scan hs))) (at x)) (trans (cong (more n (just x′)) (take-out b n x bh)) (put-in b n x′ bh))))
        where
        x′ = held q first T′ z′

    closed-right : (n : Nat) (d : D.Desk Q) → let hs = R.open-in Q d in less n (D.at Q n hs) (scan hs) ≡ scan (left (Inner.serve-one (close n) d))
    closed-right n (D.desk C I S N hs) with D.look-up Q [] n hs | looks [] n hs (λ _ → refl)
    ... | nowhere | i = cong (λ x → less n x (scan hs)) i
    ... | found b x@(held _ _ _ _) bh | (refl , at) = trans (cong (λ y → less n y (scan hs)) (at x)) (take-out b n x bh)

    opened-right : (l : Nat) (w : First) (q : Query) (h : Store) (text : List Symbol) (d : D.Desk Q) → let s = Inner.serve-one (open-text l w q h text) d in after-it (open-text l w q h text) (S.passed (said s)) (left s) (scan (R.open-in Q d)) ≡ scan (left s)
    opened-right l w q h text (D.desk C I zero    N hs) = refl
    opened-right l w q h text (D.desk C I (suc S) N hs) = by (within (smaller l I) text)
      where
      Goal : D.Served Q → Set
      Goal s = after-it (open-text l w q h text) (S.passed (said s)) (left s) (scan hs) ≡ scan (left s)
      long : (b : Bool) (m : Nat) → (I < l) ≡ b → Goal (D.seen D.too-long Q l I replaying 0 reading m leaving D.desk C (I - m) (suc S) N hs)
      long true  m e with I < l | e
      ... | true  | _ = refl
      long false m e with I < l | e
      ... | false | _ = refl
      enters : (first m : Nat) (short : Bool) (c : Client Answer) → Goal (Inner.entered q first short c C I S N m hs)
      enters first m true  (client T _ _) = refl
      enters first m false (client T _ z) = into (held q first T z)
        where
        into : (x : Held Q) → Goal (D.seen D.opened N T replaying 0 reading m leaving Inner.leaving-with x C (I - m) S (suc N) N [] hs)
        into x = subst (λ hs′ → more N (D.at Q N hs′) (scan hs) ≡ scan hs′) (sym (trans (left-is (D.opened N T) 0 m (Inner.leaving-with x C (I - m) S (suc N) N [] hs)) (leaves x C (I - m) S (suc N) N [] hs)))
          (trans (cong (λ y → more N y (scan hs)) (here N x hs)) (put-in [] N x hs))
      judges : (m : Nat) (a : Admitted) → Goal (Inner.judged q h C I S N hs m a)
      judges m (refused why)      = refl
      judges m (admitted first T) = enters first m (C < T) (begins tree first q h T C)
      by : (fits : Bool) → Goal (Inner.opened-by (smaller l I) fits l w q h text C I S N hs)
      by true  = judges _ (admit (smaller l I) w (owner-of Q q) text)
      by false = long (I < l) (smaller l I) refl

    asked-right : (n : Nat) (d : D.Desk Q) → left (Inner.serve-one (text-of n) d) ≡ R.open-in Q d
    asked-right n d@(D.desk _ _ _ _ hs) = by (D.at Q n hs)
      where
      by : (x : Maybe (Held Q)) → left (Inner.text-at d x) ≡ hs
      by (just (held _ _ _ (ready _ _)))       = refl
      by (just (held _ _ _ (replaying _ _ _))) = refl
      by (just (held _ _ _ is-refused))        = refl
      by nothing                               = refl

  --------------------------------------------------------------------
  -- One command, at CA27Q's desk

  Kept-right : Command Q → S.Desk Q → S.Served Q → Set
  Kept-right c d (seen o replaying _ adding _ reading _ leaving d′) = after-it c o (table-of Q d′) (before-it c (table-of Q d) (scan (table-of Q d))) ≡ scan (table-of Q d′)

  step-right : (c : Command Q) (d : S.Desk Q) → Kept-right c d (Shared.serve-one c d)
  step-right c (d@(D.desk C I S N hs) with-pages P) = by c
    where
    passes : (c : Command Q) (s : D.Served Q) → after-it c (S.passed (said s)) (left s) (before-it c hs (scan hs)) ≡ scan (left s) → Kept-right c (d with-pages P) (S.pass Q P s)
    passes c (D.seen o replaying _ reading _ leaving (D.desk _ _ _ _ _)) e = e
    paged : (n : Nat) (r : Request) (T : Nat) (s : D.Served Q) → more n (D.at Q n (left s)) (less n (D.at Q n hs) (scan hs)) ≡ scan (left s) → Kept-right (tell n (page r)) (d with-pages P) (S.settle Q P T r s)
    paged n r T (D.seen o replaying _ reading _ leaving (D.desk _ _ _ _ _)) e = e
    pages : (n : Nat) (r : Request) (T : Nat) → Kept-right (tell n (page r)) (d with-pages P) (Shared.page-for n r P T d)
    pages n r zero    = paged n r zero (Inner.serve-one (tell n (page (cut-to P r))) d) (told-right n (page (cut-to P r)) d)
    pages n r (suc T) = paged n r (suc T) (Inner.serve-one (tell n (page (cut-to P r))) d) (told-right n (page (cut-to P r)) d)
    by : (c : Command Q) → Kept-right c (d with-pages P) (Shared.serve-one c (d with-pages P))
    by (tell n (page r))              = pages n r (S.number-at Q n d)
    by c@(tell n e@(work _))          = passes c (Inner.serve-one c d) (told-right n e d)
    by c@(tell n e@(move-to _))       = passes c (Inner.serve-one c d) (told-right n e d)
    by c@(open-text l w q h text)     = passes c (Inner.serve-one c d) (opened-right l w q h text d)
    by c@(text-of n)                  = passes c (Inner.serve-one c d) (cong scan (sym (asked-right n d)))
    by c@(close n)                    = passes c (Inner.serve-one c d) (closed-right n d)

  --------------------------------------------------------------------
  -- The same with a room

  forget : Desk Q → Room.Desk Q
  forget (d with-room R owing _ and _) = d with-room R

  forgets : Served → Scan.Served
  forgets (shut d)                                  = Scan.shut d
  forgets (o again n new a reading i then d) = Scan._again_new_reading_then_ o n a i (forget d)

  -- The sums are those of a scan.
  Agrees : Desk Q → Set
  Agrees (d with-room _ owing f and s) = owing f s ≡ scan (table-of Q d)

  All-agree : Served → Set
  All-agree (shut _)                          = ⊤
  All-agree (_ again _ new _ reading _ then d) = Agrees d

  private
    data Backs (d : S.Desk Q) : Old → Maybe (S.Desk Q) → Set where
      none  : Backs d nothing-else nothing
      there : Backs d (as-before d (scan (table-of Q d))) (just d)

    settles : {d : S.Desk Q} {old : Old} {old′ : Maybe (S.Desk Q)} → Backs d old old′ → (R : Nat) (s : S.Served Q) (w : Sums) (short : Bool) → let d′ = SR.next Q s in w ≡ scan (table-of Q d′)
            → (forgets (settle short old R s w) ≡ Scan.settle short old′ R s) × All-agree (settle short old R s w)
    settles b     R (seen o replaying n adding a reading i leaving d) .(scan (table-of Q d)) false refl = refl , refl
    settles none  R (seen o replaying n adding a reading i leaving d) .(scan (table-of Q d)) true  refl = refl , refl
    settles {d = D.desk _ _ _ _ _ with-pages _} there R (seen o replaying n adding a reading i leaving d) .(scan (table-of Q d)) true refl = refl , refl

    judges : {d : S.Desk Q} {old : Old} {old′ : Maybe (S.Desk Q)} → Backs d old old′ → (R : Nat) (s : S.Served Q) (w : Sums) → w ≡ scan (table-of Q (SR.next Q s))
           → (forgets (judged old R s w) ≡ Scan.taken old′ R s) × All-agree (judged old R s w)
    judges b R s@(seen o replaying _ adding _ reading _ leaving d) .(scan (table-of Q d)) refl = settles b R s _ (R < length (wire o) + Scan.owed (table-of Q d)) refl

    takes : {d : S.Desk Q} {old : Old} {old′ : Maybe (S.Desk Q)} → Backs d old old′ → (c : Command Q) (R : Nat) (s : S.Served Q) → Kept-right c d s
          → let w = before-it c (table-of Q d) (scan (table-of Q d)) in (forgets (taken c old R w s) ≡ Scan.taken old′ R s) × All-agree (taken c old R w s)
    takes b c R s@(seen o replaying _ adding _ reading _ leaving d) e = judges b R s _ (trans (at-once-is _) e)

    begins-right : (c : Command Q) (d : S.Desk Q) (R : Nat) (w : Sums) → w ≡ before-it c (table-of Q d) (scan (table-of Q d))
                 → (forgets (begun c d R (scan (table-of Q d)) w) ≡ Scan.unless false c d R) × All-agree (begun c d R (scan (table-of Q d)) w)
    begins-right c d R w@(owing _ _) e = by c e
      where
      by-them : (c : Command Q) {old : Old} {old′ : Maybe (S.Desk Q)} → Backs d old old′ → w ≡ before-it c (table-of Q d) (scan (table-of Q d))
              → (forgets (taken c old R w (Shared.serve-one c d)) ≡ Scan.taken old′ R (Shared.serve-one c d)) × All-agree (taken c old R w (Shared.serve-one c d))
      by-them c {old} {old′} b e = subst (λ w → (forgets (taken c old R w (Shared.serve-one c d)) ≡ Scan.taken old′ R (Shared.serve-one c d)) × All-agree (taken c old R w (Shared.serve-one c d))) (sym e) (takes b c R (Shared.serve-one c d) (step-right c d))
      by : (c : Command Q) → w ≡ before-it c (table-of Q d) (scan (table-of Q d)) → (forgets (begun c d R (scan (table-of Q d)) w) ≡ Scan.unless false c d R) × All-agree (begun c d R (scan (table-of Q d)) w)
      by c@(tell _ (page _))     = by-them c there
      by c@(tell _ (work _))     = by-them c none
      by c@(tell _ (move-to _))  = by-them c none
      by c@(open-text _ _ _ _ _) = by-them c there
      by c@(text-of _)           = by-them c none
      by c@(close _)             = by-them c none

  as-scanned : (c : Command Q) (d : Desk Q) → Agrees d → (forgets (serve-one c d) ≡ Scan.serve-one c (forget d)) × All-agree (serve-one c d)
  as-scanned c (d with-room R owing _ and _) e = agreed (cong frames-in e) (cong asides-in e)
    where
    w = scan (table-of Q d)
    by : (short : Bool) → (forgets (unless short c d R w) ≡ Scan.unless short c d R) × All-agree (unless short c d R w)
    by true  = refl , tt
    by false = begins-right c d R (at-once (before-it c (table-of Q d) w)) (at-once-is _)
    agreed : {f a : Nat} → f ≡ Scan.owed (table-of Q d) → a ≡ R.aside Q (table-of Q d) → let t = serve-one c (d with-room R owing f and a) in (forgets t ≡ Scan.serve-one c (d with-room R)) × All-agree t
    agreed refl refl = by (R < length notice + Scan.owed (table-of Q d))

  --------------------------------------------------------------------
  -- All commands

  same-serve : (m : Nat) (k : Caller Q) (d : Desk Q) → Agrees d → serve m k d ≡ Scan.serve m k (forget d)
  same-serve m       done      d e = by m
    where
    by : (m : Nat) → serve m done d ≡ Scan.serve m done (forget d)
    by zero    = refl
    by (suc m) = refl
  same-serve zero    (ask _ _) (d with-room _ owing _ and _) e = refl
  same-serve (suc m) (ask c k) d e = trans (on (serve-one c d) (snd (as-scanned c d e))) (cong (Scan.serve-then m k) (fst (as-scanned c d e)))
    where
    on : (t : Served) → All-agree t → serve-then m k t ≡ Scan.serve-then m k (forgets t)
    on (shut _)                          _ = refl
    on (o again _ new _ reading _ then d) e = cong (_ ∷_) (same-serve m (k o) d e)

  same-lines : (m C P R I S : Nat) (k : Caller Q) → all-lines m k (start C P R I S) ≡ Scan.all-lines m k (Scan.start C P R I S)
  same-lines m C P R I S k with R < Scan.for-end
  ... | true  = refl
  ... | false = same-serve m k _ refl

  --------------------------------------------------------------------
  -- The sums after every command and after every last frame

  -- What is owed for these searches alone, by a scan.
  rest-owed : D.Table Q → Sums
  rest-owed hs = owing (Scan.owed hs - Scan.for-end) (R.aside Q hs)

  rests : D.Table Q → List Sums
  rests []       = rest-owed [] ∷ []
  rests (x ∷ hs) = rest-owed (x ∷ hs) ∷ rests hs

  scans      : (commands : Nat) → Caller Q → Room.Desk Q → List Sums
  scans-then : (commands : Nat) → (Shows Q → Caller Q) → Room.Desk Q → Scan.Served → List Sums
  scans m       done      d                 = []
  scans zero    (ask _ _) (d with-room _)   = rests (table-of Q d)
  scans (suc m) (ask c k) d                 = scans-then m k d (Scan.serve-one c d)
  scans-then m k (d with-room _) (Scan.shut _) = rests (table-of Q d)
  scans-then m k _ (Scan._again_new_reading_then_ o _ _ _ (d with-room R)) = scan (table-of Q d) ∷ scans m (k o) (d with-room R)

  private
    end-first : (hs : D.Table Q) → Scan.owed hs - Scan.for-end ≡ sum Scan.for-one 0 hs
    end-first hs = trans (cong (_- Scan.for-end) (trans (owed-is hs) (last hs))) (taken-out Scan.for-end _)
      where
      last : (hs : D.Table Q) → sum Scan.for-one Scan.for-end hs ≡ Scan.for-end + sum Scan.for-one 0 hs
      last []             = plus Scan.for-end
        where
        plus : (n : Nat) → n ≡ n + 0
        plus zero    = refl
        plus (suc n) = cong suc (plus n)
      last ((n , x) ∷ hs) = trans (cong (Scan.for-one n x +_) (last hs)) (swap (Scan.for-one n x) Scan.for-end _)

    delivers : (hs : D.Table Q) (w : Sums) → w ≡ rest-owed hs → delivering w hs ≡ rests hs
    delivers []                               w e = cong (_∷ []) e
    delivers ((n , x@(held _ _ _ z)) ∷ hs) w e = trans (cong (λ w → w ∷ delivering (at-once (less n (just x) w)) hs) e)
      (cong (rest-owed ((n , x) ∷ hs) ∷_) (delivers hs _ (trans (at-once-is _) (both
        (trans (cong (_- Scan.for-one n x) (end-first ((n , x) ∷ hs))) (trans (taken-out (Scan.for-one n x) _) (sym (end-first hs))))
        (taken-out (aside-for reserving z) _)))))

  books-right : (m : Nat) (k : Caller Q) (d : Desk Q) → Agrees d → books m k d ≡ scans m k (forget d)
  books-right m       done      d e = by m
    where
    by : (m : Nat) → books m done d ≡ scans m done (forget d)
    by zero    = refl
    by (suc m) = refl
  books-right zero    (ask _ _) (d with-room _ owing _ and _) e = delivers (table-of Q d) _ (both (cong (λ w → frames-in w - Scan.for-end) e) (cong asides-in e))
  books-right (suc m) (ask c k) d₀@(d with-room R owing _ and _) e₀ = trans (on (serve-one c d₀) (snd (as-scanned c d₀ e₀))) (cong (scans-then m k (d with-room R)) (fst (as-scanned c d₀ e₀)))
    where
    at-the-end : at-end d₀ ≡ rests (table-of Q d)
    at-the-end = delivers (table-of Q d) _ (both (cong (λ w → frames-in w - Scan.for-end) e₀) (cong asides-in e₀))
    on : (t : Served) → All-agree t → books-then m k d₀ t ≡ scans-then m k (d with-room R) (forgets t)
    on (shut _)                                                  _ = at-the-end
    on (o again _ new _ reading _ then (d′ with-room R′ owing f and s)) e = trans (cong (_∷ books m (k o) (d′ with-room R′ owing f and s)) e) (cong (_ ∷_) (books-right m (k o) _ e))

  -- When every search has its last frame, nothing is owed.
  ends-at-zero : rest-owed [] ≡ owing 0 0
  ends-at-zero = cong (λ n → owing n 0) (end-first [])
