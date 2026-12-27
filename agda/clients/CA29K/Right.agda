{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29K, what holds of the desk with a bound on its output, for every client of Saved.Opening,
-- every caller, all limits, and every way of writing the words, the notice and the last word.
--
--   `took`          each command is not taken, or served as at CA27Q's desk, or answered by a
--                   notice. What follows is by CA27Q's theorems for one command;
--   `undone`        after a notice for a page or an opening every search is where it was;
--   `number-goes-on`   a number goes on by the new transitions of a page that was sent, and by nothing
--                   else;
--   `balances`      replays, new transitions, input and slots add up exactly, with those behind notices;
--   `last-frames`   when the commands or the room run out, every open search has its frame, with
--                   the text at its number if the search has so many transitions, paid from its own
--                   reservation. No assumption on the room is needed;
--   `limits`        everything that is sent fits in the room, and all else in its number too, the
--                   last frames included. This holds also for a room in which no desk can be opened;
--   `cap-bounded`   what the last frames cost, by what was set aside and owed;
--   `sent-if-fits`, `agrees`   a reply that fits is sent, and if all were, all is as at CA27Q's desk;
--   `pages-right`   the answers that are sent are those of the search that never stopped.
module CA29K.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_; ≤-refl; ≤-suc)
open import Agda.Builtin.Nat using (_-_; _<_; _==_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request; more)
open import CA11J.RoundsStores using (Keeping)
open import CA19J.Runs using (≤-trans; ≤-both; +-zero; +-suc)
open import CA20J.Checkpoint using (all-of-it)
open import CA21A.Counting using (more-counted-in; reply-in)
open import CA21D.Checking using (smaller)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (Client; client; Standing; replaying; ready; Event; work; page; move-to; begun; granted; Step; _costing_then_; step) renaming (refused to is-refused)
open import CA23D.Within using (left-after; shown-of)
open import CA24A.Declining as G using (Guarded; _charging_leaving_)
open import CA24A.Right using (charge)
open import CA25I.Desk using (Held; held; Command; open-text; tell; text-of; close; count)
open import CA25J.Frugal using (safely; walk; came; ran-out)
import CA26H.Paged as H
import CA26H.Right as HR
import CA26Q.Desk as D
import CA26Q.Right as R
open D using (reserving; aside-for; funded)
open import CA27Q.Shared as S using (its-text; wrong-number; seen_replaying_adding_reading_leaving_; _with-pages_; cut-to)
import CA27Q.Right as SR
open import Saved.Header using (First; Admitted; refused; admitted; admit; save; within)
open import Saved.Opening using (Queries; owner-of)
open import CA29K.Room

private
  variable
    A : Set

  below : (a b : Nat) → (a < b) ≡ true → a ≤ b
  below zero    b       e = tt
  below (suc a) (suc b) e = below a b e

  not-less : (a b : Nat) → (a < b) ≡ false → b ≤ a
  not-less a       zero    e = tt
  not-less (suc a) (suc b) e = not-less a b e

  not-below : (a b : Nat) → b ≤ a → (a < b) ≡ false
  not-below a       zero    p = refl
  not-below (suc a) (suc b) p = not-below a b p

  assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  assoc zero    b c = refl
  assoc (suc a) b c = cong suc (assoc a b c)

  and-rest : (n C : Nat) → n ≤ C → n + (C - n) ≡ C
  and-rest zero    C       p = refl
  and-rest (suc n) (suc C) p = cong suc (and-rest n C p)

  rest-covered : (u m C : Nat) → u + m ≤ C → m ≤ C - u
  rest-covered zero    m C       p = p
  rest-covered (suc u) m (suc C) p = rest-covered u m C p

  up-to : (a n : Nat) → a ≤ a + n
  up-to zero    n = tt
  up-to (suc a) n = up-to a n

  up-from : (n a : Nat) → a ≤ n + a
  up-from zero    a = ≤-refl a
  up-from (suc n) a = ≤-suc a (n + a) (up-from n a)

  larger-both : (a b : Nat) → (a ≤ larger a b) × (b ≤ larger a b)
  larger-both a b with a < b in e
  ... | true  = below a b e , ≤-refl b
  ... | false = ≤-refl a , not-less a b e

  length-++ : (xs ys : List A) → length (xs ++ ys) ≡ length xs + length ys
  length-++ []       ys = refl
  length-++ (x ∷ xs) ys = cong suc (length-++ xs ys)

  joined : (n : Nat) {a b c e : Nat} → a + b ≡ c → n + c ≡ e → (n + a) + b ≡ e
  joined n {a} {b} i j = trans (assoc n a b) (trans (cong (n +_) i) j)

module _ (Q : Queries) where
  open Queries Q
  open S.Serving Q reserving using () renaming (serve-one to serve-inner; at-the-cap to settle-all)

  private
    inner = D.Serving.serve-one Q reserving

  AllRight : S.Desk Q → Set
  AllRight = SR.AllRight Q

  number-at : Nat → S.Desk Q → Nat
  number-at n d = S.number-at Q n (SR.desk-in Q d)

  -- The commands of which nothing is left when their reply isn't sent.
  Undone : Command Q → Set
  Undone (tell _ (page _))     = ⊤
  Undone (open-text _ _ _ _ _) = ⊤
  Undone (tell _ (work _))     = ⊥
  Undone (tell _ (move-to _))  = ⊥
  Undone (text-of _)           = ⊥
  Undone (close _)             = ⊥

  ----------------------------------------------------------------------
  -- What CA27Q's desk does with one command

  private
    -- A page and an opening replay nothing.
    page-free : (q : Query) (first : Nat) (r : Request) (c : Client Answer) → charge (safely tree first q (page r) c) ≡ 0
    page-free q first r (client T C (replaying h m x)) = refl
    page-free q first r (client T C (ready h x)) with more-counted-in h r x
    ... | reply-in _ _ _ = refl
    page-free q first r (client T C is-refused)        = refl

    answered-free : (before : D.Table Q) (q : Query) (first I S N n : Nat) (behind : D.Table Q) (m : Guarded Answer) → R.replayed Q (D.Serving.answered-by Q reserving before q first I S N n behind m) ≡ charge m
    answered-free before q first I S N n behind (_ charging _ leaving client _ _ _) = refl

    inner-page-free : (n : Nat) (r : Request) (d : D.Desk Q) → R.replayed Q (inner (tell n (page r)) d) ≡ 0
    inner-page-free n r (D.desk C I S N hs) with D.look-up Q [] n hs
    ... | D.nowhere                            = refl
    ... | D.found before (held q first T z) behind = trans (answered-free before q first I S N n behind (safely tree first q (page r) (funded reserving T C z))) (page-free q first r (funded reserving T C z))

    entered-free : (q : Query) (first : Nat) (short : Bool) (c : Client Answer) (C I S N n : Nat) (hs : D.Table Q) → R.replayed Q (D.Serving.entered Q reserving q first short c C I S N n hs) ≡ 0
    entered-free q first true  (client _ _ _) C I S N n hs = refl
    entered-free q first false (client _ _ _) C I S N n hs = refl

    judged-free : (q : Query) (h : Keeping) (C I S N : Nat) (hs : D.Table Q) (n : Nat) (a : Admitted) → R.replayed Q (D.Serving.judged Q reserving q h C I S N hs n a) ≡ 0
    judged-free q h C I S N hs n (refused _)          = refl
    judged-free q h C I S N hs n (admitted first T) = entered-free q first (C < T) (begun tree first q h T C) C I S N n hs

    inner-open-free : (limit : Nat) (w : First) (q : Query) (h : Keeping) (s : List Symbol) (d : D.Desk Q) → R.replayed Q (inner (open-text limit w q h s) d) ≡ 0
    inner-open-free limit w q h s (D.desk C I zero N hs) = refl
    inner-open-free limit w q h s (D.desk C I (suc S) N hs) with within (smaller limit I) s
    ... | true  = judged-free q h C I S N hs (count Q s) (admit (smaller limit I) w (owner-of Q q) s)
    ... | false = refl

  free-if-undone : (c : Command Q) (d : S.Desk Q) → Undone c → SR.again Q (serve-inner c d) ≡ 0
  free-if-undone c@(tell n (page r))        (d with-pages P) u = trans (SR.Same-inside.same-again (SR.one-inside Q c d P)) (inner-page-free n (cut-to P r) d)
  free-if-undone c@(open-text limit w q h s) (d with-pages P) u = trans (SR.Same-inside.same-again (SR.one-inside Q c d P)) (inner-open-free limit w q h s d)

  -- The place of a search in the table, which isn't found before it.
  private
    Absent : Nat → D.Table Q → Set
    Absent n []             = ⊤
    Absent n ((m , _) ∷ hs) = ((m == n) ≡ false) × Absent n hs

    Place : Nat → D.Found Q → Set
    Place n D.nowhere          = ⊤
    Place n (D.found before _ _) = Absent n before

    place : (before : D.Table Q) (n : Nat) (hs : D.Table Q) → Absent n before → Place n (D.look-up Q before n hs)
    place before n []             a = tt
    place before n ((m , x) ∷ hs) a with m == n in e
    ... | true  = a
    ... | false = place ((m , x) ∷ before) n hs (e , a)

    itself : (n : Nat) → (n == n) ≡ true
    itself zero    = refl
    itself (suc n) = itself n

    at-front : (n : Nat) (x : Held Q) (hs : D.Table Q) → D.at Q n ((n , x) ∷ hs) ≡ just x
    at-front n x hs with n == n | itself n
    ... | .true | refl = refl

    at-past : (n : Nat) (before hs : D.Table Q) → Absent n before → D.at Q n (D.back-to Q before hs) ≡ D.at Q n hs
    at-past n []                 hs a       = refl
    at-past n ((m , x) ∷ before) hs (e , a) = trans (at-past n before ((m , x) ∷ hs) a) (skips e)
      where
      skips : (m == n) ≡ false → D.at Q n ((m , x) ∷ hs) ≡ D.at Q n hs
      skips e with m == n
      skips refl | .false = refl

    left : (x : Held Q) (C I S N n : Nat) (before behind : D.Table Q) → R.open-in Q (D.Serving.leaving-with Q reserving x C I S N n before behind) ≡ D.back-to Q before ((n , x) ∷ behind)
    left (held _ _ _ (replaying _ _ _)) C I S N n before behind = refl
    left (held _ _ _ (ready _ _))       C I S N n before behind = refl
    left (held _ _ _ is-refused)        C I S N n before behind = refl

  -- What an open search is, without what it holds: its query, first limit and number.
  Position : Set
  Position = Query × (Nat × Nat)

  whose : Maybe (Held Q) → Maybe Position
  whose (just (held q first T _)) = just (q , (first , T))
  whose nothing                   = nothing

  position : Nat → S.Desk Q → Maybe Position
  position n d = whose (D.at Q n (SR.open-now Q d))

  private
    position-in : Nat → D.Desk Q → Maybe Position
    position-in n d = whose (D.at Q n (R.open-in Q d))

    number-after : Guarded Answer → Nat
    number-after (_ charging _ leaving client T _ _) = T

    standing-after : Guarded Answer → Standing Answer
    standing-after (_ charging _ leaving client _ _ z) = z

    -- A replay or a move leaves the number as it was.
    Replays : Event → Set
    Replays (work _)    = ⊤
    Replays (move-to _) = ⊤
    Replays (page _)    = ⊥

    stays : (q : Query) (first : Nat) (e : Event) (T C : Nat) (z : Standing Answer) → Replays e → number-after (safely tree first q e (client T C z)) ≡ T
    stays q first (work w) T C (replaying h r x) u with walk h (granted w C (suc r)) x
    ... | came _    = refl
    ... | ran-out _ = refl
    stays q first (work w) T C (ready _ _)       u = refl
    stays q first (work w) T C is-refused        u = refl
    stays q first (move-to h) T C z u with G.declines G.while-able (move-to h) (client T C z)
    ... | true  = refl
    stays q first (move-to h) T C (replaying _ _ _) u | false = refl
    stays q first (move-to h) T C (ready _ _)       u | false = refl
    stays q first (move-to h) T C is-refused        u | false = refl

    told-table : (before : D.Table Q) (q : Query) (first I S N n : Nat) (behind : D.Table Q) (m : Guarded Answer)
               → R.open-in Q (R.next Q (D.Serving.answered-by Q reserving before q first I S N n behind m)) ≡ D.back-to Q before ((n , held q first (number-after m) (standing-after m)) ∷ behind)
    told-table before q first I S N n behind (_ charging _ leaving client T C z) = left (held q first T z) C I S N n before behind

    -- What a search is after a command for it.
    told-by : (e : Event) (C : Nat) → Held Q → Position
    told-by e C (held q first T z) = q , (first , number-after (safely tree first q e (client T (C + aside-for reserving z) z)))

    after-tell : (n : Nat) (e : Event) (d : D.Desk Q) {x : Held Q} → D.at Q n (R.open-in Q d) ≡ just x → position-in n (R.next Q (inner (tell n e) d)) ≡ just (told-by e (R.free-in Q d) x)
    after-tell n e (D.desk C I S N hs) i with D.look-up Q [] n hs | R.finds Q [] n hs | place [] n hs tt
    ... | D.nowhere                              | j     | _ = ⊥-elim (absurd (trans (sym j) i))
      where
      absurd : {x : Held Q} → nothing ≡ just x → ⊥
      absurd ()
    ... | D.found before y@(held q first T z) behind | j , _ | a = subst (λ x → position-in n (R.next Q (D.Serving.answered-by Q reserving before q first I S N n behind m)) ≡ just (told-by e C x)) (cong (R.one-in Q y) (trans (sym j) i)) now
      where
      m = safely tree first q e (funded reserving T C z)
      now : position-in n (R.next Q (D.Serving.answered-by Q reserving before q first I S N n behind m)) ≡ just (told-by e C y)
      now = trans (cong (λ hs → whose (D.at Q n hs)) (told-table before q first I S N n behind m))
              (trans (cong whose (trans (at-past n before _ a) (at-front n _ behind))) (cong (λ c → just (q , (first , number-after (safely tree first q e c)))) (R.funded-is T C z)))

  -- A page that CA27Q's desk serves takes the number of its search on by the new transitions
  -- that are charged for it.
  page-moves : (n : Nat) (r : Request) (d : S.Desk Q) {q : Query} {first T : Nat} → position n d ≡ just (q , (first , T))
             → position n (SR.next Q (serve-inner (tell n (page r)) d)) ≡ just (q , (first , T + SR.new Q (serve-inner (tell n (page r)) d)))
  page-moves n r (d with-pages P) i = by (D.at Q n (R.open-in Q d)) refl i
    where
    s = serve-inner (tell n (page r)) (d with-pages P)
    by : (x : Maybe (Held Q)) → D.at Q n (R.open-in Q d) ≡ x → {q : Query} {first T : Nat} → whose x ≡ just (q , (first , T)) → position n (SR.next Q s) ≡ just (q , (first , T + SR.new Q s))
    onward : Maybe Position → Maybe Position
    onward (just (q , (first , T))) = just (q , (first , T + SR.new Q s))
    onward nothing                  = nothing
    by nothing                    j ()
    by (just (held q first T z)) j i = flip-trans (cong onward i) (
      trans (cong (position-in n) (SR.Same-inside.same-desk (SR.one-inside Q (tell n (page r)) d P)))
        (trans (after-tell n (page (cut-to P r)) d j)
          (cong (λ m → just (q , (first , m))) (trans (paged T C′ z) (cong (T +_) (sym (snd (SR.page-seen Q n r d P j))))))))
      where
      C′ = R.free-in Q d + aside-for reserving z
      flip-trans : {x y z : Maybe Position} → y ≡ z → x ≡ y → x ≡ z
      flip-trans i j = trans j i
      paged : (T C : Nat) (z : Standing Answer) → number-after (safely tree first q (page (cut-to P r)) (client T C z)) ≡ T + H.gone T (shown-of (step tree first q (page (cut-to P r)) (client T C z)))
      paged T C z with step tree first q (page (cut-to P r)) (client T C z) | HR.step-number tree first q (page (cut-to P r)) T C z
      ... | _ costing _ then client _ _ _ | i = i

  ----------------------------------------------------------------------
  -- With a way of writing

  module _ (wire : S.Seen Q → List Symbol) (notice full : List Symbol) where
    open Sending Q wire notice full

    owed-in : S.Desk Q → Nat
    owed-in d = owed (table-of Q d)

    private
      equal-owed : {hs hs′ : D.Table Q} → hs ≡ hs′ → owed hs ≤ owed hs′
      equal-owed {hs} refl = ≤-refl (owed hs)

      owed-behind : (before hs hs′ : D.Table Q) → owed hs ≤ owed hs′ → owed (D.back-to Q before hs) ≤ owed (D.back-to Q before hs′)
      owed-behind []                 hs hs′ p = p
      owed-behind ((n , x) ∷ before) hs hs′ p = owed-behind before ((n , x) ∷ hs) ((n , x) ∷ hs′) (≤-both (for-one n x) (for-one n x) (owed hs) (owed hs′) (≤-refl (for-one n x)) p)

      tell-owes : (n : Nat) (e : Event) (d : D.Desk Q) → Replays e → owed (R.open-in Q (R.next Q (inner (tell n e) d))) ≤ owed (R.open-in Q d)
      tell-owes n e (D.desk C I S N hs) u with D.look-up Q [] n hs | R.finds Q [] n hs
      ... | D.nowhere                              | _        = ≤-refl (owed hs)
      ... | D.found before (held q first T z) behind | _ , refl =
        subst (λ hs → owed hs ≤ owed (D.back-to Q before ((n , held q first T z) ∷ behind))) (sym (told-table before q first I S N n behind m))
          (owed-behind before _ _ (subst (λ T′ → for-one n (held q first T′ (standing-after m)) + owed behind ≤ for-one n (held q first T z) + owed behind) (sym same) (≤-refl (for-one n (held q first T z) + owed behind))))
        where
        m = safely tree first q e (funded reserving T C z)
        same : number-after m ≡ T
        same = trans (cong (λ c → number-after (safely tree first q e c)) (R.funded-is T C z)) (stays q first e T (C + aside-for reserving z) z u)

      inner-owes : (c : Command Q) (d : D.Desk Q) → (Undone c → ⊥) → owed (R.open-in Q (R.next Q (inner c d))) ≤ owed (R.open-in Q d)
      inner-owes (tell n (page r))         d u = ⊥-elim (u tt)
      inner-owes (open-text _ _ _ _ _)     d u = ⊥-elim (u tt)
      inner-owes (tell n e@(work _))       d u = tell-owes n e d tt
      inner-owes (tell n e@(move-to _))    d u = tell-owes n e d tt
      inner-owes (text-of n) (D.desk C I S N hs) u with D.at Q n hs
      ... | just (held _ _ _ (replaying _ _ _)) = ≤-refl (owed hs)
      ... | just (held _ _ _ (ready _ _))       = ≤-refl (owed hs)
      ... | just (held _ _ _ is-refused)        = ≤-refl (owed hs)
      ... | nothing                             = ≤-refl (owed hs)
      inner-owes (close n) (D.desk C I S N hs) u with D.look-up Q [] n hs | R.finds Q [] n hs
      ... | D.nowhere                                | _        = ≤-refl (owed hs)
      ... | D.found before x@(held q first T z) behind | _ , refl = owed-behind before behind ((n , x) ∷ behind) (up-from (for-one n x) (owed behind))

      table-is : (d : S.Desk Q) → table-of Q d ≡ R.open-in Q (SR.desk-in Q d)
      table-is (D.desk _ _ _ _ _ with-pages _) = refl

      as-asked : (c : Command Q) (P : Nat) → (Undone c → ⊥) → SR.inside Q P c ≡ c
      as-asked (tell _ (page _))      P u = ⊥-elim (u tt)
      as-asked (tell _ (work _))      P u = refl
      as-asked (tell _ (move-to _))   P u = refl
      as-asked (open-text _ _ _ _ _)  P u = refl
      as-asked (text-of _)            P u = refl
      as-asked (close _)              P u = refl

      -- Only pages and openings can raise what is owed.
      owes : (c : Command Q) (d : S.Desk Q) → (Undone c → ⊥) → owed-in (SR.next Q (serve-inner c d)) ≤ owed-in d
      owes c (d@(D.desk _ _ _ _ _) with-pages P) u = subst (λ hs → owed hs ≤ owed (R.open-in Q d))
        (sym (trans (table-is (SR.next Q (serve-inner c (d with-pages P)))) (cong (R.open-in Q) (trans (SR.Same-inside.same-desk (SR.one-inside Q c d P)) (cong (λ c → R.next Q (inner c d)) (as-asked c P u))))))
        (inner-owes c d u)

    --------------------------------------------------------------------
    -- One command

    -- With the command c at the desk d and the room R. The numbers and the desk are always those of
    -- CA27Q's desk, but for the desk after `was-undone`.
    data Took (c : Command Q) (d : S.Desk Q) (R : Nat) : Served → Set where
      not-taken  : (R < length notice + owed-in d) ≡ true → Took c d R (shut d)
      was-sent   : let s = serve-inner c d ; w = length (wire (SR.sight Q s)) in
                   length notice + owed-in d ≤ R → w + owed-in (SR.next Q s) ≤ R
                 → Took c d R (passed (SR.sight Q s) again SR.again Q s new SR.new Q s reading SR.read Q s then (SR.next Q s with-room (R - w)))
      was-undone : let s = serve-inner c d in
                   length notice + owed-in d ≤ R → Undone c
                 → Took c d R (withheld again SR.again Q s new SR.new Q s reading SR.read Q s then (charged Q d (SR.new Q s) (SR.read Q s) with-room (R - length notice)))
      went-on    : let s = serve-inner c d in
                   length notice + owed-in d ≤ R → (Undone c → ⊥)
                 → Took c d R (withheld again SR.again Q s new SR.new Q s reading SR.read Q s then (SR.next Q s with-room (R - length notice)))

    private
      by-parts : Bool → Maybe (S.Desk Q) → (room : Nat) → S.Served Q → Served
      by-parts false old       R s = passed (SR.sight Q s) again SR.again Q s new SR.new Q s reading SR.read Q s then (SR.next Q s with-room (R - length (wire (SR.sight Q s))))
      by-parts true  (just d) R s = withheld again SR.again Q s new SR.new Q s reading SR.read Q s then (charged Q d (SR.new Q s) (SR.read Q s) with-room (R - length notice))
      by-parts true  nothing   R s = withheld again SR.again Q s new SR.new Q s reading SR.read Q s then (SR.next Q s with-room (R - length notice))

      in-parts : (old : Maybe (S.Desk Q)) (R : Nat) (s : S.Served Q) → by-parts (R < length (wire (SR.sight Q s)) + owed-in (SR.next Q s)) old R s ≡ taken old R s
      in-parts old R s@(seen o replaying _ adding _ reading _ leaving d) = by (R < length (wire o) + owed-in d) old
        where
        by : (b : Bool) (old : Maybe (S.Desk Q)) → by-parts b old R s ≡ settle b old R s
        by false old       = refl
        by true  (just _) = refl
        by true  nothing   = refl

      Comes-back : Command Q → S.Desk Q → Maybe (S.Desk Q) → Set
      Comes-back c d (just d′) = (d ≡ d′) × Undone c
      Comes-back c d nothing    = Undone c → ⊥

      took-by : (c : Command Q) (d : S.Desk Q) (R : Nat) (old : Maybe (S.Desk Q)) → Comes-back c d old → length notice + owed-in d ≤ R → Took c d R (taken old R (serve-inner c d))
      took-by c d R old k p = subst (Took c d R) (in-parts old R (serve-inner c d)) (by (R < length (wire (SR.sight Q (serve-inner c d))) + owed-in (SR.next Q (serve-inner c d))) refl old k)
        where
        by : (b : Bool) → (R < length (wire (SR.sight Q (serve-inner c d))) + owed-in (SR.next Q (serve-inner c d))) ≡ b → (old : Maybe (S.Desk Q)) → Comes-back c d old → Took c d R (by-parts b old R (serve-inner c d))
        by false e old      k          = was-sent p (not-less R (length (wire (SR.sight Q (serve-inner c d))) + owed-in (SR.next Q (serve-inner c d))) e)
        by true  e (just _) (refl , u) = was-undone p u
        by true  e nothing  u          = went-on p u

      unless-took : (b : Bool) (c : Command Q) (d : S.Desk Q) (R : Nat) → (R < length notice + owed-in d) ≡ b → Took c d R (unless b c d R)
      unless-took true  c                        d R e = not-taken e
      unless-took false c@(tell _ (page _))      d R e = took-by c d R (just d) (refl , tt)  (not-less R (length notice + owed-in d) e)
      unless-took false c@(tell _ (work _))      d R e = took-by c d R nothing   (λ u → u)   (not-less R (length notice + owed-in d) e)
      unless-took false c@(tell _ (move-to _))   d R e = took-by c d R nothing   (λ u → u)   (not-less R (length notice + owed-in d) e)
      unless-took false c@(open-text _ _ _ _ _)  d R e = took-by c d R (just d) (refl , tt)  (not-less R (length notice + owed-in d) e)
      unless-took false c@(text-of _)            d R e = took-by c d R nothing   (λ u → u)   (not-less R (length notice + owed-in d) e)
      unless-took false c@(close _)              d R e = took-by c d R nothing   (λ u → u)   (not-less R (length notice + owed-in d) e)

    took : (c : Command Q) (d : S.Desk Q) (R : Nat) → Took c d R (serve-one c (d with-room R))
    took c d R = unless-took _ c d R refl

    private
      reply-to : Command Q → S.Desk Q → (room : Nat) → Served
      reply-to c d R = by-parts false nothing R (serve-inner c d)

      Fits : Command Q → S.Desk Q → (room : Nat) → Set
      Fits c d R = length (wire (SR.sight Q (serve-inner c d))) + owed-in (SR.next Q (serve-inner c d)) ≤ R

      opens : (c : Command Q) (d : S.Desk Q) (R : Nat) (old : Maybe (S.Desk Q)) → Fits c d R → taken old R (serve-inner c d) ≡ reply-to c d R
      opens c d R old q = trans (sym (in-parts old R (serve-inner c d))) (cong (λ b → by-parts b old R (serve-inner c d)) (not-below R (length (wire (SR.sight Q (serve-inner c d))) + owed-in (SR.next Q (serve-inner c d))) q))

      opens-by : (c : Command Q) (d : S.Desk Q) (R : Nat) → Fits c d R → unless false c d R ≡ reply-to c d R
      opens-by c@(tell _ (page _))      d R q = opens c d R (just d) q
      opens-by c@(tell _ (work _))      d R q = opens c d R nothing q
      opens-by c@(tell _ (move-to _))   d R q = opens c d R nothing q
      opens-by c@(open-text _ _ _ _ _)  d R q = opens c d R (just d) q
      opens-by c@(text-of _)            d R q = opens c d R nothing q
      opens-by c@(close _)              d R q = opens c d R nothing q

    -- A reply that fits is sent, and is that of CA27Q's desk.
    sent-if-fits : (c : Command Q) (d : S.Desk Q) (R : Nat) → let s = serve-inner c d ; w = length (wire (SR.sight Q s)) in
                   length notice + owed-in d ≤ R → w + owed-in (SR.next Q s) ≤ R
                 → serve-one c (d with-room R) ≡ (passed (SR.sight Q s) again SR.again Q s new SR.new Q s reading SR.read Q s then (SR.next Q s with-room (R - w)))
    sent-if-fits c d R p q = trans (cong (λ b → unless b c d R) (not-below R (length notice + owed-in d) p)) (opens-by c d R q)

    --------------------------------------------------------------------
    -- After a command

    shown-in : Served → Maybe (Shows Q)
    shown-in (shut _)                            = nothing
    shown-in (o again _ new _ reading _ then _) = just o

    tried-in : Served → Nat
    tried-in (shut _)                            = 0
    tried-in (_ again _ new a reading _ then _) = a

    desk-after : Served → S.Desk Q
    desk-after (shut d)                                         = d
    desk-after (_ again _ new _ reading _ then (d with-room _)) = d

    private
      absurd : {x y : Shows Q} → just x ≡ just y → x ≡ y
      absurd {x} = cong (by x)
        where
        by : Shows Q → Maybe (Shows Q) → Shows Q
        by x (just y) = y
        by x nothing  = x

      not-both : {o : S.Seen Q} → passed o ≡ withheld → ⊥
      not-both ()

      same-table : (d : S.Desk Q) (a i : Nat) → SR.open-now Q (charged Q d a i) ≡ SR.open-now Q d
      same-table (D.desk _ _ _ _ _ with-pages _) a i = refl

      table-now : (d : S.Desk Q) → table-of Q d ≡ SR.open-now Q d
      table-now (D.desk _ _ _ _ _ with-pages _) = refl

      same-owed : (d : S.Desk Q) (a i : Nat) → owed-in (charged Q d a i) ≡ owed-in d
      same-owed (D.desk _ _ _ _ _ with-pages _) a i = refl

    -- After a notice for a page or an opening, all searches are as they were, what they hold with them.
    undone : (c : Command Q) (d : S.Desk Q) (R : Nat) → Undone c → shown-in (serve-one c (d with-room R)) ≡ just withheld → SR.open-now Q (desk-after (serve-one c (d with-room R))) ≡ SR.open-now Q d
    undone c d R u = by (serve-one c (d with-room R)) (took c d R)
      where
      by : (t : Served) → Took c d R t → shown-in t ≡ just withheld → SR.open-now Q (desk-after t) ≡ SR.open-now Q d
      by _ (not-taken _)    ()
      by _ (was-sent _ _)   e = ⊥-elim (not-both (absurd e))
      by _ (was-undone _ _) e = same-table d _ _
      by _ (went-on _ v)    e = ⊥-elim (v u)

    -- A page that was sent takes the number on by the transitions that it is charged with. One
    -- that wasn't sent is charged too, and leaves the number.
    number-goes-on : (n : Nat) (r : Request) (d : S.Desk Q) (R : Nat) {q : Query} {first T : Nat} → position n d ≡ just (q , (first , T))
                   → let t = serve-one (tell n (page r)) (d with-room R) in
                     ((o : S.Seen Q) → shown-in t ≡ just (passed o) → position n (desk-after t) ≡ just (q , (first , T + tried-in t)))
                     × (shown-in t ≡ just withheld → position n (desk-after t) ≡ just (q , (first , T)))
    number-goes-on n r d R {q} {first} {T} i = by (serve-one c (d with-room R)) (took c d R)
      where
      c = tell n (page r)
      by : (t : Served) → Took c d R t → ((o : S.Seen Q) → shown-in t ≡ just (passed o) → position n (desk-after t) ≡ just (q , (first , T + tried-in t)))
                                       × (shown-in t ≡ just withheld → position n (desk-after t) ≡ just (q , (first , T)))
      by _ (not-taken _)    = (λ _ ()) , λ ()
      by _ (was-sent _ _)   = (λ _ _ → page-moves n r d i) , λ e → ⊥-elim (not-both (absurd e))
      by _ (was-undone _ _) = (λ _ e → ⊥-elim (not-both (sym (absurd e)))) , λ _ → trans (cong (λ hs → whose (D.at Q n hs)) (same-table d _ _)) i
      by _ (went-on _ v)    = ⊥-elim (v tt)

    -- The answers that are sent are those of the search that never stopped, from the number on.
    pages-right : (n : Nat) (r : Request) (d : D.Desk Q) (P R : Nat) {q : Query} {first T : Nat} {z : Standing Answer} → R.AllRight Q (R.open-in Q d) → D.at Q n (R.open-in Q d) ≡ just (held q first T z)
                → {o : S.Seen Q} {vs : List Answer} {T₁ : Nat} → shown-in (serve-one (tell n (page r)) (d with-pages P with-room R)) ≡ just (passed o) → SR.answers-of Q o ≡ just (vs , T₁)
                → (vs ≡ fst (more (cut-to P r) (left-after first (tree q) T))) × (T ≤ all-of-it first (tree q))
    pages-right n r d P R {q} {first} {T} f i {o} {vs} {T₁} = by (serve-one c (d with-pages P with-room R)) (took c (d with-pages P) R)
      where
      c = tell n (page r)
      seen-of : Shows Q → S.Seen Q
      seen-of (passed o)  = o
      seen-of withheld    = o
      seen-of out-of-room = o
      by : (t : Served) → Took c (d with-pages P) R t → shown-in t ≡ just (passed o) → SR.answers-of Q o ≡ just (vs , T₁) → (vs ≡ fst (more (cut-to P r) (left-after first (tree q) T))) × (T ≤ all-of-it first (tree q))
      by _ (not-taken _)    ()
      by _ (was-sent _ _)   e j = SR.pages-right Q n r d P f i (trans (cong (SR.answers-of Q) (cong seen-of (absurd e))) j)
      by _ (was-undone _ _) e j = ⊥-elim (not-both (sym (absurd e)))
      by _ (went-on _ v)    e j = ⊥-elim (v tt)

    --------------------------------------------------------------------
    -- The last frames

    -- They are those of CA27Q: a text for each number that the search has.
    data Last-frames (d : S.Desk Q) : List (Line Q) → Set where
      frames : {why : Shows Q} {ls : List (S.Line Q)} → SR.Each Q (table-of Q d) ls → Last-frames d ((why , (0 , (0 , 0))) ∷ as-lines ls)

    last-frames : (why : Shows Q) (d : S.Desk Q) → AllRight d → Last-frames d (closing why d)
    last-frames why (D.desk C _ _ _ hs with-pages _) f = frames (SR.at-cap Q C hs f)

    size : List (Line Q) → Nat
    size ls = length (sent ls)

    private
      each-fits : {hs : D.Table Q} {ls : List (S.Line Q)} → SR.Each Q hs ls → for-end + size (as-lines ls) ≤ owed hs
      each-fits SR.[] = subst (_≤ for-end) (sym (+-zero for-end)) (≤-refl for-end)
      each-fits (SR.each {n} {q} {first} {T} {z} {hs} {l} {m} {ls} c _ e) =
        subst (_≤ for-one n (held q first T z) + owed hs)
          (trans (sym (assoc w for-end _)) (trans (cong (_+ size (as-lines ls)) (comm w for-end)) (trans (assoc for-end w _) (cong (for-end +_) (sym (length-++ (wire (S.at-the-end n l)) _))))))
          (≤-both w (for-one n (held q first T z)) (for-end + size (as-lines ls)) (owed hs) (by c) (each-fits e))
        where
        w = length (wire (S.at-the-end n l))
        comm : (a b : Nat) → a + b ≡ b + a
        comm zero    b = sym (+-zero b)
        comm (suc a) b = trans (cong suc (comm a b)) (sym (+-suc b a))
        by : {l : S.Last Q} → SR.Checkpoint Q q first T l → length (wire (S.at-the-end n l)) ≤ for-one n (held q first T z)
        by (SR.has-text _) = fst (larger-both (length (wire (S.at-the-end n (its-text (save (owner-of Q q) first T))))) (length (wire (S.at-the-end n wrong-number))))
        by (SR.is-wrong _) = snd (larger-both (length (wire (S.at-the-end n (its-text (save (owner-of Q q) first T))))) (length (wire (S.at-the-end n wrong-number))))

    -- The two words with which the last frames begin.
    data Ends : Shows Q → Set where
      by-commands : Ends (passed (S.passed D.out-of-commands))
      by-room     : Ends out-of-room

    all-again all-new all-read : List (Line Q) → Nat
    all-again []                         = 0
    all-again ((_ , (n , _)) ∷ ls)       = n + all-again ls
    all-new   []                         = 0
    all-new   ((_ , (_ , (n , _))) ∷ ls) = n + all-new ls
    all-read  []                         = 0
    all-read  ((_ , (_ , (_ , n))) ∷ ls) = n + all-read ls

    -- What the last frames cost at most, all of it promised before: replays that were set aside, a
    -- line for each search, the room that is owed, and no new work.
    record Cap-bounded (d : S.Desk Q) (ls : List (Line Q)) : Set where
      field
        replays : all-again ls ≤ R.aside Q (table-of Q d)
        news    : all-new ls ≡ 0
        reads   : all-read ls ≡ 0
        lines   : length ls ≡ suc (length (table-of Q d))
        symbols : size ls ≤ owed-in d

    cap-bounded : {why : Shows Q} → Ends why → (d : S.Desk Q) → AllRight d → Cap-bounded d (closing why d)
    cap-bounded {why} w d f = by (closing why d) refl (last-frames why d f)
      where
      again-in : {hs : D.Table Q} {ls : List (S.Line Q)} → SR.Each Q hs ls → all-again (as-lines ls) ≤ R.aside Q hs
      again-in SR.[] = tt
      again-in (SR.each {z = z} {hs = hs} {m = m} {ls = ls} _ p e) = ≤-both m (aside-for reserving z) (all-again (as-lines ls)) (R.aside Q hs) p (again-in e)
      rest-in : {hs : D.Table Q} {ls : List (S.Line Q)} → SR.Each Q hs ls → (all-new (as-lines ls) ≡ 0) × ((all-read (as-lines ls) ≡ 0) × (length (as-lines ls) ≡ length hs))
      rest-in SR.[]              = refl , (refl , refl)
      rest-in (SR.each _ _ e) = let a , (b , c) = rest-in e in a , (b , cong suc c)
      word : {why : Shows Q} → Ends why → length (written why) ≤ for-end
      word by-commands = fst (larger-both (length (wire (S.passed D.out-of-commands))) (length full))
      word by-room     = snd (larger-both (length (wire (S.passed D.out-of-commands))) (length full))
      first-word : List (Line Q) → Shows Q
      first-word ((o , _) ∷ _) = o
      first-word []            = withheld
      is-first : (d : S.Desk Q) → first-word (closing why d) ≡ why
      is-first (D.desk _ _ _ _ _ with-pages _) = refl
      by : (ls : List (Line Q)) → closing why d ≡ ls → Last-frames d ls → Cap-bounded d ls
      by _ i (frames {why′} {ls} e) = let a , (b , c) = rest-in e in record
        { replays = again-in e ; news = a ; reads = b ; lines = cong suc c
        ; symbols = subst (_≤ owed-in d) (sym (length-++ (written why′) _)) (≤-trans (length (written why′) + size (as-lines ls)) (for-end + size (as-lines ls)) (owed-in d)
                      (≤-both (length (written why′)) for-end (size (as-lines ls)) (size (as-lines ls)) (subst (λ o → length (written o) ≤ for-end) (trans (sym (is-first d)) (cong first-word i)) (word w)) (≤-refl (size (as-lines ls)))) (each-fits e)) }

    --------------------------------------------------------------------
    -- All that a caller does

    -- How a run ends.
    data Ending : Set where
      was-done no-commands no-room : Ending

    -- The desk when the last command has been served, the lines up to there, and those after.
    after-all : (m : Nat) → Caller Q → S.Desk Q → (room : Nat) → S.Desk Q
    after-one : (m : Nat) → (Shows Q → Caller Q) → Served → S.Desk Q
    after-all m       done      d R = d
    after-all zero    (ask _ _) d R = d
    after-all (suc m) (ask c k) d R = after-one m k (serve-one c (d with-room R))
    after-one m k (shut d)                                          = d
    after-one m k (o again _ new _ reading _ then (d with-room R)) = after-all m (k o) d R

    before : (m : Nat) → Caller Q → S.Desk Q → (room : Nat) → List (Line Q)
    from-one : (m : Nat) → (Shows Q → Caller Q) → Served → List (Line Q)
    before m       done      d R = []
    before zero    (ask _ _) d R = []
    before (suc m) (ask c k) d R = from-one m k (serve-one c (d with-room R))
    from-one m k (shut d)                                          = []
    from-one m k (o again n new a reading i then (d with-room R)) = (o , (n , (a , i))) ∷ before m (k o) d R

    ending : (m : Nat) → Caller Q → S.Desk Q → (room : Nat) → Ending
    end-one : (m : Nat) → (Shows Q → Caller Q) → Served → Ending
    ending m       done      d R = was-done
    ending zero    (ask _ _) d R = no-commands
    ending (suc m) (ask c k) d R = end-one m k (serve-one c (d with-room R))
    end-one m k (shut d)                                          = no-room
    end-one m k (o again _ new _ reading _ then (d with-room R)) = ending m (k o) d R

    at-last : Ending → S.Desk Q → List (Line Q)
    at-last was-done    d = []
    at-last no-commands d = closing (passed (S.passed D.out-of-commands)) d
    at-last no-room     d = closing out-of-room d

    in-two : (m : Nat) (k : Caller Q) (d : S.Desk Q) (R : Nat) → serve m k (d with-room R) ≡ before m k d R ++ at-last (ending m k d R) (after-all m k d R)
    in-two m       done      d R = refl
    in-two zero    (ask _ _) d R = refl
    in-two (suc m) (ask c k) d R = by (serve-one c (d with-room R))
      where
      by : (t : Served) → serve-then m k t ≡ from-one m k t ++ at-last (end-one m k t) (after-one m k t)
      by (shut d)                                          = refl
      by (o again n new a reading i then (d with-room R)) = cong (_ ∷_) (in-two m (k o) d R)

    record Balances (d : S.Desk Q) (ls : List (Line Q)) (d′ : S.Desk Q) : Set where
      constructor balanced
      field
        credit    : all-again ls + SR.credit-in Q d′ ≡ SR.credit-in Q d
        allowance : all-new ls + SR.allowance-in Q d′ ≡ SR.allowance-in Q d
        input     : all-read ls + SR.input-in Q d′ ≡ SR.input-in Q d
        slots     : SR.slots-in Q d′ ≡ SR.slots-in Q d
        right     : AllRight d′

    private
      -- One command, whatever becomes of its reply.
      comes-to : (c : Command Q) (d : S.Desk Q) → Undone c → AllRight d → let s = serve-inner c d ; d′ = charged Q d (SR.new Q s) (SR.read Q s) in
                 (SR.again Q s + SR.credit-in Q d′ ≡ SR.credit-in Q d) × ((SR.new Q s + SR.allowance-in Q d′ ≡ SR.allowance-in Q d) × ((SR.read Q s + SR.input-in Q d′ ≡ SR.input-in Q d) × ((SR.slots-in Q d′ ≡ SR.slots-in Q d) × AllRight d′)))
      comes-to c d@(d′@(D.desk C I S N hs) with-pages P) u f =
        let k = SR.step-kept Q c d f ; s = serve-inner c d in
        cong (_+ SR.credit-in Q d) (free-if-undone c d u)
        , (and-rest (SR.new Q s) P (SR.new-within Q c d′ P)
        , (and-rest (SR.read Q s) I (subst (SR.read Q s ≤_) (SR.Kept.input-kept k) (up-to (SR.read Q s) _)) , (refl , f)))

    balances : (m : Nat) (k : Caller Q) (d : S.Desk Q) (R : Nat) → AllRight d → Balances d (before m k d R) (after-all m k d R)
    balances m       done      d R f = balanced refl refl refl refl f
    balances zero    (ask _ _) d R f = balanced refl refl refl refl f
    balances (suc m) (ask c k) d R f = by (serve-one c (d with-room R)) (took c d R)
      where
      kept = SR.step-kept Q c d f
      adds : {o : Shows Q} {n a i R′ : Nat} {d₁ : S.Desk Q} → n + SR.credit-in Q d₁ ≡ SR.credit-in Q d → a + SR.allowance-in Q d₁ ≡ SR.allowance-in Q d → i + SR.input-in Q d₁ ≡ SR.input-in Q d → SR.slots-in Q d₁ ≡ SR.slots-in Q d → AllRight d₁
           → let t = o again n new a reading i then (d₁ with-room R′) in Balances d (from-one m k t) (after-one m k t)
      adds {o} {n} {a} {i} {R′} {d₁} C P I S g = let balanced C′ P′ I′ S′ g′ = balances m (k o) d₁ R′ g in balanced (joined n C′ C) (joined a P′ P) (joined i I′ I) (trans S′ S) g′
      by : (t : Served) → Took c d R t → Balances d (from-one m k t) (after-one m k t)
      by _ (not-taken _)    = balanced refl refl refl refl f
      by _ (was-sent _ _)   = adds (SR.Kept.credit-kept kept) (SR.Kept.allowance-kept kept) (SR.Kept.input-kept kept) (SR.Kept.slots-kept kept) (SR.Kept.still-right kept)
      by _ (went-on _ _)    = adds (SR.Kept.credit-kept kept) (SR.Kept.allowance-kept kept) (SR.Kept.input-kept kept) (SR.Kept.slots-kept kept) (SR.Kept.still-right kept)
      by _ (was-undone _ u) = let C , (P , (I , (S , g))) = comes-to c d u f in adds C P I S g

    -- Every search that is open when the commands or the room run out has its frame.
    recovered : (m : Nat) (k : Caller Q) (d : S.Desk Q) (R : Nat) → AllRight d → (ending m k d R ≡ was-done) ⊎ Last-frames (after-all m k d R) (at-last (ending m k d R) (after-all m k d R))
    recovered m k d R f with ending m k d R
    ... | was-done    = inl refl
    ... | no-commands = inr (last-frames _ (after-all m k d R) (Balances.right (balances m k d R f)))
    ... | no-room     = inr (last-frames _ (after-all m k d R) (Balances.right (balances m k d R f)))

    --------------------------------------------------------------------
    -- The room

    within-room : (m : Nat) (k : Caller Q) (d : S.Desk Q) (R : Nat) → AllRight d → owed-in d ≤ R → size (serve m k (d with-room R)) ≤ R
    within-room m       done      d R f p = tt
    within-room zero    (ask _ _) d R f p = ≤-trans (size (closing (passed (S.passed D.out-of-commands)) d)) (owed-in d) R (Cap-bounded.symbols (cap-bounded by-commands d f)) p
    within-room (suc m) (ask c k) d R f p = by (serve-one c (d with-room R)) (took c d R)
      where
      on : (w : List Symbol) {o : Shows Q} (d₁ : S.Desk Q) → AllRight d₁ → length w + owed-in d₁ ≤ R → length (w ++ sent (serve m (k o) (d₁ with-room (R - length w)))) ≤ R
      on w {o} d₁ g q = subst (_≤ R) (sym (length-++ w _)) (subst (length w + size (serve m (k o) (d₁ with-room (R - length w))) ≤_) (and-rest (length w) R (≤-trans (length w) (length w + owed-in d₁) R (up-to (length w) (owed-in d₁)) q))
        (≤-both (length w) (length w) _ (R - length w) (≤-refl (length w)) (within-room m (k o) d₁ (R - length w) g (rest-covered (length w) (owed-in d₁) R q))))
      by : (t : Served) → Took c d R t → size (serve-then m k t) ≤ R
      by _ (not-taken _)    = ≤-trans (size (closing out-of-room d)) (owed-in d) R (Cap-bounded.symbols (cap-bounded by-room d f)) p
      by _ (was-sent _ q)   = on (wire _) _ (SR.Kept.still-right (SR.step-kept Q c d f)) q
      by _ (was-undone q u) = on notice _ (snd (snd (snd (snd (comes-to c d u f))))) (subst (λ n → length notice + n ≤ R) (sym (same-owed d _ _)) q)
      by _ (went-on q v)    = on notice _ (SR.Kept.still-right (SR.step-kept Q c d f)) (≤-trans (length notice + owed-in (SR.next Q (serve-inner c d))) (length notice + owed-in d) R (≤-both (length notice) (length notice) (owed-in (SR.next Q (serve-inner c d))) (owed-in d) (≤-refl (length notice)) (owes c d v)) q)

    record Limits (m C P R I S : Nat) (ls : List (Line Q)) : Set where
      field
        replays : all-again ls ≤ C
        news    : all-new ls ≤ P
        symbols : all-read ls ≤ I
        lines   : length ls ≤ m + suc S
        room    : size ls ≤ R

    private
      sum-both : (f : Line Q → Nat) (g : List (Line Q) → Nat) → g [] ≡ 0 → ((l : Line Q) (ls : List (Line Q)) → g (l ∷ ls) ≡ f l + g ls) → (xs ys : List (Line Q)) → g (xs ++ ys) ≡ g xs + g ys
      sum-both f g z s []       ys = cong (_+ g ys) (sym z)
      sum-both f g z s (x ∷ xs) ys = trans (s x (xs ++ ys)) (trans (cong (f x +_) (sum-both f g z s xs ys)) (trans (sym (assoc (f x) (g xs) (g ys))) (cong (_+ g ys) (sym (s x xs)))))

      few-before : (m : Nat) (k : Caller Q) (d : S.Desk Q) (R : Nat) → length (before m k d R) ≤ m
      few-one : (m : Nat) (k : Shows Q → Caller Q) (t : Served) → length (from-one m k t) ≤ suc m
      few-before m       done      d R = tt
      few-before zero    (ask _ _) d R = tt
      few-before (suc m) (ask c k) d R = few-one m k (serve-one c (d with-room R))
      few-one m k (shut _)                                          = tt
      few-one m k (o again _ new _ reading _ then (d with-room R)) = few-before m (k o) d R

      Costs-in : S.Desk Q → List (Line Q) → Set
      Costs-in d ls = (all-again ls ≤ SR.credit-in Q d) × ((all-new ls ≡ 0) × ((all-read ls ≡ 0) × (length ls ≤ suc (SR.slots-in Q d))))

      costs-in : (d : S.Desk Q) {ls : List (Line Q)} → Cap-bounded d ls → Costs-in d ls
      costs-in (D.desk C I S N hs with-pages P) {ls} b = ≤-trans (all-again ls) (R.aside Q hs) (C + R.aside Q hs) (Cap-bounded.replays b) (up-from C (R.aside Q hs))
        , (Cap-bounded.news b , (Cap-bounded.reads b , subst (_≤ suc (S + length hs)) (sym (Cap-bounded.lines b)) (up-from S (length hs))))

      -- The costs of the last lines, with a caller that is done too.
      last-costs : (e : Ending) (d : S.Desk Q) → AllRight d → Costs-in d (at-last e d)
      last-costs was-done    d f = tt , (refl , (refl , tt))
      last-costs no-commands d f = costs-in d (cap-bounded by-commands d f)
      last-costs no-room     d f = costs-in d (cap-bounded by-room d f)

    -- Everything, with the opening of the desk. A room for which no desk is opened is a case like
    -- the others.
    limits : (m C P R I S : Nat) (k : Caller Q) → Limits m C P R I S (all-lines m k (start C P R I S))
    limits m C P R I S k with R < for-end in e
    ... | true with R < length notice in e′
    ...   | true  = record { replays = tt ; news = tt ; symbols = tt ; lines = tt ; room = tt }
    ...   | false = record { replays = tt ; news = tt ; symbols = tt ; lines = subst (1 ≤_) (sym (+-suc m S)) tt
                           ; room = subst (_≤ R) (sym (trans (length-++ notice []) (+-zero _))) (not-less R (length notice) e′) }
    limits m C P R I S k | false = record
      { replays = subst₂ (sym (trans (cong all-again two) (sum-both _ all-again refl (λ _ _ → refl) xs ys))) (trans (Balances.credit b) (+-zero C)) (≤-both (all-again xs) (all-again xs) (all-again ys) (SR.credit-in Q d′) (≤-refl (all-again xs)) (fst c))
      ; news    = subst₂ (sym (trans (cong all-new two) (trans (sum-both _ all-new refl (λ _ _ → refl) xs ys) (trans (cong (all-new xs +_) (fst (snd c))) (+-zero _))))) (Balances.allowance b) (up-to (all-new xs) (SR.allowance-in Q d′))
      ; symbols = subst₂ (sym (trans (cong all-read two) (trans (sum-both _ all-read refl (λ _ _ → refl) xs ys) (trans (cong (all-read xs +_) (fst (snd (snd c)))) (+-zero _))))) (Balances.input b) (up-to (all-read xs) (SR.input-in Q d′))
      ; lines   = subst (_≤ m + suc S) (sym (trans (cong length two) (sum-both (λ _ → 1) length refl (λ _ _ → refl) xs ys))) (≤-both (length xs) m (length ys) (suc S) (few-before m k d R) (subst (λ n → length ys ≤ suc n) (trans (Balances.slots b) (+-zero S)) (snd (snd (snd c)))))
      ; room    = within-room m k d R tt (not-less R for-end e)
      }
      where
      d   = S.opening-desk Q C P I S
      d′  = after-all m k d R
      xs  = before m k d R
      ys  = at-last (ending m k d R) d′
      two = in-two m k d R
      b   = balances m k d R tt
      c   = last-costs (ending m k d R) d′ (Balances.right b)
      subst₂ : {a b c d : Nat} → a ≡ b → c ≡ d → a ≤ c → b ≤ d
      subst₂ refl refl x = x

    --------------------------------------------------------------------
    -- Beside CA27Q's desk

    -- The same caller. It has only CA27Q's words, and stops when it gets another.
    as-before : S.Caller Q → Caller Q
    goes-on   : (S.Seen Q → S.Caller Q) → Shows Q → Caller Q
    as-before S.done      = done
    as-before (S.ask c k) = ask c (goes-on k)
    goes-on k (passed o)  = as-before (k o)
    goes-on k withheld    = done
    goes-on k out-of-room = done

    All-sent : List (Line Q) → Set
    All-sent []                      = ⊤
    All-sent ((passed _    , _) ∷ ls) = All-sent ls
    All-sent ((withheld    , _) ∷ ls) = ⊥
    All-sent ((out-of-room , _) ∷ ls) = ⊥

    -- If every reply was sent, everything is as at that desk, the last frames too.
    agrees : (m : Nat) (k : S.Caller Q) (d : S.Desk Q) (R : Nat) → All-sent (serve m (as-before k) (d with-room R)) → serve m (as-before k) (d with-room R) ≡ as-lines (S.serve Q reserving m k d)
    agrees m       S.done      d R a = refl
    agrees zero    (S.ask _ _) (D.desk _ _ _ _ _ with-pages _) R a = refl
    agrees (suc m) (S.ask c k) d R a = by (serve-one c (d with-room R)) (took c d R) a
      where
      s  = serve-inner c d
      outer : (s : S.Served Q) → S.serve-then Q reserving m k s ≡ (SR.sight Q s , (SR.again Q s , (SR.new Q s , SR.read Q s))) ∷ S.serve Q reserving m (k (SR.sight Q s)) (SR.next Q s)
      outer (seen _ replaying _ adding _ reading _ leaving _) = refl
      by : (t : Served) → Took c d R t → All-sent (serve-then m (goes-on k) t) → serve-then m (goes-on k) t ≡ as-lines (S.serve-then Q reserving m k s)
      by _ (not-taken _)    a = ⊥-elim (shut-not d a)
        where
        shut-not : (d : S.Desk Q) → All-sent (closing out-of-room d) → ⊥
        shut-not (D.desk _ _ _ _ _ with-pages _) ()
      by _ (was-sent _ _)   a = trans (cong (_ ∷_) (agrees m (k (SR.sight Q s)) (SR.next Q s) _ a)) (cong as-lines (sym (outer s)))
      by _ (was-undone _ _) ()
      by _ (went-on _ _)    ()
