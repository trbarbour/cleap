{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38T, the transcript of one search by one owner, in any number of processes.
--
-- `says` is what one command of CA37T.Owner displays, and `output` its characters. `History` is what
-- there is after any commands and any stops: a command may end after any character, and then
-- CA38T.Recover finds the number, and CA38I.Resume begins again with it. What isn't a line is taken
-- off the transcript.
--
--   `recovers`     after a stop at any character the transcript is accepted. All complete lines are
--                  kept, and no more. So a true transcript is never refused;
--   `its-rows`     the rows in the transcript are, in order, those of one search that never stopped;
--   `its-end`      and so are its last status and its last number, and the latest text has that number.
--
-- Supplied from outside: the query, the first limit and the old layout, which `History` has as its
-- parameters, the layout `l`, and that nobody else wrote or changed the transcript.
module CA38T.Recorded where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (cut; answers; status; exhausted; _≤_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_-_; _<_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request)
open import CA11J.RoundsStores using (Keeping; list; SessionIn; state-in; by-rounds-in)
open import CA21A.Counting using (ReplyIn; reply-in; more-counted-in)
open import CA21D.Checking using (smaller)
open import CA22B.Text using (Symbol; same; same-itself; itself)
open import CA22M.Client using (Client; checking; ready; refused; Event; allow; page; move-to; Shown; answered; there; missing; no-such-number; client; settled; called; verdict)
open import CA35I.Whole using (rows; last-status; last-number; lines-of; end-of; text-in; whole)
open import CA36I.Layouts using (Layout; Row)
open import CA36I.Envelope
open import CA36I.EnvelopeRight using (look-sealed; look-saved)
open import CA36J.Stops
open import CA37I.Handing
open import CA37I.Releases using (Honest; refuses; declares; same-are)
open import CA37J.Owner using (Held; nothing-yet; holding; Command; command; is-latest)
open import CA37J.OwnerRight using (starts)
open import CA37T.Owner
open import CA37T.OwnerRight
open import CA38I.Between using (Mirrors; mirrors-one; after-part; part-is)
open import CA38I.Resume
open import CA38I.Through using (Way; asks; through; way; way-if; way-opened; way-handed; perform-is; events-of; Opening; from-start; from-text; Stores; as-it-is; ask; lines-shown; shorter) renaming (stored to storing; refuses to says-why; sealed-in to in-envelope)
open import CA38J.Lines as L hiding (refused; not-opened; not-latest)
open import CA38J.LinesRight using (Inside; Cut; cut-after; cut-anywhere; then-rest)
open import CA38T.Growing using (no-more-rows)
open import CA38T.Recover
open import Saved.Header using (as-stored; admit; admitted; save)
open import Saved.HeaderRight using (only-own; one-text)
open import Saved.Opening using (Queries; Running; _with-first_; Stepped; _and_; opened; handle; text-of; open-text; owner-of; from-the-start) renaming (refused to isn't-opened)
open import Saved.Replies using (Told; ends-with; _then_; told; judged; Reply; reply; run-on) renaming (refused to reply-refused)

private
  over : {A : Set} (as bs cs : List A) → (as ++ bs) ++ cs ≡ as ++ (bs ++ cs)
  over []       bs cs = refl
  over (a ∷ as) bs cs = cong (a ∷_) (over as bs cs)

  same-after : {A : Set} (as : List A) {bs cs : List A} → as ++ bs ≡ as ++ cs → bs ≡ cs
  same-after []       e = e
  same-after (a ∷ as) e = same-after as (cong (λ { [] → [] ; (_ ∷ xs) → xs }) e)

  either-true : (b : Bool) {c : Bool} → c ≡ true → either-one b c ≡ true
  either-true true  e = refl
  either-true false e = e

  fits : (n a b : Nat) → a ≤ b → (n + a < suc (n + b)) ≡ true
  fits (suc n) a       b       p = fits n a b p
  fits zero    zero    b       p = refl
  fits zero    (suc a) (suc b) p = fits zero a b p
  fits zero    (suc a) zero    ()

  just-is : {A : Set} {a b : A} → just a ≡ just b → a ≡ b
  just-is {a = a} e = cong (λ { (just c) → c ; nothing → a }) e

  up-to-is : {n m : Nat} → up-to n ≡ up-to m → n ≡ m
  up-to-is {n} e = cong (λ { (up-to k) → k ; (bad _) → n }) e

screen-over : (ss ts : List Said) → on-the-screen (ss ++ ts) ≡ on-the-screen ss ++ on-the-screen ts
screen-over []              ts = refl
screen-over (line o ∷ ss)   ts = cong (o ∷_) (screen-over ss ts)
screen-over (text _ ∷ ss)   ts = screen-over ss ts
screen-over (remark _ ∷ ss) ts = screen-over ss ts

printed-over : (l : Layout) (ss ts : List Said) → printed-all l (ss ++ ts) ≡ printed-all l ss ++ printed-all l ts
printed-over l []       ts = refl
printed-over l (s ∷ ss) ts = trans (cong (λ cs → printed l s ++ '\n' ∷ cs) (printed-over l ss ts)) (sym (over (printed l s) ('\n' ∷ printed-all l ss) (printed-all l ts)))

module _ (R : Row-queries) (q : Row-queries.Query R) (first : Nat) (old : Layout) where
  private
    Q = queries-of R
    Line = Shown Row
    at = place R q first old
    at-once = perform R q first old
  open Log
  open Good hiding (text)
  open Mirrors

  ----------------------------------------------------------------------
  -- What one command displays

  text-said : Maybe (List Symbol) → Said
  text-said (just t) = text t
  text-said nothing  = remark no-text

  all-lines : Told Q → List Said → List Said
  all-lines (ends-with _) e = e
  all-lines (o then t)    e = line o ∷ all-lines t e

  -- A verdict on a text is no reply to a command of CA37T.
  says : Done R q first old → List Said
  says (shows _ (told t) m _)            = all-lines t (text-said m ∷ [])
  says (shows _ (reply-refused why) _ _) = remark (L.refused why) ∷ []
  says (shows _ (judged _) _ _)          = []
  says (not-opened why)                  = remark (L.not-opened why) ∷ []
  says not-latest                        = remark L.not-latest ∷ []

  output : Done R q first old → List Char
  output d@(shows l _ _ _) = printed-all l (says d)
  output d@(not-opened _)  = printed-all old (says d)         -- without rows, so the same in any layout
  output d@not-latest      = printed-all old (says d)

  private
    screen-of : (t : Told Q) (m : Maybe (List Symbol)) → on-the-screen (all-lines t (text-said m ∷ [])) ≡ lines-of t
    screen-of (ends-with _) (just _) = refl
    screen-of (ends-with _) nothing  = refl
    screen-of (o then t)    m        = cong (o ∷_) (screen-of t m)

  says-lines : (d : Done R q first old) → on-the-screen (says d) ≡ lines-shown R q first old d
  says-lines (shows _ (told t) m _)          = screen-of t m
  says-lines (shows _ (reply-refused _) _ _) = refl
  says-lines (shows _ (judged _) _ _)        = refl
  says-lines (not-opened _)                  = refl
  says-lines not-latest                      = refl

  module _ (l : Layout) where
    private
      walks = walk R q first old l

    --------------------------------------------------------------------
    -- The check, over two lists of lines

    walk-over : (n : Nat) (ss : List Said) {ts : List Said} {m : Nat} → walks n ss ≡ up-to m → walks n (ss ++ ts) ≡ walks m ts
    walk-over n [] {ts}                       e = cong (λ k → walks k ts) (up-to-is e)
    walk-over n (line (answered vs k w) ∷ ss) {ts} {m} e = by (n + length vs < suc k) e
      where
      by : (b : Bool) → Page.by R q first old l n vs k w ss b ≡ up-to m → Page.by R q first old l n vs k w (ss ++ ts) b ≡ walks m ts
      by true  e = walk-over k ss e
      by false ()
    walk-over n (line there ∷ ss)             e = walk-over n ss e
    walk-over n (line (missing _) ∷ ss)       e = walk-over n ss e
    walk-over n (line no-such-number ∷ ss)    e = walk-over n ss e
    walk-over n (text t ∷ ss) {ts} {m}        e = by (its-own R q first old l n t) e
      where
      by : (b : Bool) → Text.by R q first old l n t ss b ≡ up-to m → Text.by R q first old l n t (ss ++ ts) b ≡ walks m ts
      by true  e = walk-over n ss e
      by false ()
    walk-over n (remark _ ∷ ss)               e = walk-over n ss e

    walk-before : (n : Nat) (ss : List Said) {ts : List Said} {m : Nat} → walks n (ss ++ ts) ≡ up-to m → Σ Nat λ k → walks n ss ≡ up-to k
    walk-before n []                            e = n , refl
    walk-before n (line (answered vs k w) ∷ ss) {ts} {m} e = by (n + length vs < suc k) e
      where
      by : (b : Bool) → Page.by R q first old l n vs k w (ss ++ ts) b ≡ up-to m → Σ Nat λ j → Page.by R q first old l n vs k w ss b ≡ up-to j
      by true  e = walk-before k ss e
      by false ()
    walk-before n (line there ∷ ss)             e = walk-before n ss e
    walk-before n (line (missing _) ∷ ss)       e = walk-before n ss e
    walk-before n (line no-such-number ∷ ss)    e = walk-before n ss e
    walk-before n (text t ∷ ss) {ts} {m}        e = by (its-own R q first old l n t) e
      where
      by : (b : Bool) → Text.by R q first old l n t (ss ++ ts) b ≡ up-to m → Σ Nat λ j → Text.by R q first old l n t ss b ≡ up-to j
      by true  e = walk-before n ss e
      by false ()
    walk-before n (remark _ ∷ ss)               e = walk-before n ss e

    walk-number : (n : Nat) (ss : List Said) {m : Nat} → walks n ss ≡ up-to m → m ≡ last-number n (on-the-screen ss)
    walk-number n []                            e = sym (up-to-is e)
    walk-number n (line (answered vs k w) ∷ ss) {m} e = by (n + length vs < suc k) e
      where
      by : (b : Bool) → Page.by R q first old l n vs k w ss b ≡ up-to m → m ≡ last-number k (on-the-screen ss)
      by true  e = walk-number k ss e
      by false ()
    walk-number n (line there ∷ ss)             e = walk-number n ss e
    walk-number n (line (missing _) ∷ ss)       e = walk-number n ss e
    walk-number n (line no-such-number ∷ ss)    e = walk-number n ss e
    walk-number n (text t ∷ ss) {m}             e = by (its-own R q first old l n t) e
      where
      by : (b : Bool) → Text.by R q first old l n t ss b ≡ up-to m → m ≡ last-number n (on-the-screen ss)
      by true  e = walk-number n ss e
      by false ()
    walk-number n (remark _ ∷ ss)               e = walk-number n ss e

    --------------------------------------------------------------------
    -- A running search: its pages pass, and its text has the last number

    private
      Numbered : Nat → Client Row → Set
      Numbered n (checking _ T _ _) = T ≡ n
      Numbered n (ready _ T _)      = T ≡ n
      Numbered n refused            = ⊤

      At : Nat → Running Q q → Set
      At n (c with-first f) = Numbered n c × (f ≡ first)

      Passes : Nat → Stepped Q q → Set
      Passes n (o and r) = ((ss : List Said) → walks n (line o ∷ ss) ≡ walks (last-number n (o ∷ [])) ss) × At (last-number n (o ∷ [])) r

      numbered-client : (h : Keeping) (T k : Nat) (s : SessionIn h Row) → Numbered T (client h T k s)
      numbered-client h T zero    s = refl
      numbered-client h T (suc k) s = refl

      numbered-called : (h : Keeping) (T k : Nat) (m : ReplyIn h Row) → Numbered T (called h T k m)
      numbered-called h T k (reply-in _ s j) = by (k - j)
        where
        by : (i : Nat) → Numbered T (settled h T i s)
        by zero = refl
        by (suc i) with state-in h s
        ... | exhausted = tt
        ... | cut       = refl

      -- A line that only says how far the check is
      only-verdict : {n : Nat} (c : Client Row) {f : Nat} → Numbered n c → f ≡ first → Passes n (verdict c and (c with-first f))
      only-verdict (checking _ _ _ _) i j = (λ _ → refl) , (i , j)
      only-verdict (ready _ _ _)      i j = (λ _ → refl) , (i , j)
      only-verdict refused            i j = (λ _ → refl) , (i , j)

      passes : (n : Nat) (e : Event) (r : Running Q q) → At n r → Passes n (handle Q e r)
      passes n (allow w)   (checking h .n m s with-first f) (refl , j) = only-verdict _ (numbered-called h n (suc m) (more-counted-in h (CA22M.Client.whole (smaller w (suc m))) s)) j
      passes n (allow w)   (ready h T s with-first f)      (i , j) = only-verdict (ready h T s) i j
      passes n (allow w)   (refused with-first f)          (i , j) = only-verdict refused i j
      passes n (page p)    (checking h T m s with-first f) (i , j) = only-verdict (checking h T m s) i j
      passes n (page p)    (ready h .n s with-first f)      (refl , j) with more-counted-in h p s | no-more-rows h p s
      ... | reply-in vs s′ k | few = (λ ss → cong (Page.by R q first old l n vs (n + k) (state-in h s′) ss) (fits n (length vs) k few)) , (refl , j)
      passes n (page p)    (refused with-first f)          (i , j) = only-verdict refused i j
      passes n (move-to h) (checking _ .n _ _ with-first f) (refl , j) = only-verdict _ (numbered-client h n n (by-rounds-in h f (Queries.tree Q q))) j
      passes n (move-to h) (ready _ .n _ with-first f)      (refl , j) = only-verdict _ (numbered-client h n n (by-rounds-in h f (Queries.tree Q q))) j
      passes n (move-to h) (refused with-first f)          (i , j) = only-verdict refused i j

      last-two : (n : Nat) (o : Line) (os : List Line) → last-number n (o ∷ os) ≡ last-number (last-number n (o ∷ [])) os
      last-two n o os = number-over n (o ∷ []) os

      all-pass : (n : Nat) (es : List Event) (r : Running Q q) → At n r → (e : List Said) → walks n (all-lines (run-on Q es r) e) ≡ walks (last-number n (lines-of (run-on Q es r))) e
      all-pass n []       r a e = refl
      all-pass n (v ∷ es) r a e with handle Q v r | passes n v r a
      ... | o and r′ | p , a′ = trans (p _) (trans (all-pass _ es r′ a′ e) (cong (λ k → walks k e) (sym (last-two n o (lines-of (run-on Q es r′))))))

      its-place : (n : Nat) (es : List Event) (r : Running Q q) → At n r → {t : List Symbol} → end-of (run-on Q es r) ≡ just t → t ≡ at (last-number n (lines-of (run-on Q es r)))
      its-place n []       (ready _ T _ with-first f)      (i , j) e = trans (sym (just-is e)) (trans (cong (save (owner-of Q q) f) i) (cong (λ f → save (owner-of Q q) f n) j))
      its-place n []       (checking _ _ _ _ with-first f) a ()
      its-place n []       (refused with-first f)          a ()
      its-place n (v ∷ es) r a e with handle Q v r | passes n v r a
      ... | o and r′ | _ , a′ = trans (its-place _ es r′ a′ e) (cong at (sym (last-two n o (lines-of (run-on Q es r′)))))

    --------------------------------------------------------------------
    -- One command of an owner whose screen ends at the number n

    private
      Storing-so : Stores R q first old → Set
      Storing-so (in-envelope k) = k ≡ l
      Storing-so as-it-is        = l ≡ old

      From : Nat → Opening R q first old → Set
      From n (from-start h)        = n ≡ 0
      From n (from-text h limit t) = t ≡ at n

      Way-right : Nat → Way R q first old → Set
      Way-right n (says-why _)  = ⊤
      Way-right n (asks l′ s o) = (l′ ≡ l) × (Storing-so s × From n o)

      ends-well : (s : Stores R q first old) → Storing-so s → (n : Nat) (m : Maybe (List Symbol)) → ({t : List Symbol} → m ≡ just t → t ≡ at n) → walks n (text-said (storing R q first old s m) ∷ []) ≡ up-to n
      ends-well (in-envelope _) _    n nothing  p = refl
      ends-well as-it-is        _    n nothing  p = refl
      ends-well (in-envelope _) refl n (just t) p = cong (Text.by R q first old l n (seal l t) []) (by (p refl))
        where
        by : t ≡ at n → its-own R q first old l n (seal l t) ≡ true
        by refl = cong (λ b → either-one b (same-layout old l && same (seal l (at n)) (at n))) (same-itself (seal l (at n)))
      ends-well as-it-is        refl n (just t) p = cong (Text.by R q first old l n t []) (by (p refl))
        where
        by : t ≡ at n → its-own R q first old l n t ≡ true
        by refl = either-true (same (at n) (seal l (at n))) (trans (cong (_&& same (at n) (at n)) (itself (layout-code old))) (same-itself (at n)))

      a-run : (s : Stores R q first old) → Storing-so s → (n : Nat) (es : List Event) (r : Running Q q) → At n r
            → walks n (all-lines (run-on Q es r) (text-said (storing R q first old s (end-of (run-on Q es r))) ∷ [])) ≡ up-to (last-number n (lines-of (run-on Q es r)))
      a-run s k n es r a = trans (all-pass n es r a _) (ends-well s k _ (end-of (run-on Q es r)) (its-place n es r a))

      passes-through : {n : Nat} (was : Held) (w : Way R q first old) → Way-right n w → (es : List Event)
                     → walks n (says (through R q first old was w es)) ≡ up-to (last-number n (lines-shown R q first old (through R q first old was w es)))
      passes-through was (says-why nothing)    _ es = refl
      passes-through was (says-why (just why)) _ es = refl
      passes-through was (asks l′ s (from-start h)) (_ , (k , refl)) es = a-run s k 0 es (from-the-start Q q first h) (refl , refl)
      passes-through {n} was (asks l′ s (from-text h limit _)) (_ , (k , refl)) es with admit limit as-stored (owner-of Q q) (at n) in e
      ... | Saved.Header.refused _ = refl
      ... | admitted f T           = a-run s k n es _ (subst (λ m → Numbered m (client h T T (by-rounds-in h f (Queries.tree Q q)))) (sym (snd same-place′)) (numbered-client h T T (by-rounds-in h f (Queries.tree Q q))) , sym (fst same-place′))
        where
        same-place′ : (first ≡ f) × (n ≡ T)
        same-place′ = snd (one-text (owner-of Q q) (owner-of Q q) first n f T (only-own limit as-stored (owner-of Q q) (at n) e))

    --------------------------------------------------------------------
    -- In which way a command is answered, for a state of this search

    -- The layout in which a release begins a search
    begins-in : Release → Layout
    begins-in the-old   = old
    begins-in (later P) = Policy.now P

    -- The one premise about the releases' layouts. After the first text it holds by itself.
    Begins : Held → Release → Set
    Begins nothing-yet   v = begins-in v ≡ l
    Begins (holding _ _) v = ⊤

    private
      data Rests : Nat → Held → Set where
        not-yet : Rests 0 nothing-yet
        on-text : {n : Nat} {t : List Symbol} → Stored R q first old l (at n) t → Rests n (holding t n)

      untagged-at : (n : Nat) → look (at n) ≡ untagged
      untagged-at n = look-saved (owner-of Q q) first n

      way-right : {n : Nat} {was : Held} → Rests n was → (v : Release) → Honestly R q first old v → Begins was v → (h : Keeping) (limit : Nat) (b : Maybe (List Symbol))
                → Way-right n (way R q first old was v h limit b)
      way-right not-yet the-old   honest i    h limit (just _) = tt
      way-right not-yet (later P) honest i    h limit (just _) = tt
      way-right not-yet the-old   honest refl h limit nothing  = refl , (refl , refl)
      way-right not-yet (later P) honest refl h limit nothing  = refl , (refl , refl)
      way-right (on-text {n} {t} s) v honest _ h limit b = by (is-latest Q q first b t) v honest
        where
        from-old : Stored R q first old l (at n) t → Way-right n (way-handed R q first old h limit (hand-over old t))
        from-old (sealed-in refl)   = subst (λ i → Way-right n (way-handed R q first old h limit (Hand-over.by old (seal l (at n)) i))) (sym (look-sealed l (at n))) (if (same-layout old l) refl)
          where
          if : (b : Bool) → same-layout old l ≡ b → Way-right n (way-handed R q first old h limit (Hand-over.if-same old (seal l (at n)) b l (at n)))
          if true  e = same-are old l e , (sym (same-are old l e) , refl)
          if false e = tt
        from-old (as-before refl i) = subst (λ j → Way-right n (way-handed R q first old h limit (Hand-over.by old (at n) j))) (sym (untagged-at n)) (sym i , (i , refl))
        from-later : (P : Policy) → Honest R q first old P → Stored R q first old l (at n) t → Way-right n (way-opened R q first old {P} h limit (choose P t (look t)))
        from-later P honest (sealed-in refl) = subst (λ j → Way-right n (way-opened R q first old {P} h limit (choose P (seal l (at n)) j))) (sym (look-sealed l (at n))) (if (same-layout (Policy.now P) l) (Policy.if-other P))
          where
          if : (b : Bool) (o : Other) → Way-right n (way-opened R q first old {P} h limit (Chosen.if-now P (seal l (at n)) l (at n) b o))
          if true  _            = refl , (refl , refl)
          if false keep-theirs  = refl , (refl , refl)
          if false refuse-other = tt
        from-later P honest (as-before refl refl) = subst (λ j → Way-right n (way-opened R q first old {P} h limit (choose P (at n) j))) (sym (untagged-at n)) (if honest)
          where
          is : (u : Untagged) → Policy.if-untagged P ≡ u → Way-right n (way-opened R q first old {P} h limit (Choose.legacy P (at n) u)) → Way-right n (way-opened R q first old {P} h limit (Choose.legacy P (at n) (Policy.if-untagged P)))
          is u e w = subst (λ u → Way-right n (way-opened R q first old {P} h limit (Choose.legacy P (at n) u))) (sym e) w
          if : Honest R q first old P → Way-right n (way-opened R q first old {P} h limit (Choose.legacy P (at n) (Policy.if-untagged P)))
          if (refuses e)  = is _ e tt
          if (declares e) = is _ e (refl , (refl , refl))
        by : (b : Bool) (v : Release) → Honestly R q first old v → Way-right n (way-if R q first old b v h limit t)
        by false v         _      = tt
        by true  the-old   _      = from-old s
        by true  (later P) honest = from-later P honest s

      -- Of one command: its lines pass, and it writes in the layout `l`
      passed : {n : Nat} {was : Held} → Rests n was → (v : Release) → Honestly R q first old v → Begins was v → (c : Command)
             → walks n (says (at-once was v c)) ≡ up-to (last-number n (lines-shown R q first old (at-once was v c)))
      passed {n} {was} k v honest b c@(command h limit _ m _) = subst (λ d → walks n (says d) ≡ up-to (last-number n (lines-shown R q first old d))) (sym (perform-is R q first old was v c))
        (passes-through was _ (way-right k v honest b h limit m) (events-of was c))

      in-layout : {n : Nat} (was : Held) (w : Way R q first old) → Way-right n w → (es : List Event) → output (through R q first old was w es) ≡ printed-all l (says (through R q first old was w es))
      in-layout was (says-why nothing)    _          es = refl
      in-layout was (says-why (just why)) _          es = refl
      in-layout was (asks l′ s o)         (refl , _) es = refl

      writes : {n : Nat} {was : Held} → Rests n was → (v : Release) → Honestly R q first old v → Begins was v → (c : Command) → output (at-once was v c) ≡ printed-all l (says (at-once was v c))
      writes {n} {was} k v honest b c@(command h limit _ m _) = subst (λ d → output d ≡ printed-all l (says d)) (sym (perform-is R q first old was v c))
        (in-layout was _ (way-right k v honest b h limit m) (events-of was c))

    --------------------------------------------------------------------
    -- Any commands, and any stops. The list has all lines that are in the transcript.

    data History : Log R q first old → List Said → Set where
      nothing-so-far : History (nothing-done R q first old) []
      whole-command  : {g : Log R q first old} {ss : List Said} → History g ss
                     → (v : Release) → Honestly R q first old v → Begins (was g) v → (c : Command)
                     → History (after-one R q first old g (v , c)) (ss ++ says (at-once (was g) v c))
      stopped        : {g : Log R q first old} {ss : List Said} → History g ss
                     → (v : Release) → Honestly R q first old v → Begins (was g) v → (c : Command)
                     → (cs lost : List Char) → output (at-once (was g) v c) ≡ cs ++ lost
                     → (part : List Said) (rest : List Char) (n : Nat) → recover R q first old l (printed-all l ss ++ cs) ≡ goes-on (ss ++ part) rest n
                     → (limit : Nat) {h : Held} → resume R q first old limit (layout-is l) n ≡ just h
                     → History (again R q first old h (after-part R q first old g v c (on-the-screen part))) (ss ++ part)

    record Right (g : Log R q first old) (ss : List Said) : Set where
      field
        state   : (g ≡ nothing-done R q first old) ⊎ Good R q first old l g
        mirrors : Mirrors R q first old g (on-the-screen ss)
        passing : walks 0 ss ≡ up-to (last-number 0 (on-the-screen ss))
    open Right

    private
      last-of : List Said → Nat
      last-of ss = last-number 0 (on-the-screen ss)

      inner-is : {g : Log R q first old} (now : Good R q first old l g) → inner now ≡ at (number now)
      inner-is now = trans (its-text Q q first (history now)) (cong at (sym (counted now)))

      rests : {g : Log R q first old} {ss : List Said} → Right g ss → Rests (last-of ss) (was g)
      rests r = by (state r)
        where
        by : _ → _
        by (inl refl) = subst (λ n → Rests n nothing-yet) (same-place (mirrors r)) not-yet
        by (inr now)  = subst (Rests _) (sym (trans (holds now) (cong (holding (Good.text now)) its-number))) (on-text (subst (λ i → Stored R q first old l i (Good.text now)) (trans (inner-is now) (cong at its-number)) (stored now)))
          where its-number = trans (counted now) (same-place (mirrors r))

      first-good : (v : Release) → Begins nothing-yet v → (c : Command) → let g = after-one R q first old (nothing-done R q first old) (v , c) in (g ≡ nothing-done R q first old) ⊎ Good R q first old l g
      first-good the-old   _ (command h limit a (just _) rs) = inl refl
      first-good (later P) _ (command h limit a (just _) rs) = inl refl
      first-good the-old   refl (command h limit a nothing rs) = inr (by (text-in (began Q q first h rs)) (snd (starts Q q first h rs)) refl)
        where
        by : (m : Maybe (List Symbol)) {t : List Symbol} → m ≡ just t → text-in (began Q q first h rs) ≡ m → Good R q first old old (add R q first old (nothing-done R q first old) rs (shows old (began Q q first h rs) m (next R q first old nothing-yet (began Q q first h rs) m)))
        by (just t) _ e = good t t _ refl (as-before refl refl) (begun h rs e) refl refl
        by nothing  () e
      first-good (later P) refl (command h limit a nothing rs) = inr (by (text-in (began Q q first h rs)) (snd (starts Q q first h rs)) refl)
        where
        now = Policy.now P
        by : (m : Maybe (List Symbol)) {t : List Symbol} → m ≡ just t → text-in (began Q q first h rs) ≡ m → Good R q first old now (add R q first old (nothing-done R q first old) rs (shows now (began Q q first h rs) (seal-if now m) (next R q first old nothing-yet (began Q q first h rs) (seal-if now m))))
        by (just t) _ e = good (seal now t) t _ refl (sealed-in refl) (begun h rs e) refl refl
        by nothing  () e

      next-state : {g : Log R q first old} → (g ≡ nothing-done R q first old) ⊎ Good R q first old l g → (v : Release) → Honestly R q first old v → Begins (was g) v → (c : Command)
                 → let g′ = after-one R q first old g (v , c) in (g′ ≡ nothing-done R q first old) ⊎ Good R q first old l g′
      next-state (inl refl) v honest b c = first-good v b c
      next-state (inr now)  v honest b c = inr (same-layout-after-one R q first old now v honest c)

      begun-again : {g : Log R q first old} → (g ≡ nothing-done R q first old) ⊎ Good R q first old l g → (n : Nat) → n ≡ last-number 0 (kept g) → Good R q first old l (again R q first old (holding (seal l (at n)) n) g)
      begun-again (inl refl) .0 refl = good (seal l (at 0)) (at 0) 0 refl (sealed-in refl) (begun list [] refl) refl refl
      begun-again {g} (inr now) n i  = good (seal l (at n)) (at n) n refl (sealed-in refl)
        (subst (Kept Q q first (asked g) (kept g)) (trans (its-text Q q first (history now)) (cong at (sym i))) (history now)) i (looks now)

      ------------------------------------------------------------------
      -- A command that ends after some characters

      record Stop (ss : List Said) (d : Done R q first old) (cs : List Char) : Set where
        field
          part lost : List Said
          rest      : List Char
          in-order  : says d ≡ part ++ lost
          accepted  : recover R q first old l (printed-all l ss ++ cs) ≡ goes-on (ss ++ part) rest (last-of (ss ++ part))
          passes-too : walks 0 (ss ++ part) ≡ up-to (last-of (ss ++ part))

      stop-at : {g : Log R q first old} {ss : List Said} → Right g ss → (v : Release) → Honestly R q first old v → Begins (was g) v → (c : Command)
              → (cs lost : List Char) → output (at-once (was g) v c) ≡ cs ++ lost → Stop ss (at-once (was g) v c) cs
      stop-at {g} {ss} r v honest b c cs lost e = by (cut-anywhere l (says d) cs lost (trans (sym (writes (rests r) v honest b c)) e))
        where
        d = at-once (was g) v c
        by : Cut l (says d) cs → Stop ss d cs
        by (cut-after part lost rest o i no-line _) = record { part = part ; lost = lost ; rest = rest ; in-order = o ; passes-too = still-fits
          ; accepted = trans (cong (checked R q first old l) (trans (cong (read-all l) chars) (then-rest l (ss ++ part) no-line))) (cong (after-walk R q first old l (ss ++ part) rest) still-fits) }
          where
          chars : printed-all l ss ++ cs ≡ printed-all l (ss ++ part) ++ rest
          chars = trans (cong (printed-all l ss ++_) i) (trans (sym (over (printed-all l ss) (printed-all l part) rest)) (cong (_++ rest) (sym (printed-over l ss part))))
          partly : Σ Nat λ k → walks (last-of ss) part ≡ up-to k
          partly = walk-before _ part (trans (cong (walks (last-of ss)) (sym o)) (passed (rests r) v honest b c))
          both : walks 0 (ss ++ part) ≡ up-to (fst partly)
          both = trans (walk-over 0 ss (passing r)) (snd partly)
          still-fits : walks 0 (ss ++ part) ≡ up-to (last-of (ss ++ part))
          still-fits = trans both (cong up-to (walk-number 0 (ss ++ part) both))

    -- No true transcript is refused, wherever it ends.
    record Recovers (ss : List Said) (d : Done R q first old) (cs : List Char) : Set where
      field
        part lost : List Said
        rest      : List Char
        number    : Nat
        in-order  : says d ≡ part ++ lost
        accepted  : recover R q first old l (printed-all l ss ++ cs) ≡ goes-on (ss ++ part) rest number
        begun-from : (limit : Nat) → Σ Held λ h → resume R q first old limit (layout-is l) number ≡ just h

    private
      goes-on-is : {ss ts : List Said} {cs ds : List Char} {n m : Nat} → goes-on ss cs n ≡ goes-on ts ds m → (ss ≡ ts) × (n ≡ m)
      goes-on-is {ss} {n = n} e = cong (λ { (goes-on ss _ _) → ss ; (stops-at _) → ss }) e , cong (λ { (goes-on _ _ n) → n ; (stops-at _) → n }) e

    right : {g : Log R q first old} {ss : List Said} → History g ss → Right g ss
    right nothing-so-far = record { state = inl refl ; mirrors = record { same-rows = refl ; same-end = refl ; same-place = refl } ; passing = refl }
    right (whole-command {g} {ss} j v honest b c) = record
      { state   = next-state (state r) v honest b c
      ; mirrors = subst (Mirrors R q first old _) (sym lines) (mirrors-one R q first old (mirrors r) v c)
      ; passing = trans (walk-over 0 ss (passing r)) (trans (passed (rests r) v honest b c) (cong up-to (trans (sym (number-over 0 (on-the-screen ss) (lines-shown R q first old d))) (cong (last-number 0) (sym lines))))) }
      where
      r = right j
      d = at-once (was g) v c
      lines : on-the-screen (ss ++ says d) ≡ on-the-screen ss ++ lines-shown R q first old d
      lines = trans (screen-over ss (says d)) (cong (on-the-screen ss ++_) (says-lines d))
    right (stopped {g} {ss} j v honest b c cs lost e part rest n accepted limit {h} i) = subst (λ h → Right (again R q first old h g′) (ss ++ part)) (just-is i) (record
      { state   = inr (begun-again (next-state (state r) v honest b c′) n (trans last-one (sym (same-place m))))
      ; mirrors = record { same-rows = same-rows m ; same-end = same-end m ; same-place = same-place m }
      ; passing = subst (λ ts → walks 0 ts ≡ up-to (last-of ts)) kept-is (Stop.passes-too s) })
      where
      r = right j
      d = at-once (was g) v c
      s = stop-at r v honest b c cs lost e
      its = goes-on-is (trans (sym (Stop.accepted s)) accepted)
      kept-is : ss ++ Stop.part s ≡ ss ++ part
      kept-is = fst its
      last-one : n ≡ last-of (ss ++ part)
      last-one = trans (sym (snd its)) (cong last-of kept-is)
      seen = on-the-screen part
      c′ = shorter (CA38I.Through.length seen) (was g) c
      g′ = after-part R q first old g v c seen
      order : says d ≡ part ++ Stop.lost s
      order = trans (Stop.in-order s) (cong (_++ Stop.lost s) (same-after ss kept-is))
      lines : lines-shown R q first old d ≡ seen ++ on-the-screen (Stop.lost s)
      lines = trans (sym (says-lines d)) (trans (cong on-the-screen order) (screen-over part (Stop.lost s)))
      m : Mirrors R q first old g′ (on-the-screen (ss ++ part))
      m = subst (Mirrors R q first old g′) (trans (cong (on-the-screen ss ++_) (part-is R q first old g v c seen _ lines)) (sym (screen-over ss part))) (mirrors-one R q first old (mirrors r) v c′)

    recovers : {g : Log R q first old} {ss : List Said} → History g ss → (v : Release) → Honestly R q first old v → Begins (was g) v → (c : Command)
             → (cs lost : List Char) → output (at-once (was g) v c) ≡ cs ++ lost → Recovers ss (at-once (was g) v c) cs
    recovers j v honest b c cs lost e = record { part = part ; lost = Stop.lost s ; rest = rest ; number = _ ; in-order = in-order ; accepted = accepted ; begun-from = λ limit → _ , refl }
      where
      s = stop-at (right j) v honest b c cs lost e
      open Stop s using (part; rest; in-order; accepted)

    --------------------------------------------------------------------
    -- The rows on the screen

    module _ {g : Log R q first old} {ss : List Said} (j : History g ss) where

      its-rows : rows (on-the-screen ss) ≡ answers (whole Q q first (asked g))
      its-rows = by (state (right j))
        where
        m = mirrors (right j)
        by : _ → _
        by (inl refl) = sym (same-rows m)
        by (inr now)  = trans (sym (same-rows m)) (fst (as-one Q q first (history now)))

      its-end : {t : List Symbol} {n : Nat} → was g ≡ holding t n
              → (last-status cut (on-the-screen ss) ≡ status (whole Q q first (asked g))) × ((n ≡ last-number 0 (on-the-screen ss)) × Stored R q first old l (at n) t)
      its-end {t} {n} h = by (state (right j))
        where
        m = mirrors (right j)
        Ends : Held → Set
        Ends (holding t n) = (n ≡ last-number 0 (on-the-screen ss)) × Stored R q first old l (at n) t
        Ends nothing-yet   = ⊥
        by : _ → _
        by (inl refl) = ⊥-elim (no h)
          where
          no : nothing-yet ≡ holding t n → ⊥
          no ()
        by (inr now)  = trans (sym (same-end m)) (snd (as-one Q q first (history now)))
          , subst Ends (trans (sym (holds now)) h) (trans (counted now) (same-place m) , subst (λ i → Stored R q first old l i (Good.text now)) (inner-is now) (stored now))
