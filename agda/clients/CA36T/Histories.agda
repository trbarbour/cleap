{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36T, rows through many stops, where any process may belong to a changed program. It joins
-- the envelope of CA36I and the histories of CA36J, for any queries whose answers are rows.
--
-- `History` is what a user has: the requests, the layouts in which the processes wrote, all lines,
-- all rows as they stand on the screen, and the last text. Each process has a policy of its own.
-- For one more step a user has to see only two things: the process answered in some layout, and it
-- gave a text to store. The rest follows (`a-text-tells`): the text wasn't too long, and the calls
-- were enough.
--
--   `one-meaning`     all processes wrote in one layout, that of the first one. The last text names
--                     it, and the reader of that text reads the whole screen: the rows, in order, of
--                     one search that never stopped. The last status is also that of this search;
--   `no-page`         a process that refuses other layouts, and has another one, gives no reply;
--   `original-goes-on`   after that the original program goes on from the text that the user still has;
--   `keeper-goes-on`     and so does any program that keeps the layout of a text.
--
-- A history begins with an envelope, or moves from texts without one (`moved`). Then the user says in
-- which layout the old rows were written. Nothing can confirm that.
module CA36T.Histories where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import CA11J.Rounds using (Request)
open import CA11J.RoundsStores using (Keeping)
open import CA22B.Text using (Symbol)
open import CA22M.Client using (Shown)
open import CA22M.Exact using (sum; calls)
open import Saved.Header using (Refusal; First; Owner; Admitted; as-stored; too-long; within; admit)
import Saved.Header as Header
open import Saved.Opening using (Queries; owner-of)
open import Saved.OpeningRight using (refused-by)
open import Saved.Replies
open import CA35I.Whole using (pages; rows; last-status; last-number; lines-in; text-in; whole)
open import CA36I.Layouts
open import CA36I.LayoutsRight
open import CA36I.Envelope
open import CA36I.EnvelopeRight
open import CA36J.Stops
open import CA36J.Failing using (too-few; not-taken)

private
  just-is : {A : Set} {a b : A} → just a ≡ just b → a ≡ b
  just-is {a = a} e = cong (λ { (just c) → c ; nothing → a }) e

  nothing-is-no-text : {t : List Symbol} {m : Maybe (List Symbol)} → m ≡ nothing → m ≡ just t → ⊥
  nothing-is-no-text e f = absurd (trans (sym e) f)
    where
    absurd : {t : List Symbol} → nothing ≡ just t → ⊥
    absurd ()

  compared : (a b : Nat) → (a ≤ b) ⊎ (suc b ≤ a)
  compared zero    b       = inl tt
  compared (suc a) zero    = inr tt
  compared (suc a) (suc b) = compared a b

  long : (limit : Nat) (w : First) (o : Owner) (text : List Symbol) → within limit text ≡ false → admit limit w o text ≡ Header.refused too-long
  long limit w o text e with within limit text
  ... | false = refl

------------------------------------------------------------------------
-- A text to store says that a reopening went well. For any queries

module _ (Q : Queries) (q : Queries.Query Q) (first : Nat) where
  open Queries Q

  a-text-tells : {rs : List Request} {os : List (Shown Answer)} {text t : List Symbol} → Kept Q q first rs os text
               → (h : Keeping) (limit : Nat) (ws : List Nat) (rs′ : List Request) → text-in (went-on Q q first h limit text ws rs′) ≡ just t
               → (within limit text ≡ true) × (last-number 0 os ≤ sum ws)
  a-text-tells {os = os} {text} k h limit ws rs′ e = fits , enough (compared (last-number 0 os) (sum ws))
    where
    fits : within limit text ≡ true
    fits = by (within limit text) refl
      where
      by : (b : Bool) → within limit text ≡ b → within limit text ≡ true
      by true  i = i
      by false i = ⊥-elim (nothing-is-no-text (cong text-in (not-taken Q q first h limit text ws rs′ too-long (refused-by Q limit as-stored q h text too-long (long limit as-stored (owner-of Q q) text i)))) e)
    enough : (last-number 0 os ≤ sum ws) ⊎ (suc (sum ws) ≤ last-number 0 os) → last-number 0 os ≤ sum ws
    enough (inl p) = p
    enough (inr p) = ⊥-elim (nothing-is-no-text (snd (too-few Q q first k h limit ws rs′ fits p)) e)

------------------------------------------------------------------------
-- Queries whose answers are rows

module _ (R : Row-queries) (q : Row-queries.Query R) (first : Nat) where
  private Q = queries-of R

  -- A process with this policy, asked to go on from a text
  asked-of : (P : Policy) → Keeping → (limit : Nat) → List Symbol → List Nat → List Request → Answered P Q
  asked-of P h limit text ws rs = answer-in P (go-on h limit as-stored q text (calls ws ++ pages rs))

  on-screen : Layout → Reply Q → List Sign
  on-screen l r = shown l (rows (lines-in r))

  data History : List Request → List Layout → List (Shown Row) → List Sign → List Symbol → Set where
    opened-by : (P : Policy) (h : Keeping) (rs : List Request) {l : Layout} {r : Reply Q} {text : List Symbol}
              → answer-in P (begin h first q (pages rs)) ≡ written-in l r → seal-if l (text-in r) ≡ just text
              → History rs (l ∷ []) (lines-in r) (on-screen l r) text
    moved     : {rs : List Request} {os : List (Shown Row)} {old : List Symbol} → Kept Q q first rs os old
              → (l : Layout)                                 -- in which the old rows stand on the screen
              → (P : Policy) → Policy.if-untagged P ≡ taken-as l
              → (h : Keeping) (limit : Nat) (ws : List Nat) (rs′ : List Request) {l′ : Layout} {r : Reply Q} {text : List Symbol}
              → asked-of P h limit old ws rs′ ≡ written-in l′ r → seal-if l′ (text-in r) ≡ just text
              → History (rs ++ rs′) (l′ ∷ l ∷ []) (os ++ lines-in r) (shown l (rows os) ++ on-screen l′ r) text
    then-by   : {rs : List Request} {ls : List Layout} {os : List (Shown Row)} {screen : List Sign} {text : List Symbol} → History rs ls os screen text
              → (P : Policy) (h : Keeping) (limit : Nat) (ws : List Nat) (rs′ : List Request) {l : Layout} {r : Reply Q} {text′ : List Symbol}
              → asked-of P h limit text ws rs′ ≡ written-in l r → seal-if l (text-in r) ≡ just text′
              → History (rs ++ rs′) (l ∷ ls) (os ++ lines-in r) (screen ++ on-screen l r) text′

  All-are : Layout → List Layout → Set
  All-are l []        = ⊤
  All-are l (l′ ∷ ls) = (l′ ≡ l) × All-are l ls

  -- What a reader does who has the last text and the screen, and nothing else
  read-with : List Symbol → List Sign → Maybe (List Row)
  read-with text screen = by (look text)
    module Read-with where
    by : Seen → Maybe (List Row)
    by (sealed l _) = understood l screen
    by _            = nothing

  private
    unsealed : (l : Layout) (m : Maybe (List Symbol)) {text : List Symbol} → seal-if l m ≡ just text → Σ (List Symbol) λ inner → (m ≡ just inner) × (text ≡ seal l inner)
    unsealed l (just inner) e = inner , (refl , sym (just-is e))
    unsealed l nothing      ()

    layout-of : {P : Policy} → Layout → Answered P Q → Layout
    layout-of _ (written-in l _) = l
    layout-of l (unopened _)     = l
    reply-of : {P : Policy} → Reply Q → Answered P Q → Reply Q
    reply-of _ (written-in _ r) = r
    reply-of r (unopened _)     = r

    the-same : {P : Policy} {l l′ : Layout} {r r′ : Reply Q} → (Answered.written-in {P} {Q} l r) ≡ written-in l′ r′ → (l ≡ l′) × (r ≡ r′)
    the-same {l = l} {r = r} e = cong (layout-of l) e , cong (reply-of r) e

    record One-layout (rs : List Request) (ls : List Layout) (os : List (Shown Row)) (screen : List Sign) (text : List Symbol) : Set where
      field
        layout  : Layout
        inner   : List Symbol
        is-text : text ≡ seal layout inner
        all-are : All-are layout ls
        kept    : Kept Q q first rs os inner
        looks   : screen ≡ shown layout (rows os)
    open One-layout

    -- One more process, in the same layout
    longer : (l : Layout) (os os′ : List (Shown Row)) → shown l (rows os) ++ shown l (rows os′) ≡ shown l (rows (os ++ os′))
    longer l os os′ = sym (trans (cong (shown l) (rows-over os os′)) (shown-over l (rows os) (rows os′)))

    more : {rs : List Request} {os : List (Shown Row)} {inner : List Symbol} → Kept Q q first rs os inner → (l : Layout)
         → (h : Keeping) (limit : Nat) (ws : List Nat) (rs′ : List Request) {l′ : Layout} {r : Reply Q} {text : List Symbol}
         → (l ≡ l′) × (went-on Q q first h limit inner ws rs′ ≡ r) → seal-if l′ (text-in r) ≡ just text
         → {ls : List Layout} → All-are l ls → One-layout (rs ++ rs′) (l′ ∷ ls) (os ++ lines-in r) (shown l (rows os) ++ on-screen l′ r) text
    more {os = os} {inner₀} k l h limit ws rs′ {l′} {r} (i , j) e {ls} all = record
      { layout = l′ ; inner = fst u ; is-text = snd (snd u) ; all-are = refl , subst (λ l → All-are l ls) i all
      ; kept = subst (λ r → Kept Q q first _ (os ++ lines-in r) (fst u)) j (and-again k h limit ws rs′ (fst fine) (snd fine) gave)
      ; looks = trans (cong (λ l → shown l (rows os) ++ on-screen l′ r) i) (longer l′ os (lines-in r)) }
      where
      u = unsealed l′ (text-in r) e
      gave : text-in (went-on Q q first h limit inner₀ ws rs′) ≡ just (fst u)
      gave = trans (cong text-in j) (fst (snd u))
      fine = a-text-tells Q q first k h limit ws rs′ gave

    known : {rs : List Request} {ls : List Layout} {os : List (Shown Row)} {screen : List Sign} {text : List Symbol} → History rs ls os screen text → One-layout rs ls os screen text
    known (opened-by P h rs {l} {r} a e) = record
      { layout = l ; inner = fst u ; is-text = snd (snd u) ; all-are = refl , tt
      ; kept = subst (λ r → Kept Q q first rs (lines-in r) (fst u)) (snd s) (begun h rs (trans (cong text-in (snd s)) (fst (snd u)))) ; looks = refl }
      where
      u = unsealed l (text-in r) e
      s : (Policy.now P ≡ l) × (began Q q first h rs ≡ r)
      s = the-same a
    known (moved {rs} {os} {old} k l P t h limit ws rs′ a e) =
      more k l h limit ws rs′ (the-same (trans (sym (trans (cong (λ s → opened-with P (λ i → go-on h limit as-stored q i (calls ws ++ pages rs′)) (choose P old s)) no-front) (cong (λ u → opened-with P _ (Choose.legacy P old u)) t))) a)) e (refl , tt)
      where
      no-front : look old ≡ untagged
      no-front = trans (cong look (its-text Q q first k)) (look-saved (owner-of Q q) first (last-number 0 os))
    known (then-by {ls = ls} {os} {screen} {text} past P h limit ws rs′ {l} {r} a e) = by (known past)
      where
      by : One-layout _ ls os screen text → One-layout _ (l ∷ ls) (os ++ lines-in r) (screen ++ on-screen l r) _
      by o = subst (λ s → One-layout _ (l ∷ ls) (os ++ lines-in r) (s ++ on-screen l r) _) (sym (looks o)) (more (kept o) (layout o) h limit ws rs′
        (accepted-in P (λ i → go-on h limit as-stored q i (calls ws ++ pages rs′)) (layout o) l (inner o) r (trans (cong (λ t → asked-of P h limit t ws rs′) (sym (is-text o))) a)) e (all-are o))

  ----------------------------------------------------------------------

  module _ {rs : List Request} {ls : List Layout} {os : List (Shown Row)} {screen : List Sign} {text : List Symbol} (past : History rs ls os screen text) where
    private o = known past

    -- The layout that the last text names
    its-layout : Layout
    its-layout = layout o

    one-meaning : All-are its-layout ls
                × ((Σ (List Symbol) λ inner → look text ≡ sealed its-layout inner)
                × ((read-with text screen ≡ just (answers (whole Q q first rs)))
                × (last-status cut os ≡ status (whole Q q first rs))))
    one-meaning = all-are o , ((inner o , seen) , (read , snd (as-one Q q first (kept o))))
      where
      seen : look text ≡ sealed (layout o) (inner o)
      seen = trans (cong look (is-text o)) (look-sealed (layout o) (inner o))
      read : read-with text screen ≡ just (answers (whole Q q first rs))
      read = trans (cong (Read-with.by text screen) seen) (trans (cong (understood (layout o)) (trans (looks o) (cong (shown (layout o)) (fst (as-one Q q first (kept o)))))) (read-back (layout o) _))

    -- What a process does with the last text, by its policy
    private
      asked-inside : (P : Policy) (h : Keeping) (limit : Nat) (ws : List Nat) (rs′ : List Request)
                   → asked-of P h limit text ws rs′ ≡ asked-of P h limit (seal its-layout (inner o)) ws rs′
      asked-inside P h limit ws rs′ = cong (λ t → asked-of P h limit t ws rs′) (is-text o)

    no-page : (P : Policy) → Policy.if-other P ≡ refuse-other → same-layout (Policy.now P) its-layout ≡ false
            → (h : Keeping) (limit : Nat) (ws : List Nat) (rs′ : List Request) → asked-of P h limit text ws rs′ ≡ unopened (another-layout its-layout)
    no-page P r n h limit ws rs′ = trans (asked-inside P h limit ws rs′) (mismatch P (λ i → go-on h limit as-stored q i (calls ws ++ pages rs′)) its-layout (inner o) r n)

    -- With enough calls, and a limit that the text inside fits, one more step of the history
    record Goes-on (P : Policy) (h : Keeping) (limit : Nat) (ws : List Nat) (rs′ : List Request) : Set where
      field
        reply-is : Reply Q
        next     : List Symbol
        answered : asked-of P h limit text ws rs′ ≡ written-in its-layout reply-is
        longer-by : History (rs ++ rs′) (its-layout ∷ ls) (os ++ lines-in reply-is) (screen ++ on-screen its-layout reply-is) next

    private
      step-on : (P : Policy) (h : Keeping) (limit : Nat) (ws : List Nat) (rs′ : List Request) → within limit (inner o) ≡ true → last-number 0 os ≤ sum ws
              → asked-of P h limit (seal its-layout (inner o)) ws rs′ ≡ written-in its-layout (went-on Q q first h limit (inner o) ws rs′) → Goes-on P h limit ws rs′
      step-on P h limit ws rs′ s p a = record { reply-is = _ ; next = seal its-layout (fst g) ; answered = a′ ; longer-by = then-by past P h limit ws rs′ a′ (cong (seal-if its-layout) (snd g)) }
        where
        a′ = trans (asked-inside P h limit ws rs′) a
        g = goes-on-so Q q first (kept o) h limit ws rs′ s p

    original-goes-on : (P : Policy) → Policy.now P ≡ its-layout → (h : Keeping) (limit : Nat) (ws : List Nat) (rs′ : List Request)
                     → ((t : List Symbol) → text ≡ seal its-layout t → within limit t ≡ true) → last-number 0 os ≤ sum ws → Goes-on P h limit ws rs′
    original-goes-on P i h limit ws rs′ s p = step-on P h limit ws rs′ (s (inner o) (is-text o)) p
      (subst (λ l → asked-of P h limit (seal l (inner o)) ws rs′ ≡ written-in l (went-on Q q first h limit (inner o) ws rs′)) i (same-now P (λ t → go-on h limit as-stored q t (calls ws ++ pages rs′)) (inner o)))

    keeper-goes-on : (P : Policy) → Policy.if-other P ≡ keep-theirs → (h : Keeping) (limit : Nat) (ws : List Nat) (rs′ : List Request)
                   → ((t : List Symbol) → text ≡ seal its-layout t → within limit t ≡ true) → last-number 0 os ≤ sum ws → Goes-on P h limit ws rs′
    keeper-goes-on P i h limit ws rs′ s p = step-on P h limit ws rs′ (s (inner o) (is-text o)) p
      (trans (cong (λ s → opened-with P f (choose P (seal its-layout (inner o)) s)) (look-sealed its-layout (inner o))) (by (same-layout (Policy.now P) its-layout) (Policy.if-other P) i))
      where
      f = λ t → go-on h limit as-stored q t (calls ws ++ pages rs′)
      by : (b : Bool) (other : Other) → other ≡ keep-theirs → opened-with P f (Chosen.if-now P (seal its-layout (inner o)) its-layout (inner o) b other) ≡ written-in its-layout (went-on Q q first h limit (inner o) ws rs′)
      by true  _            _ = refl
      by false keep-theirs  _ = refl
      by false refuse-other ()
