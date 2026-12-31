{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37I, a search that is stored while an application changes its release, forward and back.
-- The old release stores texts without an envelope and always writes its rows in one layout, `old`.
-- Later releases use the envelope of CA36I with a policy. To go back to the old release, the text
-- has to lose its envelope. `hand-over` (CA37I.Handing) does that, and only if the text names the old layout.
--
-- `Life` is what a user has after any number of processes of old and later releases, in any order.
-- It takes over any history of CA36T.
--
--   `one-reading`   whoever knows `old`, the last text and the screen gets the rows, in order, of one
--                   search that never stopped, and the last status is that of this search;
--   `handed-right`  a text that was handed over belongs to a screen in the old layout;
--   `held-back`     a text of another layout isn't handed over, and says which one it has;
--   `back-and-on`   after a text was handed over, enough calls give a next step in the old release.
--
-- CA37I.Mixing shows what happens without the check.
module CA37I.Releases where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import Agda.Builtin.Nat using (_==_)
open import CA11J.Rounds using (Request)
open import CA11J.RoundsStores using (Keeping)
open import CA22B.Text using (Symbol; same-number)
open import CA22M.Client using (Shown)
open import CA22M.Exact using (sum; calls)
open import Saved.Header using (within; as-stored)
open import Saved.Opening using (Queries; owner-of)
open import Saved.Replies
open import CA35I.Whole using (pages; rows; last-status; last-number; lines-in; text-in; whole)
open import CA36I.Layouts
open import CA36I.LayoutsRight
open import CA36I.Envelope
open import CA36I.EnvelopeRight
open import CA36J.Stops
open import CA36T.Histories
open import CA37I.Handing

------------------------------------------------------------------------
-- What is handed over

private
  of-code : Nat → Layout
  of-code n = by (n == 85) (n == 183) (n == 261)
    where
    by : Bool → Bool → Bool → Layout
    by true _    _    = sum-first in-notation bare
    by _    true _    = z-first in-notation bare
    by _    _    true = sum-first in-notation named
    by _    _    _    = z-first in-notation named

  code-back : (l : Layout) → of-code (layout-code l) ≡ l
  code-back (sum-first in-notation bare)  = refl
  code-back (z-first   in-notation bare)  = refl
  code-back (sum-first in-notation named) = refl
  code-back (z-first   in-notation named) = refl

  just-is : {A : Set} {a b : A} → just a ≡ just b → a ≡ b
  just-is {a = a} e = cong (λ { (just c) → c ; nothing → a }) e

  handed-is : {t t′ : List Symbol} → handed t ≡ handed t′ → t ≡ t′
  handed-is {t} e = cong (λ { (handed c) → c ; (held _) → t }) e

same-are : (l l′ : Layout) → same-layout l l′ ≡ true → l ≡ l′
same-are l l′ e = trans (sym (code-back l)) (trans (cong of-code (same-number (layout-code l) (layout-code l′) e)) (code-back l′))

held-back : (old l : Layout) (inner : List Symbol) → same-layout old l ≡ false → hand-over old (seal l inner) ≡ held (another-layout l)
held-back old l inner n = trans (cong (Hand-over.by old (seal l inner)) (look-sealed l inner)) (cong (λ b → Hand-over.if-same old (seal l inner) b l inner) n)

private
  only-own-layout : (old l : Layout) (inner t : List Symbol) → hand-over old (seal l inner) ≡ handed t → (l ≡ old) × (inner ≡ t)
  only-own-layout old l inner t e = by (same-layout old l) refl (trans (sym (cong (Hand-over.by old (seal l inner)) (look-sealed l inner))) e)
    where
    by : (b : Bool) → same-layout old l ≡ b → Hand-over.if-same old (seal l inner) b l inner ≡ handed t → (l ≡ old) × (inner ≡ t)
    by true  s e = sym (same-are old l s) , handed-is e
    by false s ()

------------------------------------------------------------------------

module _ (R : Row-queries) (q : Row-queries.Query R) (first : Nat) (old : Layout) where
  private Q = queries-of R

  -- A later release may refuse texts without an envelope. If it takes them, then as what they are.
  data Honest (P : Policy) : Set where
    refuses  : Policy.if-untagged P ≡ refuse-untagged → Honest P
    declares : Policy.if-untagged P ≡ taken-as old → Honest P

  data Life : List Request → List (Shown Row) → List Sign → List Symbol → Set where
    so-far    : {rs : List Request} {ls : List Layout} {os : List (Shown Row)} {screen : List Sign} {text : List Symbol}
              → History R q first rs ls os screen text → Life rs os screen text
    began-old : (h : Keeping) (rs : List Request) {text : List Symbol} → text-in (began Q q first h rs) ≡ just text
              → Life rs (lines-in (began Q q first h rs)) (on-screen R q first old (began Q q first h rs)) text
    by-old    : {rs : List Request} {os : List (Shown Row)} {screen : List Sign} {text : List Symbol} → Life rs os screen text
              → {inner : List Symbol} → hand-over old text ≡ handed inner
              → (h : Keeping) (limit : Nat) (ws : List Nat) (rs′ : List Request) {text′ : List Symbol}
              → text-in (went-on Q q first h limit inner ws rs′) ≡ just text′
              → Life (rs ++ rs′) (os ++ lines-in (went-on Q q first h limit inner ws rs′)) (screen ++ on-screen R q first old (went-on Q q first h limit inner ws rs′)) text′
    by-later  : {rs : List Request} {os : List (Shown Row)} {screen : List Sign} {text : List Symbol} → Life rs os screen text
              → (P : Policy) → Honest P
              → (h : Keeping) (limit : Nat) (ws : List Nat) (rs′ : List Request) {l : Layout} {r : Reply Q} {text′ : List Symbol}
              → asked-of R q first P h limit text ws rs′ ≡ written-in l r → seal-if l (text-in r) ≡ just text′
              → Life (rs ++ rs′) (os ++ lines-in r) (screen ++ on-screen R q first l r) text′

  -- What the reader does
  layout-by : Seen → Layout
  layout-by (sealed l _) = l
  layout-by _            = old

  read-knowing : List Symbol → List Sign → Maybe (List Row)
  read-knowing text screen = understood (layout-by (look text)) screen

  ----------------------------------------------------------------------
  -- One layout for the whole screen

  private
    -- What a user has after a process that stored an envelope, and in general
    record Sealed (rs : List Request) (os : List (Shown Row)) (screen : List Sign) (text : List Symbol) : Set where
      constructor sealed-state
      field
        layout : Layout
        inner  : List Symbol
        stored : text ≡ seal layout inner
        kept   : Kept Q q first rs os inner
        looks  : screen ≡ shown layout (rows os)

    data State (rs : List Request) (os : List (Shown Row)) (screen : List Sign) (text : List Symbol) : Set where
      with-envelope : Sealed rs os screen text → State rs os screen text
      as-before     : Kept Q q first rs os text → screen ≡ shown old (rows os) → State rs os screen text

    no-envelope-in : {rs : List Request} {os : List (Shown Row)} {inner : List Symbol} → Kept Q q first rs os inner → look inner ≡ untagged
    no-envelope-in {os = os} k = trans (cong look (its-text Q q first k)) (look-saved (owner-of Q q) first (last-number 0 os))

    unsealed : (l : Layout) (m : Maybe (List Symbol)) {text : List Symbol} → seal-if l m ≡ just text → Σ (List Symbol) λ inner → (m ≡ just inner) × (text ≡ seal l inner)
    unsealed l (just inner) e = inner , (refl , sym (just-is e))
    unsealed l nothing      ()

    layout-of : {P : Policy} → Layout → Answered P Q → Layout
    layout-of _ (written-in l _) = l
    layout-of l (unopened _)     = l
    reply-of : {P : Policy} → Reply Q → Answered P Q → Reply Q
    reply-of _ (written-in _ r) = r
    reply-of r (unopened _)     = r

    written-is : {P : Policy} {l l′ : Layout} {r r′ : Reply Q} → (Answered.written-in {P} {Q} l r) ≡ written-in l′ r′ → (l ≡ l′) × (r ≡ r′)
    written-is {l = l} {r = r} e = cong (layout-of l) e , cong (reply-of r) e

    -- One more process, in the layout of the screen
    longer : {rs : List Request} {os : List (Shown Row)} {screen : List Sign} {inner : List Symbol} (l : Layout) → Kept Q q first rs os inner → screen ≡ shown l (rows os)
           → (h : Keeping) (limit : Nat) (ws : List Nat) (rs′ : List Request) {inner′ : List Symbol} → text-in (went-on Q q first h limit inner ws rs′) ≡ just inner′
           → Kept Q q first (rs ++ rs′) (os ++ lines-in (went-on Q q first h limit inner ws rs′)) inner′
           × (screen ++ on-screen R q first l (went-on Q q first h limit inner ws rs′) ≡ shown l (rows (os ++ lines-in (went-on Q q first h limit inner ws rs′))))
    longer {os = os} {inner = inner} l k s h limit ws rs′ e = and-again k h limit ws rs′ (fst fine) (snd fine) e , trans (cong (_++ shown l (rows new)) s) (sym (trans (cong (shown l) (rows-over os new)) (shown-over l (rows os) (rows new))))
      where
      new = lines-in (went-on Q q first h limit inner ws rs′)
      fine = a-text-tells Q q first k h limit ws rs′ e

    sealed-again : {rs : List Request} {os : List (Shown Row)} {screen : List Sign} {inner : List Symbol} (l : Layout) {l′ : Layout} → Kept Q q first rs os inner → screen ≡ shown l (rows os)
                 → (h : Keeping) (limit : Nat) (ws : List Nat) (rs′ : List Request) {r : Reply Q} {text′ : List Symbol}
                 → l ≡ l′ → went-on Q q first h limit inner ws rs′ ≡ r → seal-if l′ (text-in r) ≡ just text′
                 → Sealed (rs ++ rs′) (os ++ lines-in r) (screen ++ on-screen R q first l′ r) text′
    sealed-again l k s h limit ws rs′ refl refl e =
      let inner′ , (g , i) = unsealed l _ e ; k′ , s′ = longer l k s h limit ws rs′ g in sealed-state l inner′ i k′ s′

    -- A later release and a text without an envelope, whose layout is declared
    from-before : {rs : List Request} {os : List (Shown Row)} {screen : List Sign} {inner : List Symbol} (l : Layout) → Kept Q q first rs os inner → screen ≡ shown l (rows os)
                → (P : Policy) → ((l′ : Layout) → Policy.if-untagged P ≡ taken-as l′ → l ≡ l′)
                → (h : Keeping) (limit : Nat) (ws : List Nat) (rs′ : List Request) {l′ : Layout} {r : Reply Q} {text′ : List Symbol}
                → asked-of R q first P h limit inner ws rs′ ≡ written-in l′ r → seal-if l′ (text-in r) ≡ just text′
                → Sealed (rs ++ rs′) (os ++ lines-in r) (screen ++ on-screen R q first l′ r) text′
    from-before {inner = inner} l k s P declared h limit ws rs′ {l′} {r} a e =
      by (Policy.if-untagged P) refl (trans (sym (cong (λ s → opened-with P f (choose P inner s)) (no-envelope-in k))) a)
      where
      f = λ i → go-on h limit as-stored q i (calls ws ++ pages rs′)
      by : (u : Untagged) → Policy.if-untagged P ≡ u → opened-with P f (Choose.legacy P inner u) ≡ written-in l′ r → Sealed _ _ _ _
      by (taken-as l″)   i a = sealed-again l k s h limit ws rs′ (trans (declared l″ i) (fst (written-is a))) (snd (written-is a)) e
      by refuse-untagged i ()

    from-envelope : {rs : List Request} {os : List (Shown Row)} {screen : List Sign} {text : List Symbol} → Sealed rs os screen text
                  → (P : Policy) (h : Keeping) (limit : Nat) (ws : List Nat) (rs′ : List Request) {l′ : Layout} {r : Reply Q} {text′ : List Symbol}
                  → asked-of R q first P h limit text ws rs′ ≡ written-in l′ r → seal-if l′ (text-in r) ≡ just text′
                  → Sealed (rs ++ rs′) (os ++ lines-in r) (screen ++ on-screen R q first l′ r) text′
    from-envelope (sealed-state l inner i k s) P h limit ws rs′ {l′} {r} a e =
      let j , g = accepted-in P (λ t → go-on h limit as-stored q t (calls ws ++ pages rs′)) l l′ inner r (trans (cong (λ t → asked-of R q first P h limit t ws rs′) (sym i)) a)
      in sealed-again l k s h limit ws rs′ j g e

    taken-is : {l l′ : Layout} → taken-as l ≡ taken-as l′ → l ≡ l′
    taken-is {l} e = cong (λ { (taken-as l) → l ; refuse-untagged → l }) e

    after-history : {rs : List Request} {ls : List Layout} {os : List (Shown Row)} {screen : List Sign} {text : List Symbol} → History R q first rs ls os screen text → Sealed rs os screen text
    after-history (opened-by P h rs {l} {r} a e) = by (fst (written-is a)) (snd (written-is a)) e
      where
      by : {l′ : Layout} {r′ : Reply Q} {text : List Symbol} → Policy.now P ≡ l′ → began Q q first h rs ≡ r′ → seal-if l′ (text-in r′) ≡ just text → Sealed rs (lines-in r′) (on-screen R q first l′ r′) text
      by refl refl e = let inner , (g , i) = unsealed (Policy.now P) _ e in sealed-state (Policy.now P) inner i (begun h rs g) refl
    after-history (moved k l P t h limit ws rs′ a e) = from-before l k refl P (λ l′ i → taken-is (trans (sym t) i)) h limit ws rs′ a e
    after-history (then-by past P h limit ws rs′ a e) = from-envelope (after-history past) P h limit ws rs′ a e

    -- What is handed over
    ready-for-old : {rs : List Request} {os : List (Shown Row)} {screen : List Sign} {text t : List Symbol} → State rs os screen text → hand-over old text ≡ handed t
                  → Kept Q q first rs os t × (screen ≡ shown old (rows os))
    ready-for-old {rs} {os} {screen} {t = t} (with-envelope (sealed-state l inner i k s)) e =
      let j , g = only-own-layout old l inner t (trans (cong (hand-over old) (sym i)) e)
      in subst (Kept Q q first rs os) g k , trans s (cong (λ l → shown l (rows os)) j)
    ready-for-old {rs} {os} {text = text} (as-before k s) e = subst (Kept Q q first rs os) (handed-is (trans (cong (Hand-over.by old text) (sym (no-envelope-in k))) e)) k , s

    known : {rs : List Request} {os : List (Shown Row)} {screen : List Sign} {text : List Symbol} → Life rs os screen text → State rs os screen text
    known (so-far past)      = with-envelope (after-history past)
    known (began-old h rs e) = as-before (begun h rs e) refl
    known (by-old past e h limit ws rs′ g) =
      let k , s = ready-for-old (known past) e ; k′ , s′ = longer old k s h limit ws rs′ g in as-before k′ s′
    known (by-later past P honest h limit ws rs′ a e) with known past
    ... | with-envelope e₀ = with-envelope (from-envelope e₀ P h limit ws rs′ a e)
    ... | as-before k s   = with-envelope (from-before old k s P (declared honest) h limit ws rs′ a e)
      where
      declared : Honest P → (l′ : Layout) → Policy.if-untagged P ≡ taken-as l′ → old ≡ l′
      declared (declares i) l′ j = taken-is (trans (sym i) j)
      declared (refuses i)  l′ j = ⊥-elim (differ (trans (sym i) j))
        where
        differ : refuse-untagged ≡ taken-as l′ → ⊥
        differ ()

  ----------------------------------------------------------------------

  module _ {rs : List Request} {os : List (Shown Row)} {screen : List Sign} {text : List Symbol} (life : Life rs os screen text) where

    one-reading : (read-knowing text screen ≡ just (answers (whole Q q first rs))) × (last-status cut os ≡ status (whole Q q first rs))
    one-reading = by (known life)
      where
      read : (l : Layout) {inner : List Symbol} → layout-by (look text) ≡ l → screen ≡ shown l (rows os) → Kept Q q first rs os inner → read-knowing text screen ≡ just (answers (whole Q q first rs))
      read l i s k = trans (cong (λ l → understood l screen) i) (trans (cong (understood l) (trans s (cong (shown l) (fst (as-one Q q first k))))) (read-back l _))
      by : State rs os screen text → (read-knowing text screen ≡ just (answers (whole Q q first rs))) × (last-status cut os ≡ status (whole Q q first rs))
      by (with-envelope (sealed-state l inner i k s)) = read l (cong layout-by (trans (cong look i) (look-sealed l inner))) s k , snd (as-one Q q first k)
      by (as-before k s) = read old (cong layout-by (no-envelope-in k)) s k , snd (as-one Q q first k)

    handed-right : {t : List Symbol} → hand-over old text ≡ handed t → Kept Q q first rs os t × (screen ≡ shown old (rows os))
    handed-right = ready-for-old (known life)

    -- A step in the old release after the hand-over
    record Goes-back (t : List Symbol) (h : Keeping) (limit : Nat) (ws : List Nat) (rs′ : List Request) : Set where
      field
        next : List Symbol
        gave : text-in (went-on Q q first h limit t ws rs′) ≡ just next
        then : Life (rs ++ rs′) (os ++ lines-in (went-on Q q first h limit t ws rs′)) (screen ++ on-screen R q first old (went-on Q q first h limit t ws rs′)) next

    back-and-on : {t : List Symbol} → hand-over old text ≡ handed t → (h : Keeping) (limit : Nat) (ws : List Nat) (rs′ : List Request)
                → within limit t ≡ true → last-number 0 os ≤ sum ws → Goes-back t h limit ws rs′
    back-and-on e h limit ws rs′ s p =
      let n , g = goes-on-so Q q first (fst (handed-right e)) h limit ws rs′ s p in record { next = n ; gave = g ; then = by-old life e h limit ws rs′ g }
