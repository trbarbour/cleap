{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36I, what an envelope fixes. For every layout, text, owner and policy:
--
--   `look-sealed`, `look-only`   an envelope is read as what was sealed, and nothing else is;
--   `one-sealed`                 so one envelope has one layout and one text;
--   `look-saved`, `old-readers`  a text from before has no envelope, and a reader from before
--                                admits no envelope;
--   `one-changed`, `two-exchanged`   one wrong symbol, or two neighbours that changed places, is
--                                noticed anywhere, also in the code of the layout;
--   `opened-in`                  whatever the policy, a sealed text is opened in its own layout;
--   `mismatch`                   or not at all, if the policy refuses other layouts;
--   `nothing-tells`              no function of a text from before can find its layout.
module CA36I.EnvelopeRight where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Agda.Builtin.Nat using (_==_)
open import CA22B.Text using (Symbol; code; write; symbol; same-number)
open import Saved.Check as Check using (run; closed-is-1)
open import Saved.Header using (First; Owner; belongs-to; save; admit; admitted)
open import Saved.HeaderRight using (only-own)
open import Saved.Opening using (Queries)
open import Saved.Replies
open import CA36I.Layouts
open import CA36I.Envelope
open Symbol

private
  one-symbol : (c d : Symbol) → code c ≡ code d → c ≡ d
  one-symbol c d e = trans (sym (back c)) (trans (cong symbol e) (back d))
    where
    back : (c : Symbol) → symbol (code c) ≡ c
    back d0  = refl
    back d1  = refl
    back d2  = refl
    back d3  = refl
    back d4  = refl
    back d5  = refl
    back d6  = refl
    back d7  = refl
    back d8  = refl
    back d9  = refl
    back end = refl

  without-is : (ps cs rest : List Symbol) → without ps cs ≡ just rest → cs ≡ ps ++ rest
  without-is []       cs       rest e = cong (λ { (just r) → r ; nothing → cs }) e
  without-is (p ∷ ps) (c ∷ cs) rest e with code p == code c | same-number (code p) (code c)
  without-is (p ∷ ps) (c ∷ cs) rest e  | true  | s = trans (cong (_∷ cs) (sym (one-symbol p c (s refl)))) (cong (p ∷_) (without-is ps cs rest e))
  without-is (p ∷ ps) (c ∷ cs) rest () | false | _

  layout-in : Layout → Seen → Layout
  layout-in _ (sealed l _) = l
  layout-in l _            = l
  text-in : List Symbol → Seen → List Symbol
  text-in _ (sealed _ t) = t
  text-in t _            = t

look-sealed : (l : Layout) (text : List Symbol) → look (seal l text) ≡ sealed l text
look-sealed (sum-first in-notation bare)  text = refl
look-sealed (z-first   in-notation bare)  text = refl
look-sealed (sum-first in-notation named) text = refl
look-sealed (z-first   in-notation named) text = refl

look-only : (cs : List Symbol) (l : Layout) (text : List Symbol) → look cs ≡ sealed l text → cs ≡ seal l text
look-only cs l text e = first (without (write (0 ∷ [])) cs) refl e
  where
  third : (ls : List Layout) (cs : List Symbol) → found ls cs ≡ sealed l text → cs ≡ write (layout-code l ∷ []) ++ text
  third []        cs ()
  third (l′ ∷ ls) cs e = by (without (write (layout-code l′ ∷ [])) cs) refl e
    where
    by : (m : Maybe (List Symbol)) → without (write (layout-code l′ ∷ [])) cs ≡ m → Found.by l′ ls cs m ≡ sealed l text → cs ≡ write (layout-code l ∷ []) ++ text
    by (just t) w e = trans (without-is _ cs t w) (cong (λ s → write (layout-code (layout-in l′ s) ∷ []) ++ text-in t s) e)
    by nothing  w e = third ls cs e
  second : (rest : List Symbol) (m : Maybe (List Symbol)) → without (write (envelope-version ∷ [])) rest ≡ m → Look.in-version cs m ≡ sealed l text
         → rest ≡ write (envelope-version ∷ layout-code l ∷ []) ++ text
  second rest (just more) w e = trans (without-is _ rest more w) (cong (λ r → d1 ∷ end ∷ r) (third layouts more e))
  second rest nothing     w ()
  first : (m : Maybe (List Symbol)) → without (write (0 ∷ [])) cs ≡ m → Look.by cs m ≡ sealed l text → cs ≡ seal l text
  first (just rest) w e = trans (without-is _ cs rest w) (cong (λ r → d0 ∷ end ∷ r) (second rest _ refl e))
  first nothing     w ()

one-sealed : (l l′ : Layout) (t t′ : List Symbol) → seal l t ≡ seal l′ t′ → (l ≡ l′) × (t ≡ t′)
one-sealed l l′ t t′ e = cong (layout-in l) both-ways , cong (text-in t) both-ways
  where
  both-ways : sealed l t ≡ sealed l′ t′
  both-ways = trans (sym (look-sealed l t)) (trans (cong look e) (look-sealed l′ t′))

------------------------------------------------------------------------
-- Texts from before, and readers from before

look-saved : (o : Owner) (first T : Nat) → look (save o first T) ≡ untagged
look-saved o first T = refl

old-readers : (limit : Nat) (w : First) (o : Owner) (l : Layout) (text : List Symbol) {first T : Nat} → admit limit w o (seal l text) ≡ admitted first T → ⊥
old-readers limit w o l text {first} {T} e = differ (only-own limit w o (seal l text) e)
  where
  differ : seal l text ≡ save o first T → ⊥
  differ e = from (cong begins e)
    where
    begins : List Symbol → Bool
    begins (d0 ∷ _) = true
    begins _        = false
    from : true ≡ false → ⊥
    from ()

-- One text, whichever way its rows were written. So whatever finds a layout from the text alone is wrong for some layout.
nothing-tells : (find : List Symbol → Layout) (text : List Symbol) → Σ Layout λ l → find text ≡ l → ⊥
nothing-tells find text = by (find text)
  where
  by : (l : Layout) → Σ Layout λ l′ → l ≡ l′ → ⊥
  by (sum-first in-notation _) = (z-first in-notation bare) , λ ()
  by (z-first in-notation _)   = (sum-first in-notation bare) , λ ()

------------------------------------------------------------------------
-- Damage

module _ (o o′ : Owner) (l l′ : Layout) (first T first′ T′ : Nat) where
  private
    gives-1 : (l : Layout) (o : Owner) (first T : Nat) → run 0 (seal l (save o first T)) ≡ 1
    gives-1 (sum-first in-notation bare)  o first T = closed-is-1 (write (belongs-to o ++ first ∷ T ∷ []))
    gives-1 (z-first   in-notation bare)  o first T = closed-is-1 (write (belongs-to o ++ first ∷ T ∷ []))
    gives-1 (sum-first in-notation named) o first T = closed-is-1 (write (belongs-to o ++ first ∷ T ∷ []))
    gives-1 (z-first   in-notation named) o first T = closed-is-1 (write (belongs-to o ++ first ∷ T ∷ []))

    one-sum : (cs ds : List Symbol) → cs ≡ seal l (save o first T) → ds ≡ seal l′ (save o′ first′ T′) → run 0 cs ≡ run 0 ds
    one-sum cs ds e e′ = trans (trans (cong (run 0) e) (gives-1 l o first T)) (sym (trans (cong (run 0) e′) (gives-1 l′ o′ first′ T′)))

  one-changed : (cs ds : List Symbol) (c d : Symbol) → cs ++ c ∷ ds ≡ seal l (save o first T) → cs ++ d ∷ ds ≡ seal l′ (save o′ first′ T′) → c ≡ d
  one-changed cs ds c d e e′ = Check.one-changed cs ds c d (one-sum _ _ e e′)

  two-exchanged : (cs ds : List Symbol) (c d : Symbol) → cs ++ c ∷ d ∷ ds ≡ seal l (save o first T) → cs ++ d ∷ c ∷ ds ≡ seal l′ (save o′ first′ T′) → c ≡ d
  two-exchanged cs ds c d e e′ = Check.two-exchanged cs ds c d (one-sum _ _ e e′)

------------------------------------------------------------------------
-- Policies

module _ (P : Policy) where
  open Policy P

  private
    chosen-layout : Layout → Choice → Layout
    chosen-layout _ (open-as l _) = l
    chosen-layout l _             = l
    chosen-text : List Symbol → Choice → List Symbol
    chosen-text _ (open-as _ t) = t
    chosen-text t _             = t

    only-theirs : (l l′ : Layout) (t t′ : List Symbol) (b : Bool) (other : Other) → Chosen.if-now P [] l t b other ≡ open-as l′ t′ → (l ≡ l′) × (t ≡ t′)
    only-theirs l l′ t t′ true  _           e = cong (chosen-layout l) e , cong (chosen-text t) e
    only-theirs l l′ t t′ false keep-theirs e = cong (chosen-layout l) e , cong (chosen-text t) e
    only-theirs l l′ t t′ false refuse-other ()

  opened-in : (l l′ : Layout) (text t′ : List Symbol) → choose P (seal l text) (look (seal l text)) ≡ open-as l′ t′ → (l ≡ l′) × (text ≡ t′)
  opened-in l l′ text t′ e = only-theirs l l′ text t′ (same-layout now l) if-other (trans (cong (choose P (seal l text)) (sym (look-sealed l text))) e)

  module _ {Q : Queries} where
    open Queries Q

    -- The same for a request. `accepted` says that it was answered in a layout.
    accepted-in : (f : List Symbol → Asked Q) (l l′ : Layout) (text : List Symbol) (r : Reply Q)
                → opened-with P f (choose P (seal l text) (look (seal l text))) ≡ written-in l′ r → (l ≡ l′) × (reply Q (f text) ≡ r)
    accepted-in f l l′ text r e = by (choose P (seal l text) (look (seal l text))) refl e
      where
      layout-of : Answered P Q → Layout
      layout-of (written-in l _) = l
      layout-of (unopened _)     = l
      reply-of : Answered P Q → Reply Q
      reply-of (written-in _ r) = r
      reply-of (unopened _)     = r
      by : (c : Choice) → choose P (seal l text) (look (seal l text)) ≡ c → opened-with P f c ≡ written-in l′ r → (l ≡ l′) × (reply Q (f text) ≡ r)
      by (not-opened why) _ ()
      by (open-as l₁ t₁)  c e = let i , j = opened-in l l₁ text t₁ c in trans i (cong layout-of e) , trans (cong (λ t → reply Q (f t)) j) (cong reply-of e)

    -- Another layout, and a policy that refuses them: no reply, so no page and no text to store
    mismatch : (f : List Symbol → Asked Q) (l : Layout) (text : List Symbol) → if-other ≡ refuse-other → same-layout now l ≡ false
             → opened-with P f (choose P (seal l text) (look (seal l text))) ≡ unopened (another-layout l)
    mismatch f l text e n = trans (cong (λ s → opened-with P f (choose P (seal l text) s)) (look-sealed l text)) (by (same-layout now l) if-other n e)
      where
      by : (b : Bool) (other : Other) → b ≡ false → other ≡ refuse-other → opened-with P f (Chosen.if-now P (seal l text) l text b other) ≡ unopened (another-layout l)
      by false refuse-other _ _ = refl
      by true  _            () _
      by false keep-theirs  _ ()

    -- The layout of now: always taken
    same-now : (f : List Symbol → Asked Q) (text : List Symbol) → opened-with P f (choose P (seal now text) (look (seal now text))) ≡ written-in now (reply Q (f text))
    same-now f text = trans (cong (λ s → opened-with P f (choose P (seal now text) s)) (look-sealed now text)) (cong (λ b → opened-with P f (Chosen.if-now P (seal now text) now text b if-other)) (itself now))
      where
      itself : (l : Layout) → same-layout l l ≡ true
      itself (sum-first in-notation bare)  = refl
      itself (z-first   in-notation bare)  = refl
      itself (sum-first in-notation named) = refl
      itself (z-first   in-notation named) = refl

    -- A text from before, for a caller that answers for its layout, and for one that doesn't
    legacy-taken : (f : List Symbol → Asked Q) (o : Owner) (first T : Nat) (l : Layout) → if-untagged ≡ taken-as l
                 → opened-with P f (choose P (save o first T) (look (save o first T))) ≡ written-in l (reply Q (f (save o first T)))
    legacy-taken f o first T l e = cong (λ u → opened-with P f (Choose.legacy P (save o first T) u)) e

    legacy-refused : (f : List Symbol → Asked Q) (o : Owner) (first T : Nat) → if-untagged ≡ refuse-untagged
                   → opened-with P f (choose P (save o first T) (look (save o first T))) ≡ unopened no-envelope
    legacy-refused f o first T e = cong (λ u → opened-with P f (Choose.legacy P (save o first T) u)) e
