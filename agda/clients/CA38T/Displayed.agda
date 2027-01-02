{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38T, the characters that CA37T.Desk displays for a command are those of CA38T.Recorded's
-- `output`, for any state, release and command. The premise is CA38J.Printed.Strings: three facts
-- about Agda's primitive strings, which Agda can't prove.
module CA38T.Displayed where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Agda.Builtin.String using (primStringToList)
open import CA22B.Text using (Symbol)
open import CA22M.Client using (Event)
open import CA35I.Bundles using (Bundle)
open import CA35I.Whole using (end-of; text-in)
open import CA36I.Envelope using (queries-of)
open import CA36I.Layouts using (Layout)
open import CA36I.Program using (bundle-rows)
open import CA37I.Adapter using (old)
open import CA37J.Owner using (Held; Command; command)
open import CA37T.Desk using (said)
open import CA37T.Owner
open import CA38I.Through using (Way; refuses; asks; through; way; perform-is; events-of; from-start; from-text)
open import CA38J.Lines using (Said; printed-all)
open import CA38J.Printed
open import CA38T.Recorded using (output; all-lines)
open import Saved.Header using (as-stored)
open import Saved.Opening using (open-text; refused; opened; from-the-start)
open import Saved.Replies using (Told; ends-with; _then_; Reply; run-on)

module _ (S : Strings) (q : Bundle) (first : Nat) where
  private
    Q = queries-of bundle-rows

    same-lines : (l : Layout) (t : Told Q) (m : Maybe (List Symbol)) → all-said S l t m ≡ all-lines bundle-rows q first old t (CA38T.Recorded.text-said bundle-rows q first old m ∷ [])
    same-lines l (ends-with _) (just _) = refl
    same-lines l (ends-with _) nothing  = refl
    same-lines l (o then t)    m        = cong (Said.line o ∷_) (same-lines l t m)

    Same : Done bundle-rows q first old → Set
    Same d = primStringToList (said q first d) ≡ output bundle-rows q first old d

    of-told : (l : Layout) (t : Told Q) (m : Maybe (List Symbol)) (now : Held) → Same (shows l (Saved.Replies.told t) m now)
    of-told l t m now = trans (said-is S {q} {first} (with-lines {l = l} {t} {m} {now})) (cong (printed-all l) (same-lines l t m))

    stores = CA38I.Through.stored bundle-rows q first old

    now : Held → Layout → CA38I.Through.Stores bundle-rows q first old → Reply Q → Held
    now was l s r = next bundle-rows q first old was r (stores s (text-in r))

    of-way : (was : Held) (w : Way bundle-rows q first old) (es : List Event) → Same (through bundle-rows q first old was w es)
    of-way was (refuses nothing)            es = said-is S {q} {first} {l = old} another
    of-way was (refuses (just why))         es = said-is S {q} {first} (unopened {l = old} {why})
    of-way was (asks l s (from-start h))    es = of-told l t (stores s (end-of t)) (now was l s (Saved.Replies.told t))
      where t = run-on Q es (from-the-start Q q first h)
    of-way was (asks l s (from-text h n t)) es with open-text Q n as-stored q h t
    ... | refused why = said-is S {q} {first} (why-not {l = l} {l} {why} {stores s nothing} {now was l s (Saved.Replies.refused why)})
    ... | opened r    = of-told l (run-on Q es r) (stores s (end-of (run-on Q es r))) (now was l s (Saved.Replies.told (run-on Q es r)))

  as-displayed : (was : Held) (v : Release) (c : Command) → primStringToList (said q first (perform bundle-rows q first old was v c)) ≡ output bundle-rows q first old (perform bundle-rows q first old was v c)
  as-displayed was v c@(command h limit _ b _) = subst Same (sym (perform-is bundle-rows q first old was v c)) (of-way was (way bundle-rows q first old was v h limit b) (events-of was c))
