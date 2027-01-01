{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38J, what CA37T.Desk displays is what CA38J.Lines.printed says, if three facts about
-- Agda's primitive strings hold. Agda computes these primitives on closed strings only, and has no
-- laws for them. So the facts are the fields of a record here, and no module assumes that there is
-- one. CA38J.Controls has instances, and ca38j/run.py tests the compiled primitives.
--
--   `line-is`, `stored-is`   one line of Saved.Driver, and the text at the end;
--   `said-is`                the whole output of one command of CA37T.Desk.
module CA38J.Printed where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime using (Status; exhausted; cut)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList; primStringAppend; primShowNat)
open import CA10F.Program using (showStatus)
open import CA22B.Text using (Symbol)
open import CA22M.Client using (Shown; answered; there; missing; no-such-number)
open import CA35I.Bundles using (Bundle)
open import CA36I.Envelope
open import CA36I.Layouts hiding (x; y; z)
open import CA36I.Program using (bundle-rows; why-unopened)
open import CA37I.Adapter using (old)
open import CA37T.Owner using (Done; shows; not-opened; not-latest)
open import CA37T.Desk using (in-layout; reply-in; said)
open import CA38J.Lines
open import Saved.Driver using (values) renaming (line to display; stored to display-text; letters to text-letters; reason to why-refused)
open import Saved.Header using (Refusal)
open import Saved.Replies using (Reply; Told; refused; told; judged; ends-with; _then_)
open Symbol
open Refusal

private
  chars = primStringToList

  over : (as bs cs : List Char) → (as ++ bs) ++ cs ≡ as ++ (bs ++ cs)
  over []       bs cs = refl
  over (a ∷ as) bs cs = cong (a ∷_) (over as bs cs)

record Strings : Set where
  field
    appended : (a b : String) → chars (primStringAppend a b) ≡ chars a ++ chars b
    listed   : (ss : List Sign) → chars (primStringFromList (letters ss)) ≡ letters ss
    numbered : (n : Nat) → chars (primShowNat n) ≡ decimal n

module _ (S : Strings) where
  open Strings S

  private
    as-signs : (t : List Symbol) → text-letters t ≡ letters (digits-as t)
    as-signs []       = refl
    as-signs (c ∷ cs) = trans (cong (_∷ text-letters cs) (one c)) (cong (letter (digit c) ∷_) (as-signs cs))
      where
      one : (c : Symbol) → Saved.Driver.letter c ≡ letter (digit c)
      one d0 = refl
      one d1 = refl
      one d2 = refl
      one d3 = refl
      one d4 = refl
      one d5 = refl
      one d6 = refl
      one d7 = refl
      one d8 = refl
      one d9 = refl
      one end = refl

    letters-over : (ss ts : List Sign) → letters (ss ++ ts) ≡ letters ss ++ letters ts
    letters-over []       ts = refl
    letters-over (s ∷ ss) ts = cong (letter s ∷_) (letters-over ss ts)

    status-is : (w : Status) → chars (showStatus w) ≡ status-word w
    status-is exhausted = refl
    status-is cut       = refl

  module _ (l : Layout) where
    private
      values-are : (vs : List Row) → chars (values (in-layout l) vs) ≡ letters (shown l vs)
      values-are []       = refl
      values-are (v ∷ vs) = trans (appended (primStringFromList (letters (row-as l v))) (primStringAppend " " (values (in-layout l) vs)))
        (trans (cong (_++ chars (primStringAppend " " (values (in-layout l) vs))) (listed (row-as l v)))
        (trans (cong (letters (row-as l v) ++_) (trans (appended " " (values (in-layout l) vs)) (cong (' ' ∷_) (values-are vs))))
               (sym (letters-over (row-as l v) (space ∷ shown l vs)))))

    line-is : (o : Shown Row) → chars (display (in-layout l) o) ≡ printed l (line o) ++ '\n' ∷ []
    line-is (answered vs n w) =
      trans (appended (values (in-layout l) vs) (primStringAppend "| " (primStringAppend (primShowNat n) (primStringAppend " " (primStringAppend (showStatus w) "\n"))))) (trans (cong₂ _++_ (values-are vs)
        (trans (appended "| " (primStringAppend (primShowNat n) (primStringAppend " " (primStringAppend (showStatus w) "\n")))) (cong (λ cs → '|' ∷ ' ' ∷ cs) (trans (appended (primShowNat n) (primStringAppend " " (primStringAppend (showStatus w) "\n"))) (cong₂ _++_ (numbered n)
          (trans (appended " " (primStringAppend (showStatus w) "\n")) (cong (' ' ∷_) (trans (appended (showStatus w) "\n") (cong (_++ '\n' ∷ []) (status-is w))))))))))
        (trans (cong (λ cs → letters (shown l vs) ++ '|' ∷ ' ' ∷ cs) (sym (over (decimal n) (' ' ∷ status-word w) ('\n' ∷ []))))
               (sym (over (letters (shown l vs)) ('|' ∷ ' ' ∷ (decimal n ++ ' ' ∷ status-word w)) ('\n' ∷ [])))))
      where
      cong₂ : {A B C : Set} (f : A → B → C) {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
      cong₂ f refl refl = refl
    line-is there          = refl
    line-is (missing n)    = trans (appended "missing " (primStringAppend (primShowNat n) "\n")) (cong (chars "missing " ++_) (trans (appended (primShowNat n) "\n") (cong (_++ '\n' ∷ []) (numbered n))))
    line-is no-such-number = refl

    text-said : Maybe (List Symbol) → Said
    text-said (just t) = text t
    text-said nothing  = remark no-text

    stored-is : (m : Maybe (List Symbol)) → chars (display-text (in-layout l) m) ≡ printed l (text-said m) ++ '\n' ∷ []
    stored-is (just t) = trans (appended (primStringFromList (text-letters t)) "\n") (cong (_++ '\n' ∷ []) (trans (cong (λ cs → chars (primStringFromList cs)) (as-signs t)) (listed (digits-as t))))
    stored-is nothing  = refl

    all-said : Told (queries-of bundle-rows) → Maybe (List Symbol) → List Said
    all-said (ends-with _) m = text-said m ∷ []
    all-said (o then t)    m = line o ∷ all-said t m

    told-is : (t : Told (queries-of bundle-rows)) (m : Maybe (List Symbol)) → chars (reply-in l (told t) m) ≡ printed-all l (all-said t m)
    told-is (ends-with _) m = stored-is m
    told-is (o then t)    m = trans (appended (display (in-layout l) o) (reply-in l (told t) m)) (trans (cong (_++ chars (reply-in l (told t) m)) (line-is o))
      (trans (over (printed l (line o)) ('\n' ∷ []) _) (cong (λ cs → printed l (line o) ++ '\n' ∷ cs) (told-is t m))))

    refused-is : (why : Refusal) → chars (why-refused why) ≡ printed l (remark (refused why)) ++ '\n' ∷ []
    refused-is too-long       = refl
    refused-is malformed      = refl
    refused-is other-format   = refl
    refused-is damaged        = refl
    refused-is other-counting = refl
    refused-is other-program  = refl
    refused-is other-query    = refl
    refused-is other-first    = refl

    unopened-is : (why : Unopened) → chars (why-unopened why) ≡ printed l (remark (not-opened why)) ++ '\n' ∷ []
    unopened-is no-envelope       = refl
    unopened-is an-other-version  = refl
    unopened-is an-unknown-layout = refl
    unopened-is (another-layout (sum-first in-notation bare))  = refl
    unopened-is (another-layout (z-first   in-notation bare))  = refl
    unopened-is (another-layout (sum-first in-notation named)) = refl
    unopened-is (another-layout (z-first   in-notation named)) = refl

  -- The output of one command. The layout is that of its rows, and where there are no rows, any.
  -- A verdict on a text is no reply to a command of CA37T.
  data Says (q : Bundle) (first : Nat) : Done bundle-rows q first old → Layout → List Said → Set where
    with-lines : {l : Layout} {t : Told (queries-of bundle-rows)} {m : Maybe (List Symbol)} {now : _} → Says q first (shows l (told t) m now) l (all-said l t m)
    why-not    : {l l′ : Layout} {why : Refusal} {m : Maybe (List Symbol)} {now : _} → Says q first (shows l (refused why) m now) l′ (remark (refused why) ∷ [])
    unopened   : {l : Layout} {why : Unopened} → Says q first (not-opened why) l (remark (not-opened why) ∷ [])
    another    : {l : Layout} → Says q first not-latest l (remark not-latest ∷ [])

  said-is : {q : Bundle} {first : Nat} {d : Done bundle-rows q first old} {l : Layout} {ss : List Said} → Says q first d l ss → chars (said q first d) ≡ printed-all l ss
  said-is {l = l} (with-lines {t = t} {m}) = told-is l t m
  said-is {l = l} (why-not {why = why})    = refused-is l why
  said-is {l = l} (unopened {why = why})   = unopened-is l why
  said-is another                          = refl
