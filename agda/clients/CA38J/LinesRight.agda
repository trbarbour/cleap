{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38J, the reader of CA38J.Lines and what is displayed belong together. For every layout:
--
--   `line-back`      what one line says is read back from it;
--   `only-printed`   a line is read only if it has, character code for character code, the form in
--                    which that is displayed. So every other complete line is refused (`refused-else`);
--   `all-back`       the same for any lines, one after the other;
--   `cut-anywhere`   after a cut at any character the lines that ended are read, all of them, and the
--                    rest is what came after the last end of a line;
--   `all-accounted`  and nothing is left out: what was read, printed again, and the rest are the input;
--   `earlier-kept`   a malformed line doesn't harm what was read before it.
--
-- What no such reader can know:
--
--   `all-back`       has any list of lines. So a repeated or a lost line, a wrong number and the lines
--                    of another search are read like the right ones;
--   `either-layout`  a bare row is read in two layouts, as two different rows.
module CA38J.LinesRight where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (Status; exhausted; cut)
open import Agda.Builtin.Char using (Char; primCharToNat)
open import Agda.Builtin.Nat using (_==_)
open import CA13D.Arithmetic using (quotient; _*_; _-_)
open import CA22B.Text as Text using (Symbol; digits; digits-by; read; write; symbol; same-number; itself; both-true)
open import CA22M.Client using (Shown; answered; there; missing; no-such-number)
open import CA36I.Envelope using (no-envelope; an-other-version; an-unknown-layout; another-layout)
open import CA36I.Layouts
open import CA36I.LayoutsRight using (letters-back)
open import CA38J.Lines
open import Saved.Header using (Refusal)
open Symbol
open Refusal

private
  cong₂ : {A B C : Set} (f : A → B → C) {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
  cong₂ f refl refl = refl

  over : {A : Set} (as bs cs : List A) → (as ++ bs) ++ cs ≡ as ++ (bs ++ cs)
  over []       bs cs = refl
  over (a ∷ as) bs cs = cong (a ∷_) (over as bs cs)

------------------------------------------------------------------------
-- Letters of rows, one by one

private
  letter-read : (s : Sign) → sign (letter s) ≡ just s
  letter-read (digit d0) = refl
  letter-read (digit d1) = refl
  letter-read (digit d2) = refl
  letter-read (digit d3) = refl
  letter-read (digit d4) = refl
  letter-read (digit d5) = refl
  letter-read (digit d6) = refl
  letter-read (digit d7) = refl
  letter-read (digit d8) = refl
  letter-read (digit d9) = refl
  letter-read (digit end) = refl
  letter-read comma = refl
  letter-read space = refl
  letter-read x = refl
  letter-read plus = refl
  letter-read y = refl
  letter-read equals = refl
  letter-read z = refl

  signs-read : (ss : List Sign) → signs (letters ss) ≡ just ss
  signs-read []       = refl
  signs-read (s ∷ ss) = cong₂ (Signs.joined (letter s) (letters ss)) (letter-read s) (signs-read ss)

  not-bar : (s : Sign) (cs : List Char) → at-bar (letter s ∷ cs) ≡ with-front (letter s) (at-bar cs)
  not-bar (digit d0) cs = refl
  not-bar (digit d1) cs = refl
  not-bar (digit d2) cs = refl
  not-bar (digit d3) cs = refl
  not-bar (digit d4) cs = refl
  not-bar (digit d5) cs = refl
  not-bar (digit d6) cs = refl
  not-bar (digit d7) cs = refl
  not-bar (digit d8) cs = refl
  not-bar (digit d9) cs = refl
  not-bar (digit end) cs = refl
  not-bar comma cs = refl
  not-bar space cs = refl
  not-bar x cs = refl
  not-bar plus cs = refl
  not-bar y cs = refl
  not-bar equals cs = refl
  not-bar z cs = refl

  not-space : (d : Symbol) (cs : List Char) → at-space (letter (digit d) ∷ cs) ≡ with-front (letter (digit d)) (at-space cs)
  not-space d0 cs = refl
  not-space d1 cs = refl
  not-space d2 cs = refl
  not-space d3 cs = refl
  not-space d4 cs = refl
  not-space d5 cs = refl
  not-space d6 cs = refl
  not-space d7 cs = refl
  not-space d8 cs = refl
  not-space d9 cs = refl
  not-space end cs = refl

  not-end : (s : Sign) → is-end (letter s) ≡ false
  not-end (digit d0) = refl
  not-end (digit d1) = refl
  not-end (digit d2) = refl
  not-end (digit d3) = refl
  not-end (digit d4) = refl
  not-end (digit d5) = refl
  not-end (digit d6) = refl
  not-end (digit d7) = refl
  not-end (digit d8) = refl
  not-end (digit d9) = refl
  not-end (digit end) = refl
  not-end comma = refl
  not-end space = refl
  not-end x = refl
  not-end plus = refl
  not-end y = refl
  not-end equals = refl
  not-end z = refl

  up-to-bar : (ss : List Sign) (cs : List Char) → at-bar (letters ss ++ '|' ∷ cs) ≡ just (letters ss , cs)
  up-to-bar []       cs = refl
  up-to-bar (s ∷ ss) cs = trans (not-bar s _) (cong (with-front (letter s)) (up-to-bar ss cs))

  no-bar : (ss : List Sign) → at-bar (letters ss) ≡ nothing
  no-bar []       = refl
  no-bar (s ∷ ss) = trans (not-bar s _) (cong (with-front (letter s)) (no-bar ss))

  up-to-space : (ds : List Symbol) (cs : List Char) → at-space (letters (digits-as ds) ++ ' ' ∷ cs) ≡ just (letters (digits-as ds) , cs)
  up-to-space []       cs = refl
  up-to-space (d ∷ ds) cs = trans (not-space d _) (cong (with-front (letter (digit d))) (up-to-space ds cs))

------------------------------------------------------------------------
-- Numbers

private
  digits-over    : (fuel n : Nat) (ds cs : List Symbol) → digits fuel n ds ++ cs ≡ digits fuel n (ds ++ cs)
  digits-by-over : (fuel n q : Nat) (ds cs : List Symbol) → digits-by fuel n q ds ++ cs ≡ digits-by fuel n q (ds ++ cs)
  digits-over zero       n ds cs = refl
  digits-over (suc fuel) n ds cs = digits-by-over fuel n (quotient n 9) ds cs
  digits-by-over fuel n zero    ds cs = refl
  digits-by-over fuel n (suc q) ds cs = digits-over fuel (suc q) (symbol (n - suc q * 10) ∷ ds) cs

  of-digits : (cs : List Symbol) → numbers-in (digits-as cs) ≡ cs
  of-digits []       = refl
  of-digits (c ∷ cs) = cong (c ∷_) (of-digits cs)

number-back : (n : Nat) → number-from (decimal n) ≡ just n
number-back n = trans (cong (Number-from.by (decimal n)) (signs-read (numeral n)))
  (cong one-of (trans (cong read (trans (cong (_++ end ∷ []) (of-digits (digits (suc n) n []))) (digits-over (suc n) n [] (end ∷ [])))) (Text.read-back (n ∷ []))))

------------------------------------------------------------------------
-- One line

private
  status-back : (w : Status) → status-from (status-word w) ≡ just w
  status-back exhausted = refl
  status-back cut       = refl

  digits-only : (t : List Symbol) → only-digits (digits-as t) ≡ just t
  digits-only []       = refl
  digits-only (c ∷ cs) = cong (Only-digits.by c (digits-as cs)) (digits-only cs)

  chars-same : (cs : List Char) → same-chars cs cs ≡ true
  chars-same []       = refl
  chars-same (c ∷ cs) = trans (cong (_&& same-chars cs cs) (itself (primCharToNat c))) (chars-same cs)

module _ (l : Layout) where
  private
    guessed : (s : Said) → guess l (printed l s) ≡ just s
    guessed (line (answered vs n w)) =
      trans (cong (Guess.by l (printed l (line (answered vs n w)))) (up-to-bar (shown l vs) _))
      (trans (cong (λ m → ended m (just ([] , decimal n ++ ' ' ∷ status-word w))) (letters-back l vs))
      (trans (cong (Ended.by (just vs) (decimal n ++ ' ' ∷ status-word w)) (up-to-space (digits (suc n) n []) (status-word w)))
             (cong₂ (page-of (just vs)) (number-back n) (status-back w))))
    guessed (line there)          = refl
    guessed (line (missing n))    = trans (cong (λ m → Guess.by l (printed l (line (missing n))) (front m)) (no-bar (numeral n))) (cong missing-as (number-back n))
      where
      front : Split → Split
      front m = with-front 'm' (with-front 'i' (with-front 's' (with-front 's' (with-front 'i' (with-front 'n' (with-front 'g' (with-front ' ' m)))))))
    guessed (line no-such-number) = refl
    guessed (text t) = trans (cong (Guess.by l (printed l (text t))) (no-bar (digits-as t)))
      (trans (cong (Without-bar.by l (printed l (text t))) (signs-read (digits-as t))) (cong (Without-bar.as-text l (printed l (text t))) (digits-only t)))
    guessed (remark no-text)                  = refl
    guessed (remark (refused too-long))       = refl
    guessed (remark (refused malformed))      = refl
    guessed (remark (refused other-format))   = refl
    guessed (remark (refused damaged))        = refl
    guessed (remark (refused other-counting)) = refl
    guessed (remark (refused other-program))  = refl
    guessed (remark (refused other-query))    = refl
    guessed (remark (refused other-first))    = refl
    guessed (remark (not-opened no-envelope))       = refl
    guessed (remark (not-opened an-other-version))  = refl
    guessed (remark (not-opened an-unknown-layout)) = refl
    guessed (remark (not-opened (another-layout (sum-first in-notation bare))))  = refl
    guessed (remark (not-opened (another-layout (z-first   in-notation bare))))  = refl
    guessed (remark (not-opened (another-layout (sum-first in-notation named)))) = refl
    guessed (remark (not-opened (another-layout (z-first   in-notation named)))) = refl
    guessed (remark not-latest)         = refl
    guessed (remark not-of-this-search) = refl
    guessed (remark not-a-request)      = refl

  line-back : (s : Said) → read-line l (printed l s) ≡ just s
  line-back s = trans (cong (confirmed l (printed l s)) (guessed s)) (cong (λ b → only-if-so b s) (chars-same (printed l s)))

  one-display : (s s′ : Said) → printed l s ≡ printed l s′ → s ≡ s′
  one-display s s′ e = cong (the s) (trans (sym (line-back s)) (trans (cong (read-line l) e) (line-back s′)))
    where
    the : Said → Maybe Said → Said
    the a (just b) = b
    the a nothing  = a

-- The codes of some characters. Two characters with one code are one character. Agda has that only
-- as a primitive outside the modules that the audit trusts, so here it stays with codes.
codes : List Char → List Nat
codes []       = []
codes (c ∷ cs) = primCharToNat c ∷ codes cs

private
  same-codes : (cs ds : List Char) → same-chars cs ds ≡ true → codes cs ≡ codes ds
  same-codes []       []       e = refl
  same-codes (c ∷ cs) (d ∷ ds) e = let p , q = both-true e in cong₂ _∷_ (same-number (primCharToNat c) (primCharToNat d) p) (same-codes cs ds q)

module _ (l : Layout) where

  only-printed : (cs : List Char) (s : Said) → read-line l cs ≡ just s → codes (printed l s) ≡ codes cs
  only-printed cs s = by (guess l cs)
    where
    by : (m : Maybe Said) → confirmed l cs m ≡ just s → codes (printed l s) ≡ codes cs
    by nothing   ()
    by (just s′) e = if (same-chars (printed l s′) cs) refl e
      where
      if : (b : Bool) → same-chars (printed l s′) cs ≡ b → only-if-so b s′ ≡ just s → codes (printed l s) ≡ codes cs
      if true  i e = trans (cong (λ m → codes (printed l (the m))) (sym e)) (same-codes (printed l s′) cs i)
        where
        the : Maybe Said → Said
        the (just a) = a
        the nothing  = s
      if false i ()

  refused-else : (cs : List Char) → ((s : Said) → codes (printed l s) ≡ codes cs → ⊥) → read-line l cs ≡ nothing
  refused-else cs no = by (read-line l cs) refl
    where
    by : (m : Maybe Said) → read-line l cs ≡ m → read-line l cs ≡ nothing
    by nothing  e = e
    by (just s) e = ⊥-elim (no s (only-printed cs s e))

------------------------------------------------------------------------
-- Ends of lines

-- No end of a line in it
data Inside : List Char → Set where
  none : Inside []
  _∷_  : {c : Char} {cs : List Char} → is-end c ≡ false → Inside cs → Inside (c ∷ cs)

private
  both-inside : {cs ds : List Char} → Inside cs → Inside ds → Inside (cs ++ ds)
  both-inside none     j = j
  both-inside (e ∷ i) j = e ∷ both-inside i j

  letters-inside : (ss : List Sign) → Inside (letters ss)
  letters-inside []       = none
  letters-inside (s ∷ ss) = not-end s ∷ letters-inside ss

  -- For words that are written out
  all-inside : List Char → Bool
  all-inside []       = true
  all-inside (c ∷ cs) = by (is-end c)
    where
    by : Bool → Bool
    by true  = false
    by false = all-inside cs

  checked : (cs : List Char) → all-inside cs ≡ true → Inside cs
  checked []       e = none
  checked (c ∷ cs) e with is-end c in i
  checked (c ∷ cs) e  | false = i ∷ checked cs e
  checked (c ∷ cs) () | true

  word-inside : (w : Status) → Inside (status-word w)
  word-inside exhausted = checked _ refl
  word-inside cut       = checked _ refl

printed-inside : (l : Layout) (s : Said) → Inside (printed l s)
printed-inside l (line (answered vs n w)) = both-inside (letters-inside (shown l vs)) (refl ∷ (refl ∷ both-inside (letters-inside (numeral n)) (refl ∷ word-inside w)))
printed-inside l (line there)          = checked _ refl
printed-inside l (line (missing n))    = both-inside (checked (printed-missing) refl) (letters-inside (numeral n))
  where
  open import Agda.Builtin.String using (primStringToList)
  printed-missing = primStringToList "missing "
printed-inside l (line no-such-number) = checked _ refl
printed-inside l (text t)              = letters-inside (digits-as t)
printed-inside l (remark no-text)                  = checked _ refl
printed-inside l (remark (refused too-long))       = checked _ refl
printed-inside l (remark (refused malformed))      = checked _ refl
printed-inside l (remark (refused other-format))   = checked _ refl
printed-inside l (remark (refused damaged))        = checked _ refl
printed-inside l (remark (refused other-counting)) = checked _ refl
printed-inside l (remark (refused other-program))  = checked _ refl
printed-inside l (remark (refused other-query))    = checked _ refl
printed-inside l (remark (refused other-first))    = checked _ refl
printed-inside l (remark (not-opened no-envelope))       = checked _ refl
printed-inside l (remark (not-opened an-other-version))  = checked _ refl
printed-inside l (remark (not-opened an-unknown-layout)) = checked _ refl
printed-inside l (remark (not-opened (another-layout (sum-first in-notation bare))))  = checked _ refl
printed-inside l (remark (not-opened (another-layout (z-first   in-notation bare))))  = checked _ refl
printed-inside l (remark (not-opened (another-layout (sum-first in-notation named)))) = checked _ refl
printed-inside l (remark (not-opened (another-layout (z-first   in-notation named)))) = checked _ refl
printed-inside l (remark not-latest)         = checked _ refl
printed-inside l (remark not-of-this-search) = checked _ refl
printed-inside l (remark not-a-request)      = checked _ refl

private
  no-end : {cs : List Char} → Inside cs → in-lines cs ≡ ([] , cs)
  no-end none              = refl
  no-end (_∷_ {c} {cs} e i) = cong₂ (λ b w → add-char b c w) e (no-end i)

  one-end : {w : List Char} (cs : List Char) → Inside w → in-lines (w ++ '\n' ∷ cs) ≡ (w ∷ fst (in-lines cs) , snd (in-lines cs))
  one-end cs none          = refl
  one-end cs (_∷_ {c} e i) = cong₂ (λ b w → add-char b c w) e (one-end cs i)

------------------------------------------------------------------------
-- Any characters

module _ (l : Layout) where

  -- One more line in front
  line-first : (s : Said) (cs : List Char) → read-all l (printed l s ++ '\n' ∷ cs) ≡ cons l s (read-all l cs)
  line-first s cs = trans (cong (λ w → read-lines l (fst w) (snd w)) (one-end cs (printed-inside l s)))
    (cong (Read-lines.by l (printed l s) (fst (in-lines cs)) (snd (in-lines cs))) (line-back l s))

  then-rest : (ss : List Said) {rest : List Char} → Inside rest → read-all l (printed-all l ss ++ rest) ≡ found ss (unfinished rest)
  then-rest []       {rest} i = cong (λ w → read-lines l (fst w) (snd w)) (no-end i)
  then-rest (s ∷ ss) {rest} i = trans (cong (read-all l) (over (printed l s) ('\n' ∷ printed-all l ss) rest)) (trans (line-first s _) (cong (cons l s) (then-rest ss i)))

  all-back : (ss : List Said) → read-all l (printed-all l ss) ≡ found ss (unfinished [])
  all-back ss = trans (cong (read-all l) (sym (and-none (printed-all l ss)))) (then-rest ss none)
    where
    and-none : (cs : List Char) → cs ++ [] ≡ cs
    and-none []       = refl
    and-none (c ∷ cs) = cong (c ∷_) (and-none cs)

  earlier-kept : (ss : List Said) (w more : List Char) → Inside w → read-line l w ≡ nothing → read-all l (printed-all l ss ++ (w ++ '\n' ∷ more)) ≡ found ss (malformed w)
  earlier-kept []       w more i e = trans (cong (λ v → read-lines l (fst v) (snd v)) (one-end more i)) (cong (Read-lines.by l w (fst (in-lines more)) (snd (in-lines more))) e)
  earlier-kept (s ∷ ss) w more i e = trans (cong (read-all l) (over (printed l s) ('\n' ∷ printed-all l ss) _)) (trans (line-first s _) (cong (cons l s) (earlier-kept ss w more i e)))

  ----------------------------------------------------------------------
  -- A cut after any character

  private
    head-is : {c d : Char} {cs ds : List Char} → c ∷ cs ≡ d ∷ ds → c ≡ d
    head-is {c} e = cong (λ { (a ∷ _) → a ; [] → c }) e

    tail-is : {c d : Char} {cs ds : List Char} → c ∷ cs ≡ d ∷ ds → cs ≡ ds
    tail-is {cs = cs} e = cong (λ { (_ ∷ as) → as ; [] → cs }) e

    -- Either the cut is before the end of the first line, or after it.
    where-cut : {w : List Char} → Inside w → (more cs ds : List Char) → w ++ '\n' ∷ more ≡ cs ++ ds
              → Inside cs ⊎ (Σ (List Char) λ cs′ → (cs ≡ w ++ '\n' ∷ cs′) × (more ≡ cs′ ++ ds))
    where-cut i             more []       ds e = inl none
    where-cut none          more (c ∷ cs) ds e = inr (cs , (cong (_∷ cs) (sym (head-is e)) , tail-is e))
    where-cut (_∷_ {a} n i) more (c ∷ cs) ds e = by (where-cut i more cs ds (tail-is e))
      where
      by : Inside cs ⊎ _ → _
      by (inl j)               = inl (subst (λ a → is-end a ≡ false) (head-is e) n ∷ j)
      by (inr (cs′ , (p , q))) = inr (cs′ , (cong₂ _∷_ (sym (head-is e)) p , q))

  record Cut (ss : List Said) (cs : List Char) : Set where
    constructor cut-after
    field
      kept lost : List Said
      rest      : List Char
      in-order  : ss ≡ kept ++ lost
      its-chars : cs ≡ printed-all l kept ++ rest
      no-line   : Inside rest                       -- so no complete line is left unread
      is-read   : read-all l cs ≡ found kept (unfinished rest)

  cut-anywhere : (ss : List Said) (cs ds : List Char) → printed-all l ss ≡ cs ++ ds → Cut ss cs
  cut-anywhere []       []       ds e = cut-after [] [] [] refl refl none refl
  cut-anywhere []       (c ∷ cs) ds ()
  cut-anywhere (s ∷ ss) cs       ds e = by (where-cut (printed-inside l s) (printed-all l ss) cs ds e)
    where
    by : Inside cs ⊎ (Σ (List Char) λ cs′ → (cs ≡ printed l s ++ '\n' ∷ cs′) × (printed-all l ss ≡ cs′ ++ ds)) → Cut (s ∷ ss) cs
    by (inl i)               = cut-after [] (s ∷ ss) cs refl refl i (then-rest [] i)
    by (inr (cs′ , (p , q))) = with-line (cut-anywhere ss cs′ ds q)
      where
      with-line : Cut ss cs′ → Cut (s ∷ ss) cs
      with-line (cut-after kept lost rest o i n r) = cut-after (s ∷ kept) lost rest (cong (s ∷_) o)
        (trans p (trans (cong (λ v → printed l s ++ '\n' ∷ v) i) (sym (over (printed l s) ('\n' ∷ printed-all l kept) rest)))) n
        (trans (cong (read-all l) p) (trans (line-first s cs′) (cong (cons l s) r)))

  ----------------------------------------------------------------------
  -- Nothing is left out

  private
    joined : Lines → List Char
    joined ([] , rest)     = rest
    joined (w ∷ ws , rest) = w ++ '\n' ∷ joined (ws , rest)

    codes-over : (cs ds : List Char) → codes (cs ++ ds) ≡ codes cs ++ codes ds
    codes-over []       ds = refl
    codes-over (c ∷ cs) ds = cong (primCharToNat c ∷_) (codes-over cs ds)

    one-char : (b : Bool) (c : Char) → is-end c ≡ b → (w : Lines) → codes (joined (add-char b c w)) ≡ primCharToNat c ∷ codes (joined w)
    one-char true  c e w               = cong (_∷ codes (joined w)) (sym (same-number (primCharToNat c) 10 e))
    one-char false c e ([] , rest)     = refl
    one-char false c e (w ∷ ws , rest) = refl

    lines-joined : (cs : List Char) → codes (joined (in-lines cs)) ≡ codes cs
    lines-joined []       = refl
    lines-joined (c ∷ cs) = trans (one-char (is-end c) c refl (in-lines cs)) (cong (primCharToNat c ∷_) (lines-joined cs))

    found-is : {ss ss′ : List Said} {a a′ : After} → found ss a ≡ found ss′ a′ → (ss ≡ ss′) × (a ≡ a′)
    found-is e = cong Found.said e , cong Found.after e

    rest-is : {r r′ : List Char} → unfinished r ≡ unfinished r′ → r ≡ r′
    rest-is {r} e = cong (λ { (unfinished a) → a ; (malformed _) → r }) e

    accounted : (ws : List (List Char)) (rest : List Char) (ss : List Said) (r : List Char) → read-lines l ws rest ≡ found ss (unfinished r) → codes (printed-all l ss ++ r) ≡ codes (joined (ws , rest))
    accounted []       rest ss r e = let p , q = found-is e in cong codes (cong₂ (λ ss r → printed-all l ss ++ r) (sym p) (sym (rest-is q)))
    accounted (w ∷ ws) rest ss r e = by (read-line l w) refl e
      where
      by : (m : Maybe Said) → read-line l w ≡ m → Read-lines.by l w ws rest m ≡ found ss (unfinished r) → codes (printed-all l ss ++ r) ≡ codes (w ++ '\n' ∷ joined (ws , rest))
      by nothing  i e = ⊥-elim (differ (snd (found-is e)))
        where
        differ : malformed w ≡ unfinished r → ⊥
        differ ()
      by (just s) i e = trans (cong (λ ss → codes (printed-all l ss ++ r)) (sym (fst (found-is e))))
        (trans (cong codes (over (printed l s) ('\n' ∷ printed-all l inner) r))
        (trans (codes-over (printed l s) _) (trans (cong₂ (λ a b → a ++ 10 ∷ b) (only-printed l w s i) (accounted ws rest inner r (cong (found inner) (snd (found-is e))))) (sym (codes-over w _)))))
        where
        inner = Found.said (read-lines l ws rest)

  all-accounted : (cs : List Char) (ss : List Said) (rest : List Char) → read-all l cs ≡ found ss (unfinished rest) → codes (printed-all l ss ++ rest) ≡ codes cs
  all-accounted cs ss rest e = trans (accounted (fst (in-lines cs)) (snd (in-lines cs)) ss rest e) (lines-joined cs)

------------------------------------------------------------------------
-- Another layout

either-layout : (a c n : Nat) (w : Status) → let sum = sum-first in-notation bare ; zs = z-first in-notation bare ; cs = printed sum (line (answered ((a , c) ∷ []) n w)) in
                (read-line sum cs ≡ just (line (answered ((a , c) ∷ []) n w))) × (read-line zs cs ≡ just (line (answered ((c , a) ∷ []) n w)))
either-layout a c n w = line-back (sum-first in-notation bare) (line (answered ((a , c) ∷ []) n w)) , line-back (z-first in-notation bare) (line (answered ((c , a) ∷ []) n w))
