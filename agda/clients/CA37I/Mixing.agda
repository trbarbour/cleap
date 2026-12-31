{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37I, what happens if a text loses its envelope without a check, and a release then writes
-- the other bare layout. In a bare layout a swapped row is also a row, so every such screen can be
-- read, by both readers.
--
--   `misread`       the reader of one bare layout reads rows of the other one as swapped rows;
--   `right-before`  on a mixed screen the first reader is right exactly if each new row has two equal
--                   numbers;
--   `right-after`   the other reader is right exactly if each old row has;
--   `any-mixture`   for any two layouts: the first reader is right only if the new rows look the same
--                   in both;
--   `stripping`     all of this for a history of CA36T whose text was stripped. The process gives a
--                   normal reply and the right rows, but what is on the screen can't be read.
module CA37I.Mixing where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (answers)
open import CA11J.Rounds using (Request)
open import CA11J.RoundsStores using (Keeping)
open import CA22B.Text using (Symbol; itself)
open import CA22M.Client using (Shown)
open import Saved.Replies
open import CA35I.Whole using (rows; lines-in; text-in; whole)
open import CA36I.Layouts
open import CA36I.LayoutsRight
open import CA36I.Envelope
open import CA36J.Stops
open import CA36T.Histories
open import CA37I.Handing
open import CA37I.Releases

------------------------------------------------------------------------

turned : Order → Order
turned sum-first = z-first
turned z-first   = sum-first

swapped : List Row → List Row
swapped []             = []
swapped ((a , c) ∷ rs) = (c , a) ∷ swapped rs

All-equal : List Row → Set
All-equal []             = ⊤
All-equal ((a , c) ∷ rs) = (a ≡ c) × All-equal rs

looks-swapped : (o : Order) (rs : List Row) → shown (turned o in-notation bare) rs ≡ shown (o in-notation bare) (swapped rs)
looks-swapped o         []       = refl
looks-swapped sum-first (r ∷ rs) = cong (row-as (z-first in-notation bare) r ++_) (cong (space ∷_) (looks-swapped sum-first rs))
looks-swapped z-first   (r ∷ rs) = cong (row-as (sum-first in-notation bare) r ++_) (cong (space ∷_) (looks-swapped z-first rs))

misread : (o : Order) (rs : List Row) → understood (o in-notation bare) (shown (turned o in-notation bare) rs) ≡ just (swapped rs)
misread o rs = trans (cong (understood (o in-notation bare)) (looks-swapped o rs)) (read-back (o in-notation bare) (swapped rs))

private
  head-of : Row → List Row → Row
  head-of d []      = d
  head-of _ (r ∷ _) = r
  tail-of : List Row → List Row
  tail-of []       = []
  tail-of (_ ∷ rs) = rs

  the : {A : Set} → A → Maybe A → A
  the _ (just a) = a
  the a nothing  = a

  same-front : (as : List Row) {bs cs : List Row} → as ++ bs ≡ as ++ cs → bs ≡ cs
  same-front []       e = e
  same-front (_ ∷ as) e = same-front as (cong tail-of e)

hidden : (rs : List Row) → All-equal rs → swapped rs ≡ rs
hidden []             _          = refl
hidden ((a , .a) ∷ rs) (refl , es) = cong ((a , a) ∷_) (hidden rs es)

not-hidden : (rs : List Row) → swapped rs ≡ rs → All-equal rs
not-hidden []             e = tt
not-hidden ((a , c) ∷ rs) e = cong (λ rs → snd (head-of (a , c) rs)) e , not-hidden rs (cong tail-of e)

-- Before the release changed, `as` were shown, and after it `bs`
module _ (o : Order) (as bs : List Row) where
  private
    before after : Layout
    before = o in-notation bare
    after  = turned o in-notation bare
    screen = shown before as ++ shown after bs

    turned-back : (o : Order) → turned (turned o) ≡ o
    turned-back sum-first = refl
    turned-back z-first   = refl

  read-before : understood before screen ≡ just (as ++ swapped bs)
  read-before = trans (cong (understood before) (trans (cong (shown before as ++_) (looks-swapped o bs)) (sym (shown-over before as (swapped bs))))) (read-back before _)

  read-after : understood after screen ≡ just (swapped as ++ bs)
  read-after = trans (cong (understood after) (trans (cong (_++ shown after bs) (trans (cong (λ o → shown (o in-notation bare) as) (sym (turned-back o))) (looks-swapped (turned o) as))) (sym (shown-over after (swapped as) bs)))) (read-back after _)

  right-before : (All-equal bs → understood before screen ≡ just (as ++ bs)) × (understood before screen ≡ just (as ++ bs) → All-equal bs)
  right-before = (λ e → trans read-before (cong (λ bs → just (as ++ bs)) (hidden bs e)))
               , (λ e → not-hidden bs (same-front as (cong (the []) (trans (sym read-before) e))))

  right-after : (All-equal as → understood after screen ≡ just (as ++ bs)) × (understood after screen ≡ just (as ++ bs) → All-equal as)
  right-after = (λ e → trans read-after (cong (λ as → just (as ++ bs)) (hidden as e)))
              , (λ e → not-hidden as (same-end as (cong (the []) (trans (sym read-after) e))))
    where
    same-end : (as : List Row) → swapped as ++ bs ≡ as ++ bs → swapped as ≡ as
    same-end []       e = refl
    same-end (r ∷ as) e = cong₂ (cong (head-of r) e) (same-end as (cong tail-of e))
      where
      cong₂ : {r r′ : Row} {rs rs′ : List Row} → r ≡ r′ → rs ≡ rs′ → r ∷ rs ≡ r′ ∷ rs′
      cong₂ refl refl = refl

private
  tail-sign : List Sign → List Sign
  tail-sign []       = []
  tail-sign (_ ∷ ss) = ss

  same-signs-after : (ss : List Sign) {ts us : List Sign} → ss ++ ts ≡ ss ++ us → ts ≡ us
  same-signs-after []       e = e
  same-signs-after (_ ∷ ss) e = same-signs-after ss (cong tail-sign e)

any-mixture : (l l′ : Layout) (as bs : List Row) → understood l (shown l as ++ shown l′ bs) ≡ just (as ++ bs) → shown l′ bs ≡ shown l bs
any-mixture l l′ as bs e = same-signs-after (shown l as) (trans (only-shown l _ _ e) (shown-over l as bs))

------------------------------------------------------------------------
-- A stripped text of a history, and a release that writes the other bare layout

module _ (R : Row-queries) (q : Row-queries.Query R) (first : Nat) (o : Order) where
  private
    Q = queries-of R
    its = o in-notation bare

  module _ {rs : List Request} {ls : List Layout} {os : List (Shown Row)} {screen : List Sign} {text inner : List Symbol} (past : History R q first rs ls os screen text)
           (tag : look text ≡ sealed its inner)
           (h : Keeping) (limit : Nat) (ws : List Nat) (rs′ : List Request) {next : List Symbol}
           (gave : text-in (went-on Q q first h limit (strip text) ws rs′) ≡ just next) where
    private
      reply-is = went-on Q q first h limit (strip text) ws rs′
      new = rows (lines-in reply-is)
      mixed = screen ++ on-screen R q first (turned o in-notation bare) reply-is
      right = answers (whole Q q first (rs ++ rs′))

      ours : hand-over its text ≡ handed (strip text)
      ours = trans (cong (Hand-over.by its text) tag) (trans (cong (λ b → Hand-over.if-same its text b its inner) (itself (layout-code its))) (cong (λ s → handed (Strip.by text s)) (sym tag)))

      before = handed-right R q first its (so-far past) ours
      fine = a-text-tells Q q first (fst before) h limit ws rs′ gave

      all-rows : rows os ++ new ≡ right
      all-rows = trans (sym (rows-over os (lines-in reply-is))) (fst (as-one Q q first (and-again (fst before) h limit ws rs′ (fst fine) (snd fine) gave)))

      a-mixture : mixed ≡ shown its (rows os) ++ shown (turned o in-notation bare) new
      a-mixture = cong (_++ on-screen R q first (turned o in-notation bare) reply-is) (snd before)

      as-mixed : (l : Layout) → (understood l (shown its (rows os) ++ shown (turned o in-notation bare) new) ≡ just (rows os ++ new)) → understood l mixed ≡ just right
      as-mixed l e = trans (cong (understood l) a-mixture) (trans e (cong just all-rows))
      of-mixed : (l : Layout) → understood l mixed ≡ just right → understood l (shown its (rows os) ++ shown (turned o in-notation bare) new) ≡ just (rows os ++ new)
      of-mixed l e = trans (cong (understood l) (sym a-mixture)) (trans e (cong just (sym all-rows)))

    stripping : ((All-equal new → understood its mixed ≡ just right) × (understood its mixed ≡ just right → All-equal new))
              × ((All-equal (rows os) → understood (turned o in-notation bare) mixed ≡ just right) × (understood (turned o in-notation bare) mixed ≡ just right → All-equal (rows os)))
    stripping = ((λ e → as-mixed _ (fst (right-before o (rows os) new) e)) , (λ e → snd (right-before o (rows os) new) (of-mixed _ e)))
              , ((λ e → as-mixed _ (fst (right-after o (rows os) new) e)) , (λ e → snd (right-after o (rows os) new) (of-mixed _ e)))

    -- And both readers do read something
    read-anyway : (understood its mixed ≡ just (rows os ++ swapped new)) × (understood (turned o in-notation bare) mixed ≡ just (swapped (rows os) ++ new))
    read-anyway = trans (cong (understood its) a-mixture) (read-before o (rows os) new) , trans (cong (understood _) a-mixture) (read-after o (rows os) new)
