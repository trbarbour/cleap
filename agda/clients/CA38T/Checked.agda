{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38T, what is known of a transcript that CA38T.Recover accepts, whoever wrote it:
--
--   `all-kept`       what was kept, printed again, and the rest are the input, and the number is the
--                    last one in it;
--   `text-tells`     each text in it is the one that this search has at the last number before it. So a
--                    text confirms the query, the first limit, the layout and that number;
--   `another-search` a text of any other search, first limit, layout or number isn't accepted;
--   `named-right`    the layout that `layout-named` finds is the one in which the transcript is accepted.
--
-- Nothing is known of what follows the last text, nor of a transcript without one. CA38T.Controls
-- has transcripts that are accepted for a wrong query, a wrong layout and a wrong number.
module CA38T.Checked where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Agda.Builtin.Char using (Char; primCharToNat)
open import Agda.Builtin.Nat using (_==_; _<_)
open import CA11F.Machine using (length)
open import CA22B.Text using (Symbol; same; same-text; both-true)
open import CA22M.Client using (answered; there; missing; no-such-number)
open import CA35I.Whole using (last-number)
open import CA36I.Envelope hiding (found)
open import CA36I.EnvelopeRight using (look-sealed; look-saved; one-sealed)
open import CA36I.Layouts using (Layout; Sign; digit; letters; digits-as; shown)
open import CA37I.Releases using (same-are)
open import CA37T.Owner using (place)
open import CA37T.OwnerRight using (Stored; sealed-in; as-before)
open import CA38J.Lines
open import CA38J.LinesRight using (Inside; none; _∷_; printed-inside; line-back; only-printed; codes; all-accounted)
open import CA38T.Recorded using (screen-over; walk-number)
open import CA38T.Recover
open import Saved.Header using (Owner; save)
open import Saved.HeaderRight using (one-text)
open import Saved.Opening using (owner-of)
open Symbol

------------------------------------------------------------------------
-- Any accepted transcript

module _ (R : Row-queries) (q : Row-queries.Query R) (first : Nat) (old l : Layout) where
  private
    at = place R q first old
    walks = walk R q first old l

  all-kept : (cs : List Char) (kept : List Said) (rest : List Char) (n : Nat) → recover R q first old l cs ≡ goes-on kept rest n
           → (codes (printed-all l kept ++ rest) ≡ codes cs) × ((walks 0 kept ≡ up-to n) × (n ≡ last-number 0 (on-the-screen kept)))
  all-kept cs kept rest n e = by (read-all l cs) refl e
    where
    Result = (codes (printed-all l kept ++ rest) ≡ codes cs) × ((walks 0 kept ≡ up-to n) × (n ≡ last-number 0 (on-the-screen kept)))
    parts : {ss ts : List Said} {cs ds : List Char} {n m : Nat} → goes-on ss cs n ≡ goes-on ts ds m → (ss ≡ ts) × ((cs ≡ ds) × (n ≡ m))
    parts {ss} {cs = cs} {n = n} e = cong (λ { (goes-on ss _ _) → ss ; (stops-at _) → ss }) e
      , (cong (λ { (goes-on _ cs _) → cs ; (stops-at _) → cs }) e , cong (λ { (goes-on _ _ n) → n ; (stops-at _) → n }) e)
    walked : (ss : List Said) (r : List Char) (w : Walked) → walks 0 ss ≡ w → read-all l cs ≡ found ss (unfinished r) → after-walk R q first old l ss r w ≡ goes-on kept rest n → Result
    walked ss r (up-to m) w i e = subst (λ ss → codes (printed-all l ss ++ rest) ≡ codes cs) (fst p) (subst (λ r → codes (printed-all l ss ++ r) ≡ codes cs) (fst (snd p)) (all-accounted l cs ss r i)) , (passes , walk-number R q first old l 0 kept passes)
      where
      p = parts e
      passes : walks 0 kept ≡ up-to n
      passes = subst (λ ss → walks 0 ss ≡ up-to n) (fst p) (trans w (cong up-to (snd (snd p))))
    walked ss r (bad _) w i ()
    by : (f : Found) → read-all l cs ≡ f → checked R q first old l f ≡ goes-on kept rest n → Result
    by (found ss (unfinished r)) i e = walked ss r (walks 0 ss) refl i e
    by (found ss (malformed w))  i ()

  private
    its-own-is : (n : Nat) (t : List Symbol) → its-own R q first old l n t ≡ true → Stored R q first old l (at n) t
    its-own-is n t e = by (same t (seal l (at n))) refl e
      where
      by : (b : Bool) → same t (seal l (at n)) ≡ b → either-one b (same-layout old l && same t (at n)) ≡ true → Stored R q first old l (at n) t
      by true  s e = sealed-in (same-text t (seal l (at n)) s)
      by false s e = let i , j = both-true e in as-before (same-text t (at n) j) (sym (same-are old l i))

  text-tells : (n : Nat) (ss : List Said) {t : List Symbol} {ts : List Said} {m : Nat} → walks n (ss ++ text t ∷ ts) ≡ up-to m → Stored R q first old l (at (last-number n (on-the-screen ss))) t
  text-tells n [] {t} {ts} {m} e = by (its-own R q first old l n t) refl e
    where
    by : (b : Bool) → its-own R q first old l n t ≡ b → Text.by R q first old l n t ts b ≡ up-to m → Stored R q first old l (at n) t
    by true  i e = its-own-is n t i
    by false i ()
  text-tells n (line (answered vs k w) ∷ ss) {t} {ts} {m} e = by (n + length vs < suc k) e
    where
    by : (b : Bool) → Page.by R q first old l n vs k w (ss ++ text t ∷ ts) b ≡ up-to m → Stored R q first old l (at (last-number k (on-the-screen ss))) t
    by true  e = text-tells k ss e
    by false ()
  text-tells n (line there ∷ ss)          e = text-tells n ss e
  text-tells n (line (missing _) ∷ ss)    e = text-tells n ss e
  text-tells n (line no-such-number ∷ ss) e = text-tells n ss e
  text-tells n (text u ∷ ss) {t} {ts} {m} e = by (its-own R q first old l n u) e
    where
    by : (b : Bool) → Text.by R q first old l n u (ss ++ text t ∷ ts) b ≡ up-to m → Stored R q first old l (at (last-number n (on-the-screen ss))) t
    by true  e = text-tells n ss e
    by false ()
  text-tells n (remark _ ∷ ss)            e = text-tells n ss e

  private
    untagged-at : (n : Nat) → look (at n) ≡ untagged
    untagged-at n = look-saved (owner-of (queries-of R) q) first n

    layout-in : Layout → Seen → Layout
    layout-in _ (sealed l _) = l
    layout-in l _            = l

    is-sealed : Seen → Bool
    is-sealed (sealed _ _) = true
    is-sealed _            = false

  -- A text with an envelope, of whatever search
  another-search : {ss ts : List Said} {m : Nat} (l′ : Layout) (o′ : Owner) (first′ n′ : Nat) → walks 0 (ss ++ text (seal l′ (save o′ first′ n′)) ∷ ts) ≡ up-to m
                 → (l ≡ l′) × ((owner-of (queries-of R) q ≡ o′) × ((first ≡ first′) × (last-number 0 (on-the-screen ss) ≡ n′)))
  another-search {ss} {ts} l′ o′ first′ n′ e = by refl (text-tells 0 ss {seal l′ (save o′ first′ n′)} {ts} e)
    where
    o = owner-of (queries-of R) q
    n = last-number 0 (on-the-screen ss)
    by : {t : List Symbol} → t ≡ seal l′ (save o′ first′ n′) → Stored R q first old l (at n) t → (l ≡ l′) × ((o ≡ o′) × ((first ≡ first′) × (n ≡ n′)))
    by i (sealed-in j)   = let k , s = one-sealed l l′ (at n) (save o′ first′ n′) (trans (sym j) i) in k , one-text o o′ first n first′ n′ s
    by i (as-before j _) = ⊥-elim (differ (trans (sym (cong is-sealed (trans (cong look (trans (sym i) j)) (untagged-at n)))) (cong is-sealed (look-sealed l′ (save o′ first′ n′)))))
      where
      differ : false ≡ true → ⊥
      differ ()

  ----------------------------------------------------------------------
  -- The layout that a text names

  private
    -- A page has a bar, and a text has none.
    has-bar : List Nat → Bool
    has-bar []       = false
    has-bar (c ∷ cs) = either-one (c == 124) (has-bar cs)

    in-page : (ss : List Sign) (cs : List Char) → has-bar (codes (letters ss ++ '|' ∷ cs)) ≡ true
    in-page []       cs = refl
    in-page (s ∷ ss) cs = by (primCharToNat (CA36I.Layouts.letter s) == 124) (in-page ss cs)
      where
      by : (b : Bool) {c : Bool} → c ≡ true → either-one b c ≡ true
      by true  _ = refl
      by false e = e

    not-in-text : (t : List Symbol) → has-bar (codes (letters (digits-as t))) ≡ false
    not-in-text []         = refl
    not-in-text (d0 ∷ cs)  = not-in-text cs
    not-in-text (d1 ∷ cs)  = not-in-text cs
    not-in-text (d2 ∷ cs)  = not-in-text cs
    not-in-text (d3 ∷ cs)  = not-in-text cs
    not-in-text (d4 ∷ cs)  = not-in-text cs
    not-in-text (d5 ∷ cs)  = not-in-text cs
    not-in-text (d6 ∷ cs)  = not-in-text cs
    not-in-text (d7 ∷ cs)  = not-in-text cs
    not-in-text (d8 ∷ cs)  = not-in-text cs
    not-in-text (d9 ∷ cs)  = not-in-text cs
    not-in-text (end ∷ cs) = not-in-text cs

    no-end : {cs : List Char} → Inside cs → in-lines cs ≡ ([] , cs)
    no-end none              = refl
    no-end (_∷_ {c} {cs} e i) = trans (cong (λ b → add-char b c (in-lines cs)) e) (cong (add-char false c) (no-end i))

    one-end : {w : List Char} (cs : List Char) → Inside w → in-lines (w ++ '\n' ∷ cs) ≡ (w ∷ fst (in-lines cs) , snd (in-lines cs))
    one-end cs none              = refl
    one-end cs (_∷_ {c} {w} e i) = trans (cong (λ b → add-char b c (in-lines (w ++ '\n' ∷ cs))) e) (cong (add-char false c) (one-end cs i))

    over : (as bs cs : List Char) → (as ++ bs) ++ cs ≡ as ++ (bs ++ cs)
    over []       bs cs = refl
    over (a ∷ as) bs cs = cong (a ∷_) (over as bs cs)

    next-line : (s : Said) (ss : List Said) (rest : List Char) → layout-named old (printed-all l (s ∷ ss) ++ rest) ≡ First-text.by old (printed l s) (fst (in-lines (printed-all l ss ++ rest))) (read-line old (printed l s))
    next-line s ss rest = trans (cong (layout-named old) (over (printed l s) ('\n' ∷ printed-all l ss) rest)) (cong (λ w → first-text old (fst w)) (one-end (printed-all l ss ++ rest) (printed-inside l s)))

    past-it : (s : Said) (ws : List (List Char)) (m : Maybe Said) → ({t : List Symbol} → m ≡ just (text t) → ⊥) → First-text.by old (printed l s) ws m ≡ first-text old ws
    past-it s ws (just (line _))   no = refl
    past-it s ws (just (text _))   no = ⊥-elim (no refl)
    past-it s ws (just (remark _)) no = refl
    past-it s ws nothing           no = refl

    not-a-text : (s : Said) → ({t : List Symbol} → s ≡ text t → ⊥) → {t : List Symbol} → read-line old (printed l s) ≡ just (text t) → ⊥
    not-a-text (line (answered vs n w)) _ {t} e = differ (trans (sym (not-in-text t)) (trans (cong has-bar (only-printed old (printed l (line (answered vs n w))) (text t) e)) (in-page (shown l vs) _)))
      where
      differ : false ≡ true → ⊥
      differ ()
    not-a-text (line there)          _ {t} e = said-once (trans (sym (line-back old (line there))) e)
      where
      said-once : just (line there) ≡ just (text t) → ⊥
      said-once ()
    not-a-text (line (missing n))    _ {t} e = said-once (trans (sym (line-back old (line (missing n)))) e)
      where
      said-once : just (line (missing n)) ≡ just (text t) → ⊥
      said-once ()
    not-a-text (line no-such-number) _ {t} e = said-once (trans (sym (line-back old (line no-such-number))) e)
      where
      said-once : just (line no-such-number) ≡ just (text t) → ⊥
      said-once ()
    not-a-text (text t)              no e = no refl
    not-a-text (remark r)            _ {t} e = said-once (trans (sym (line-back old (remark r))) e)
      where
      said-once : just (remark r) ≡ just (text t) → ⊥
      said-once ()

    names : {n : Nat} {t : List Symbol} → Stored R q first old l (at n) t → layout-of-text old (look t) ≡ just l
    names {n} (sealed-in refl)   = cong (layout-of-text old) (look-sealed l (at n))
    names {n} (as-before refl i) = trans (cong (layout-of-text old) (untagged-at n)) (cong just (sym i))

  named-right : (n : Nat) (ss : List Said) {rest : List Char} {m : Nat} {l′ : Layout} → Inside rest → walks n ss ≡ up-to m → layout-named old (printed-all l ss ++ rest) ≡ just l′ → l ≡ l′
  named-right n []       {rest} {l′ = l′} i e f = ⊥-elim (none-here (trans (sym (cong (λ w → first-text old (fst w)) (no-end i))) f))
    where
    none-here : nothing ≡ just l′ → ⊥
    none-here ()
  named-right n (text t ∷ ss) {rest} {m} {l′} i e f = just-is (trans (sym (names (text-tells n [] {t} {ss} e))) (trans (sym (trans (next-line (text t) ss rest) (cong (First-text.by old (printed l (text t)) _) (line-back old (text t))))) f))
    where
    just-is : just l ≡ just l′ → l ≡ l′
    just-is e = cong (λ { (just a) → a ; nothing → l }) e
  named-right n (line o ∷ ss) {rest} {m} i e f = named-right (fst after) ss i (snd after) (trans (sym (trans (next-line (line o) ss rest) (past-it (line o) _ _ (not-a-text (line o) λ ())))) f)
    where
    after : Σ Nat λ k → walks k ss ≡ up-to m
    after = by o e
      where
      by : (o : _) → walks n (line o ∷ ss) ≡ up-to m → Σ Nat λ k → walks k ss ≡ up-to m
      by (answered vs k w) e = if (n + length vs < suc k) e
        where
        if : (b : Bool) → Page.by R q first old l n vs k w ss b ≡ up-to m → Σ Nat λ k → walks k ss ≡ up-to m
        if true  e = k , e
        if false ()
      by there          e = n , e
      by (missing _)    e = n , e
      by no-such-number e = n , e
  named-right n (remark r ∷ ss) {rest} i e f = named-right n ss i e (trans (sym (trans (next-line (remark r) ss rest) (past-it (remark r) _ _ (not-a-text (remark r) λ ())))) f)
