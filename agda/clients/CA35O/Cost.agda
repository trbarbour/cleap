{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35O, the check with a limit, for every question, page and limit.
--
--   `with-enough`   with the cost and e units more it is CA29O's `verdict`, the same reason included, and e
--                   units are left;
--   `with-less`     with less than the cost it stops, and says nothing of the page;
--   `at-most`       the cost is at most the length that was asked for and 2, whatever comes;
--   `right-costs`   a page that passes costs its rows and 2: its end, and the look-ahead;
--   `flag-costs`    with the other flag for further rows such a page is refused for that flag, and it costs
--                   the same;
--   `unseen`        with w units and w rows or more the check stops, whatever comes behind them.
module CA35O.Cost where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl ; Status)
open import Agda.Builtin.Nat using (_==_ ; _-_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; +-assoc ; +-zero)
open import CA13D.Draws using (ended)
open import CA13D.General using (size)
open import CA19J.Runs using (≤-trans ; +-suc)
open import CA33M.Lengths using (off-left ; up-to)
open import CA28K.Check using (checks ; none-at ; opposite ; same-status) renaming (check to is-row)
open import CA29O.Page
open import CA29O.Right using (question-self)
open import CA31O.Sequence using (Row)
open import CA35O.Meter

private
  passes : (d : Bool) (f : Refusal) (o : Maybe Refusal) → first-of d f o ≡ nothing → (d ≡ true) × (o ≡ nothing)
  passes true  f o e = refl , e
  passes false f o ()

  no : {A : Set} → false ≡ true → A
  no ()

-- What `look` finds with just enough work and `e` units more, by the two tests of `verdict`
seen : (short rows-right : Bool) → (m n i e : Nat) → Looked
seen false _     m n i e = long e
seen true  false m n i e = wrong e
seen true  true  m n i e = right (i + n) (m - n) e

length-is : (m : Nat) (vs : List Row) (n i e : Nat) → only-length (places m vs + e) m vs ≡ seen (fits m vs) false m n i e
length-is zero    []       n i e = refl
length-is (suc m) []       n i e = refl
length-is zero    (_ ∷ _)  n i e = refl
length-is (suc m) (_ ∷ vs) n i e = trans (length-is m vs n i e) (same (fits m vs))
  where
  same : (d : Bool) → seen d false m n i e ≡ seen d false (suc m) n i e
  same true  = refl
  same false = refl

length-stops : (w m : Nat) (vs : List Row) → suc w ≤ places m vs → only-length w m vs ≡ out
length-stops zero    m       vs       q = refl
length-stops (suc w) zero    []       ()
length-stops (suc w) (suc m) []       ()
length-stops (suc w) zero    (_ ∷ _)  ()
length-stops (suc w) (suc m) (_ ∷ vs) q = length-stops w m vs q

module _ (p t b c fuel : Nat) where

  look-is : (m i : Nat) (vs : List Row) (e : Nat) → look p t b c fuel (places m vs + e) m i vs ≡ seen (fits m vs) (checks p t b c fuel i vs) m (size vs) i e
  look-is zero    i []       e = cong (λ i → right i 0 e) (sym (+-zero i))
  look-is (suc m) i []       e = cong (λ i → right i (suc m) e) (sym (+-zero i))
  look-is zero    i (_ ∷ _)  e = refl
  look-is (suc m) i (v ∷ vs) e = by (is-row p t b c fuel i v)
    where
    further : (d f : Bool) → seen d f m (size vs) (suc i) e ≡ seen d f (suc m) (suc (size vs)) i e
    further false f     = refl
    further true  false = refl
    further true  true  = cong (λ i → right i (m - size vs) e) (sym (+-suc i (size vs)))
    by : (d : Bool) → look-on p t b c fuel d (places m vs + e) m (suc i) vs ≡ seen (fits m vs) (d && checks p t b c fuel (suc i) vs) (suc m) (suc (size vs)) i e
    by true  = trans (look-is m (suc i) vs e) (further (fits m vs) (checks p t b c fuel (suc i) vs))
    by false = trans (length-is m vs (size vs) (suc i) e) (further (fits m vs) false)

  look-stops : (w m i : Nat) (vs : List Row) → suc w ≤ places m vs → look p t b c fuel w m i vs ≡ out
  look-stops zero    m       i vs       q = refl
  look-stops (suc w) zero    i []       ()
  look-stops (suc w) (suc m) i []       ()
  look-stops (suc w) zero    i (_ ∷ _)  ()
  look-stops (suc w) (suc m) i (v ∷ vs) q = by (is-row p t b c fuel i v)
    where
    by : (d : Bool) → look-on p t b c fuel d w m (suc i) vs ≡ out
    by true  = look-stops w m (suc i) vs q
    by false = length-stops w m vs q

-- Either less, or as much and e more
split : (w a : Nat) → (suc w ≤ a) ⊎ (Σ Nat λ e → w ≡ a + e)
split w       zero    = inr (w , refl)
split zero    (suc a) = inl tt
split (suc w) (suc a) = by (split w a)
  where
  by : (suc w ≤ a) ⊎ (Σ Nat λ e → w ≡ a + e) → (suc (suc w) ≤ suc a) ⊎ (Σ Nat λ e → suc w ≡ suc a + e)
  by (inl p)       = inl p
  by (inr (e , i)) = inr (e , cong suc i)

-- No room is left if the page is full.
full-is : (m : Nat) (vs : List Row) → fits m vs ≡ true → is-zero (m - size vs) ≡ (size vs == m)
full-is zero    []       e = refl
full-is (suc m) []       e = refl
full-is zero    (_ ∷ _)  ()
full-is (suc m) (_ ∷ vs) e = full-is m vs e

-- One question and one page
module Checking (p t b c fuel start most : Nat) (about : Question) (rows : List Row) (next : Nat) (more : Bool) (end : Status) where

  q : Question
  q = asks p t b c fuel start most
  h : Page
  h = page about rows next more end

  private
    i    = start + size rows
    S    = same-status end (ended ((b + c) ≤ᵇ fuel))
    C    = checks p t b c fuel start rows
    none = none-at p t b c fuel i
    behind after-status after-next after-rows after-length : Maybe Refusal
    behind       = first-of ((size rows == most) || none) too-short (first-of (same-bool more (opposite none)) wrong-more nothing)
    after-status = first-of S wrong-status behind
    after-next   = first-of (next == i) wrong-next after-status
    after-rows   = first-of C wrong-row after-next
    after-length = first-of (fits most rows) too-long after-rows

    X : Bool
    X = fits most rows && (C && ((next == i) && S))

    judge : Looked → Checked
    judge l = judged p t b c fuel l next more end

  with-enough : (e : Nat) → metered (cost q h + e) q h ≡ finished (verdict q h) e
  with-enough e = by-question (same-question about q)
    where
    flagged : (N S : Bool) → fits most rows ≡ true → flags p t b c fuel N S (one-if (N && S) + e) i (most - size rows) more ≡ finished (first-of N wrong-next (first-of S wrong-status behind)) e
    flagged false S     f = refl
    flagged true  false f = refl
    flagged true  true  f = cong (λ d → finished (first-of (d || none) too-short (first-of (same-bool more (opposite none)) wrong-more nothing)) e) (full-is most rows f)
    rowed : (C : Bool) → fits most rows ≡ true → judge (seen true C most (size rows) start (one-if (C && ((next == i) && S)) + e)) ≡ finished (first-of C wrong-row after-next) e
    rowed false f = refl
    rowed true  f = flagged (next == i) S f
    long? : (F : Bool) → fits most rows ≡ F → judge (seen F C most (size rows) start (one-if (F && (C && ((next == i) && S))) + e)) ≡ finished (first-of F too-long after-rows) e
    long? false f = refl
    long? true  f = rowed C f
    by-question : (d : Bool) → metered-if d (cost-if d q h + e) q h ≡ finished (first-of d other-question after-length) e
    by-question false = refl
    by-question true  = trans (cong (λ w → judge (look p t b c fuel w most start rows)) (+-assoc (places most rows) (one-if X) e))
      (trans (cong judge (look-is p t b c fuel most start rows (one-if X + e))) (long? (fits most rows) refl))

  -- The rows are paid for, and the look-ahead isn't.
  private
    not-ahead : 1 ≤ one-if X → judge (seen (fits most rows) C most (size rows) start 0) ≡ ran-out
    not-ahead = long? (fits most rows)
      where
      flagged : (N S : Bool) → 1 ≤ one-if (N && S) → flags p t b c fuel N S 0 i (most - size rows) more ≡ ran-out
      flagged false S     ()
      flagged true  false ()
      flagged true  true  _ = refl
      rowed : (C : Bool) → 1 ≤ one-if (C && ((next == i) && S)) → judge (seen true C most (size rows) start 0) ≡ ran-out
      rowed false ()
      rowed true  o = flagged (next == i) S o
      long? : (F : Bool) → 1 ≤ one-if (F && (C && ((next == i) && S))) → judge (seen F C most (size rows) start 0) ≡ ran-out
      long? false ()
      long? true  o = rowed C o

  with-less : (w : Nat) → suc w ≤ cost q h → metered w q h ≡ ran-out
  with-less w = by-question (same-question about q)
    where
    P = places most rows
    by-question : (d : Bool) → suc w ≤ cost-if d q h → metered-if d w q h ≡ ran-out
    by-question false ()
    by-question true  o = by (split w P)
      where
      by : (suc w ≤ P) ⊎ (Σ Nat λ e → w ≡ P + e) → judge (look p t b c fuel w most start rows) ≡ ran-out
      by (inl a)       = cong judge (look-stops p t b c fuel w most start rows a)
      by (inr (e , i)) = trans (cong (λ w → judge (look p t b c fuel w most start rows)) (trans i (cong (P +_) (fst last))))
        (trans (cong judge (look-is p t b c fuel most start rows 0)) (not-ahead (snd last)))
        where
        only : (e : Nat) (d : Bool) → suc e ≤ one-if d → (e ≡ 0) × (1 ≤ one-if d)
        only e       false ()
        only zero    true  _ = refl , tt
        only (suc e) true  ()
        last = only e X (off-left P (subst (_≤ P + one-if X) (trans (cong suc i) (sym (+-suc P e))) o))

  by-cost : (w : Nat) → (Σ Nat λ e → (w ≡ cost q h + e) × (metered w q h ≡ finished (verdict q h) e)) ⊎ ((suc w ≤ cost q h) × (metered w q h ≡ ran-out))
  by-cost w = by (split w (cost q h))
    where
    by : (suc w ≤ cost q h) ⊎ (Σ Nat λ e → w ≡ cost q h + e) → _
    by (inl a)       = inr (a , with-less w a)
    by (inr (e , i)) = inl (e , (i , trans (cong (λ w → metered w q h) i) (with-enough e)))

  at-most : cost q h ≤ suc (suc most)
  at-most = by-question (same-question about q)
    where
    few : (m : Nat) (vs : List Row) → places m vs ≤ suc m
    few zero    []       = tt
    few (suc m) []       = tt
    few zero    (_ ∷ _)  = tt
    few (suc m) (_ ∷ vs) = few m vs
    one-more : (d : Bool) (a : Nat) → a + one-if d ≤ suc a
    one-more true  a = subst (a + 1 ≤_) (trans (+-suc a 0) (cong suc (+-zero a))) (≤-refl (a + 1))
    one-more false a = subst (_≤ suc a) (sym (+-zero a)) (subst (a ≤_) (trans (+-suc a 0) (cong suc (+-zero a))) (up-to a 1))
    by-question : (d : Bool) → cost-if d q h ≤ suc (suc most)
    by-question false = tt
    by-question true  = ≤-trans (places most rows + one-if X) (suc (places most rows)) (suc (suc most)) (one-more X (places most rows)) (few most rows)

  -- What a page that passes says of its tests
  private
    all-true : verdict q h ≡ nothing → (same-question about q ≡ true) × ((fits most rows ≡ true) × (X ≡ true))
    all-true e =
      let a , e₁ = passes (same-question about q) _ _ e
          f , e₂ = passes (fits most rows) _ _ e₁
          k , e₃ = passes C _ _ e₂
          n , e₄ = passes (next == i) _ _ e₃
          s , _  = passes S _ _ e₄
      in a , (f , both f (both k (both n s)))
      where
      both : {d e : Bool} → d ≡ true → e ≡ true → (d && e) ≡ true
      both refl refl = refl

  right-costs : verdict q h ≡ nothing → cost q h ≡ suc (suc (size rows))
  right-costs e = trans (cong (λ d → cost-if d q h) (fst tests)) (trans (cong (λ d → places most rows + one-if d) (snd (snd tests)))
    (trans (cong (_+ 1) (all-places most rows (fst (snd tests)))) (trans (+-suc (suc (size rows)) 0) (cong (λ n → suc (suc n)) (+-zero (size rows))))))
    where
    tests = all-true e
    all-places : (m : Nat) (vs : List Row) → fits m vs ≡ true → places m vs ≡ suc (size vs)
    all-places zero    []       f = refl
    all-places (suc m) []       f = refl
    all-places zero    (_ ∷ _)  ()
    all-places (suc m) (_ ∷ vs) f = cong suc (all-places m vs f)

  is-short : verdict q h ≡ nothing → size rows ≤ most
  is-short e = short most rows (fst (snd (all-true e)))
    where
    short : (m : Nat) (vs : List Row) → fits m vs ≡ true → size vs ≤ m
    short m       []       f = tt
    short zero    (_ ∷ _)  ()
    short (suc m) (_ ∷ vs) f = short m vs f

  -- With the other flag
  flag-costs : verdict q h ≡ nothing → let g = page about rows next (opposite more) end in (verdict q g ≡ just wrong-more) × (cost q g ≡ suc (suc (size rows)))
  flag-costs e = refused , trans (unread (same-question about q)) (right-costs e)
    where
    g = page about rows next (opposite more) end
    unread : (d : Bool) → cost-if d q g ≡ cost-if d q h
    unread true  = refl
    unread false = refl
    flips : (d e : Bool) → same-bool d e ≡ true → same-bool (opposite d) e ≡ false
    flips true  true  _ = refl
    flips true  false ()
    flips false true  ()
    flips false false _ = refl
    refused : verdict q g ≡ just wrong-more
    refused =
      let a , e₁ = passes (same-question about q) _ _ e
          f , e₂ = passes (fits most rows) _ _ e₁
          k , e₃ = passes C _ _ e₂
          n , e₄ = passes (next == i) _ _ e₃
          s , e₅ = passes S _ _ e₄
          l , e₆ = passes ((size rows == most) || none) _ _ e₅
          m , _  = passes (same-bool more (opposite none)) _ _ e₆
      in goes a (goes f (goes k (goes n (goes s (goes l (cong (λ d → first-of d wrong-more nothing) (flips more (opposite none) m)))))))
      where
      goes : {d : Bool} {f : Refusal} {o : Maybe Refusal} → d ≡ true → o ≡ just wrong-more → first-of d f o ≡ just wrong-more
      goes refl o = o

-- The rows behind the first w of them can be anything, also a list without an end if there were one.
unseen : (p t b c fuel start most : Nat) (us ws : List Row) (next : Nat) (more : Bool) (end : Status) → size us ≤ most
       → let q = asks p t b c fuel start most in metered (size us) q (page q (us ++ ws) next more end) ≡ ran-out
unseen p t b c fuel start most us ws next more end s = trans (cong (λ d → metered-if d (size us) q h) (question-self q))
  (cong (λ l → judged p t b c fuel l next more end) (look-stops p t b c fuel (size us) most start (us ++ ws) (some most us s)))
  where
  q = asks p t b c fuel start most
  h = page q (us ++ ws) next more end
  some : (m : Nat) (us : List Row) → size us ≤ m → suc (size us) ≤ places m (us ++ ws)
  some m       []       s = at-least m ws
    where
    at-least : (m : Nat) (ws : List Row) → 1 ≤ places m ws
    at-least zero    []      = tt
    at-least (suc _) []      = tt
    at-least zero    (_ ∷ _) = tt
    at-least (suc _) (_ ∷ _) = tt
  some zero    (_ ∷ _)  ()
  some (suc m) (_ ∷ us) s = some m us s
