{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37M, the theorems, for every first limit. A tree fits what was seen if its search gives just these
-- replies, one for each of its first transitions, with the status `cut` before each of them.
--
--   `complete`      if a tree fits and its search ends r transitions later, `can-end` says so;
--   `sound`         if `can-end` says so, there is such a tree, if there are answers at all;
--   `refuted`       so where it says no, there is no tree;
--   `any-later`     if the end can be later, then each end after that one is possible, too;
--   `hidden`        an answer that wasn't seen excludes nothing that silence there leaves;
--   `credit-safe`, `credit-least`, `credit-none`      `credit` is the least that is enough for all trees that fit,
--                   and there is none just if no tree fits;
--   `credit-to-safe`, `credit-to-least`, `credit-to-none`   and just so for a stated end;
--   `to-an-end`     to know the end never costs more.
module CA37M.Fits where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (Tree ; Status ; cut ; exhausted ; _≤_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request ; Session ; by-rounds ; resumed ; state-of)
open import CA19J.Runs using (stepped ; +-zero)
open import CA20J.Checkpoint using (all-of-it)
open import CA20J.Remaining using (Ends ; Ends-once) renaming (ends to its-end)
open import CA33M.Lengths using (assoc)
open import CA35M.Last using (silent)
open import CA35M.Traces using (Trace ; some ; recorded)
open import CA36M.Partial using (known ; reserve ; replay-known)
open import CA36M.Real using (from ; shown ; needs ; Same-until ; enough ; worst-open ; worst-ended)
open import CA36M.Same using (next ; Same-replies ; fewer-left)
open import CA36M.Worst using (length-++)
open import CA37M.Places
open import CA37M.Runs
open import CA37M.Searches

private variable
  A : Set

module _ (first : Nat) where

  Seen : Trace → Tree A → Set
  Seen seen t = Follows (by-rounds first t) seen

  -- And the end comes r transitions later.
  Fits : Trace → Nat → Tree A → Set
  Fits seen r t = Seen seen t × (all-of-it first t ≡ length seen + r)

  private
    the-end : (t : Tree A) (n : Nat) → all-of-it first t ≡ n → Ends n (resumed (by-rounds first t))
    the-end t n e = subst (λ n → Ends n (resumed (by-rounds first t))) e (snd (its-end (resumed (by-rounds first t))))

    is-the-end : (t : Tree A) (n : Nat) → Ends n (resumed (by-rounds first t)) → all-of-it first t ≡ n
    is-the-end t n E = Ends-once (all-of-it first t) n (resumed (by-rounds first t)) (snd (its-end (resumed (by-rounds first t)))) E

    not-both : {q : Status} → q ≡ exhausted → q ≡ cut → ⊥
    not-both {exhausted} e ()
    not-both {cut}       ()

  ----------------------------------------------------------------------
  -- Just these ends

  complete : (seen : Trace) (r : Nat) (t : Tree A) → Fits seen r t → can-end first seen r ≡ true
  complete []       zero    t (f , e) = ⊥-elim (not-both (the-end t 0 e) refl)
  complete []       (suc r) t (f , e) = left-if r (first-moves first false) (places-of (next s)) (quiet-first first (places-of (next s)) (some (fst (stepped 1 s))) (first-step first t))
      (to-close r (next s) (fewer-left 1 r s (the-end t (suc r) e)))
    where s = by-rounds first t
  complete (b ∷ bs) r       t ((c , (o , f)) , e) = left-if r (reached first b bs) (places-of s′)
      (reached-if first b bs (places-of (next s)) (places-of s′) (subst (λ b → places-of (next s) ∈ first-moves first b) o (first-step first t)) (to-run bs (next s) f))
      (to-close r s′ (ends-behind (length bs) r (next s) (fewer-left 1 (length bs + r) s (the-end t (suc (length bs + r)) e))))
    where
    s  = by-rounds first t
    s′ = behind (length bs) (next s)

  refuted : (seen : Trace) (r : Nat) → can-end first seen r ≡ false → (t : Tree A) → Fits seen r t → ⊥
  refuted seen r e t f = no (trans (sym (complete seen r t f)) e)
    where
    no : true ≡ false → ⊥
    no ()

  private
    silent-length : (r : Nat) → length (silent r) ≡ r
    silent-length zero    = refl
    silent-length (suc r) = cong suc (silent-length r)

  module _ (a : A) where

    sound : (seen : Trace) (r : Nat) → can-end first seen r ≡ true → Σ (Tree A) (Fits seen r)
    sound []       zero    ()
    sound []       (suc r) e = by (only-left r (first-moves first false) e)
      where
      by : _ → Σ (Tree A) (Fits [] (suc r))
      by (P , (i , c)) = on (made-first a first false (silent r) P i (closing r P c))
        where
        on : _ → Σ (Tree A) (Fits [] (suc r))
        on (t , (f , E)) = t , (tt , is-the-end t (suc r) (subst (λ n → Ends (suc n) (resumed (by-rounds first t))) (silent-length r) E))
    sound (b ∷ bs) r       e = by (only-left r (reached first b bs) e)
      where
      by : _ → Σ (Tree A) (Fits (b ∷ bs) r)
      by (Q , (i , c)) = through (only-reached first b bs Q i)
        where
        through : _ → Σ (Tree A) (Fits (b ∷ bs) r)
        through (P , (j , q)) = on (made-first a first b (bs ++ silent r) P j (run-++ bs (silent r) q (closing r Q c)))
          where
          on : _ → Σ (Tree A) (Fits (b ∷ bs) r)
          on (t , (f , E)) = t , (fst (follows-++ (b ∷ bs) (silent r) (by-rounds first t) f) ,
            is-the-end t (suc (length bs + r)) (subst (λ n → Ends (suc n) (resumed (by-rounds first t))) (trans (length-++ bs (silent r)) (cong (length bs +_) (silent-length r))) E))

  ----------------------------------------------------------------------
  -- All that are later

  private
    a-larger : (m r : Nat) → suc m ≤ r → suc m ≤ suc r
    a-larger zero    r       p = tt
    a-larger (suc m) (suc r) p = a-larger m r p

    one-later : (E : Ends-left) (r : Nat) → is-left E (suc r) ≡ true → is-left E (suc (suc r)) ≡ true
    one-later (ends h nothing)  r ()
    one-later (ends h (just m)) r e = up m (suc (suc r)) e
      where
      open import Agda.Builtin.Nat using (_<_)
      up : (m n : Nat) → (m < n) ≡ true → (m < suc n) ≡ true
      up zero    n       e = refl
      up (suc m) (suc n) e = up m n e

  any-later : (b : Bool) (bs : Trace) (r d : Nat) → can-end first (b ∷ bs) (suc r) ≡ true → can-end first (b ∷ bs) (suc (d + r)) ≡ true
  any-later b bs r zero    e = e
  any-later b bs r (suc d) e = one-later (possible first b bs) (d + r) (any-later b bs r d e)

  -- `goes-on` says if there is such an end.
  goes-on-if : (seen : Trace) (r : Nat) → can-end first seen (suc r) ≡ true → goes-on first seen ≡ true
  goes-on-if []       r e = refl
  goes-on-if (b ∷ bs) r e with possible first b bs
  goes-on-if (b ∷ bs) r e  | ends h (just m) = refl
  goes-on-if (b ∷ bs) r () | ends h nothing

  only-goes-on : (seen : Trace) → goes-on first seen ≡ true → Σ Nat λ r → can-end first seen (suc r) ≡ true
  only-goes-on [] e = zero , at-once first
    where
    at-once : (n : Nat) → is-left (possible n false []) zero ≡ true
    at-once zero    = refl
    at-once (suc n) = refl
  only-goes-on (b ∷ bs) e with possible first b bs
  only-goes-on (b ∷ bs) e  | ends h (just m) = m , below m
    where
    open import Agda.Builtin.Nat using (_<_)
    below : (m : Nat) → (m < suc (suc m)) ≡ true
    below zero    = refl
    below (suc m) = below m
  only-goes-on (b ∷ bs) () | ends h nothing

  ----------------------------------------------------------------------
  -- Replies that weren't seen

  hidden : (seen cs : Trace) (r : Nat) (t : Tree A) → Hides seen cs → Fits seen r t → can-end first cs r ≡ true
  hidden []       []       r t h f = complete [] r t f
  hidden []       (_ ∷ _)  r t () f
  hidden (_ ∷ _)  []       r t () f
  hidden (b ∷ bs) (c ∷ cs) r t h f = by (only-left r (reached first b bs) (complete (b ∷ bs) r t f))
    where
    at-first : (P : Places) (c : Bool) → Hides (b ∷ bs) (c ∷ cs) → P ∈ first-moves first b → (P ∈ first-moves first c) × Hides bs cs
    at-first P true  (e , h) m = subst (λ b → P ∈ first-moves first b) e m , h
    at-first P false h       m = quiet-first first P b m , h
    by : _ → can-end first (c ∷ cs) r ≡ true
    by (Q , (i , k)) = on (only-reached first b bs Q i)
      where
      on : _ → can-end first (c ∷ cs) r ≡ true
      on (P , (m , q)) = left-if r (reached first c cs) Q (reached-if first c cs P Q (fst (at-first P c h m)) (quieter bs cs P Q (snd (at-first P c h m)) q)) k

  -- With a text at T whose earlier replies nobody has kept: what can be true of any of them.
  silence-hides : (earlier bs : Trace) → Hides (earlier ++ bs) (silent (length earlier) ++ bs)
  silence-hides []            bs = itself bs
    where
    itself : (bs : Trace) → Hides bs bs
    itself []           = tt
    itself (true ∷ bs)  = refl , itself bs
    itself (false ∷ bs) = itself bs
  silence-hides (_ ∷ earlier) bs = silence-hides earlier bs

  ----------------------------------------------------------------------
  -- The credit, for a search at T

  module _ (earlier bs : Trace) (rs : List Request) where

    private
      T = length earlier
      seen = earlier ++ bs

      from-is : (t : Tree A) → from first T t ≡ behind T (by-rounds first t)
      from-is t = behind-is T (by-rounds first t)

      shown-is : (t : Tree A) → Seen seen t → shown first T (length bs) t ≡ bs
      shown-is t f = trans (cong (λ s → recorded (length bs) s) (from-is t)) (recorded-is bs (behind T (by-rounds first t)) (snd (follows-++ earlier bs (by-rounds first t) f)))

      same-follows : (n : Nat) (s s′ : Session A) (cs : Trace) → length cs ≡ n → Same-replies n s s′ → Follows s cs → Follows s′ cs
      same-follows n       s s′ []       l r                   f             = tt
      same-follows (suc n) s s′ (c ∷ cs) l (i , (v , r))       (k , (o , f)) = trans (sym i) k , (trans (sym (cong some v)) o , same-follows n (next s) (next s′) cs (cong pred l) r f)
        where
        pred : Nat → Nat
        pred zero    = zero
        pred (suc n) = n
      same-follows zero    s s′ (c ∷ cs) () r f

      still-seen : (t t′ : Tree A) → Same-until first (T + length bs) t t′ → Seen seen t → Seen seen t′
      still-seen t t′ r f = same-follows (T + length bs) (by-rounds first t) (by-rounds first t′) seen (length-++ earlier bs) r f

      -- What is said of an end, from T on
      from-T : (r : Nat) → length seen + r ≡ T + (length bs + r)
      from-T r = trans (cong (_+ r) (length-++ earlier bs)) (assoc T (length bs) r)

    ends-enough : (r : Nat) (t : Tree A) → Fits seen r t → Σ Nat λ c → (reserve T bs (just (length bs + r)) rs ≡ just c) × (needs first T rs t ≤ c)
    ends-enough r t (f , e) = subst (λ bs′ → Σ Nat λ c → (reserve T bs′ (just (length bs + r)) rs ≡ just c) × (needs first T rs t ≤ c)) (shown-is t f)
      (enough first T (length bs) rs t (just (length bs + r)) (trans e (from-T r)))

    ends-least : (r : Nat) (t : Tree A) → Fits seen r t → Σ (Tree A) λ t′ → Fits seen r t′ × (reserve T bs (just (length bs + r)) rs ≡ just (needs first T rs t′))
    ends-least r t (f , e) = by (worst-ended first T (length bs) (length bs + r) rs t (trans e (from-T r)))
      where
      by : _ → Σ (Tree _) λ t′ → Fits seen r t′ × (reserve T bs (just (length bs + r)) rs ≡ just (needs first T rs t′))
      by (t′ , (s , (e′ , i))) = t′ , ((still-seen t t′ s f , trans e′ (sym (from-T r))) , subst (λ bs′ → reserve T bs′ (just (length bs + r)) rs ≡ just (needs first T rs t′)) (shown-is t f) i)

    private
      take-out : {x y : Nat} → just x ≡ just y → x ≡ y
      take-out {x} e = cong (λ { (just n) → n ; nothing → x }) e

      -- Every tree has an end behind what was seen of it.
      has-end : (t : Tree A) → Seen seen t → Σ Nat λ r → Fits seen r t
      has-end t f = by (its-end (resumed (behind (length seen) (by-rounds first t))))
        where
        long-enough : (cs : Trace) (s : Session _) → Follows s cs → (n : Nat) → Ends n (resumed s) → Σ Nat λ r → n ≡ length cs + r
        long-enough []       s f             n       E       = n , refl
        long-enough (c ∷ cs) s (k , (o , f)) zero    E       = ⊥-elim (not-both E k)
        long-enough (c ∷ cs) s (k , (o , f)) (suc n) E       = on (long-enough cs (next s) f n (fewer-left 1 n s E))
          where
          on : _ → _
          on (r , e) = r , cong suc e
        by : _ → Σ Nat λ r → Fits seen r t
        by _ = on (long-enough seen (by-rounds first t) f (all-of-it first t) (snd (its-end (resumed (by-rounds first t)))))
          where
          on : _ → Σ Nat λ r → Fits seen r t
          on (r , e) = r , (f , e)

    -- For a stated end
    credit-to-safe : (r c : Nat) → credit-to first T earlier bs r rs ≡ just c → (t : Tree A) → Fits seen r t → needs first T rs t ≤ c
    credit-to-safe r c i t f with can-end first seen r
    credit-to-safe r c () t f | false
    credit-to-safe r c i  t f | true = by (ends-enough r t f)
      where
      by : _ → needs first T rs t ≤ c
      by (d , (j , p)) = subst (needs first T rs t ≤_) (take-out (trans (sym j) i)) p

    credit-to-least : A → (r c : Nat) → credit-to first T earlier bs r rs ≡ just c → Σ (Tree A) λ t → Fits seen r t × (needs first T rs t ≡ c)
    credit-to-least a r c i with can-end first seen r in k
    credit-to-least a r c () | false
    credit-to-least a r c i  | true = by (sound a seen r k)
      where
      by : _ → Σ (Tree _) λ t → Fits seen r t × (needs first T rs t ≡ c)
      by (t , f) = on (ends-least r t f)
        where
        on : _ → Σ (Tree _) λ t → Fits seen r t × (needs first T rs t ≡ c)
        on (t′ , (f′ , j)) = t′ , (f′ , take-out (trans (sym j) i))

    credit-to-none : (r : Nat) → credit-to first T earlier bs r rs ≡ nothing → (t : Tree A) → Fits seen r t → ⊥
    credit-to-none r i t f with can-end first seen r in k
    credit-to-none r i t f | false = refuted seen r k t f
    credit-to-none r i t f | true  = by (ends-enough r t f)
      where
      no : {c : Nat} → just c ≡ nothing → ⊥
      no ()
      by : _ → ⊥
      by (c , (j , _)) = no (trans (sym j) i)

    -- Without one
    private
      -- If the search can't go on, it is over here.
      is-over : goes-on first seen ≡ false → (t : Tree A) → Seen seen t → Fits seen zero t
      is-over g t f = by (has-end t f)
        where
        no : true ≡ false → ⊥
        no ()
        by : _ → Fits seen zero t
        by (zero  , h) = h
        by (suc r , h) = ⊥-elim (no (trans (sym (goes-on-if seen r (complete seen (suc r) t h))) g))

      open-enough : (t : Tree A) → Seen seen t → needs first T rs t ≤ replay-known T (known bs nothing) rs
      open-enough t f = by (enough first T (length bs) rs t nothing tt)
        where
        by : _ → needs first T rs t ≤ replay-known T (known bs nothing) rs
        by (c , (i , p)) = subst (needs first T rs t ≤_) (sym (take-out (trans (cong (λ bs → just (replay-known T (known bs nothing) rs)) (sym (shown-is t f))) i))) p

      open-least : (t : Tree A) (r : Nat) → Fits seen (suc r) t → Σ (Tree A) λ t′ → Seen seen t′ × (needs first T rs t′ ≡ replay-known T (known bs nothing) rs)
      open-least t r (f , e) = by (worst-open first T (length bs) rs t not-over)
        where
        not-over : state-of (from first (T + length bs) t) ≡ cut
        not-over = subst (λ s → state-of s ≡ cut) (sym (trans (behind-is (T + length bs) (by-rounds first t)) (cong (λ n → behind n (by-rounds first t)) (sym (length-++ earlier bs)))))
          (fst (ends-behind (length seen) (suc r) (by-rounds first t) (the-end t (length seen + suc r) e)))
        by : _ → Σ (Tree _) λ t′ → Seen seen t′ × (needs first T rs t′ ≡ replay-known T (known bs nothing) rs)
        by (t′ , (s , i)) = t′ , (still-seen t t′ s f , trans i (cong (λ bs → replay-known T (known bs nothing) rs) (shown-is t f)))

      here-is : length bs + 0 ≡ length bs
      here-is = +-zero (length bs)

    credit-safe : (c : Nat) → credit first T earlier bs rs ≡ just c → (t : Tree A) → Seen seen t → needs first T rs t ≤ c
    credit-safe c i t f with goes-on first seen in g
    credit-safe c i t f | true = subst (needs first T rs t ≤_) (take-out i) (open-enough t f)
    credit-safe c i t f | false with can-end first seen zero
    credit-safe c () t f | false | false
    credit-safe c i  t f | false | true = by (ends-enough zero t (is-over g t f))
      where
      by : _ → needs first T rs t ≤ c
      by (d , (j , p)) = subst (needs first T rs t ≤_) (take-out (trans (sym j) (trans (cong (λ e → reserve T bs (just e) rs) here-is) i))) p

    credit-least : A → (c : Nat) → credit first T earlier bs rs ≡ just c → Σ (Tree A) λ t → Seen seen t × (needs first T rs t ≡ c)
    credit-least a c i with goes-on first seen in g
    credit-least a c i | true = by (only-goes-on seen g)
      where
      by : _ → Σ (Tree _) λ t → Seen seen t × (needs first T rs t ≡ c)
      by (r , k) = on (sound a seen (suc r) k)
        where
        on : _ → Σ (Tree _) λ t → Seen seen t × (needs first T rs t ≡ c)
        on (t , f) = last (open-least t r f)
          where
          last : _ → Σ (Tree _) λ t → Seen seen t × (needs first T rs t ≡ c)
          last (t′ , (f′ , j)) = t′ , (f′ , trans j (take-out i))
    credit-least a c i | false with can-end first seen zero in k
    credit-least a c () | false | false
    credit-least a c i  | false | true = by (sound a seen zero k)
      where
      by : _ → Σ (Tree _) λ t → Seen seen t × (needs first T rs t ≡ c)
      by (t , f) = on (ends-least zero t f)
        where
        on : _ → Σ (Tree _) λ t → Seen seen t × (needs first T rs t ≡ c)
        on (t′ , (f′ , j)) = t′ , (fst f′ , take-out (trans (sym j) (trans (cong (λ e → reserve T bs (just e) rs) here-is) i)))

    credit-none : credit first T earlier bs rs ≡ nothing → (t : Tree A) → Seen seen t → ⊥
    credit-none i t f with goes-on first seen in g
    credit-none () t f | true
    credit-none i  t f | false with can-end first seen zero in k
    credit-none i  t f | false | false = refuted seen zero k t (is-over g t f)
    credit-none i  t f | false | true  = by (ends-enough zero t (is-over g t f))
      where
      no : {c : Nat} → just c ≡ nothing → ⊥
      no ()
      by : _ → ⊥
      by (c , (j , _)) = no (trans (sym j) (trans (cong (λ e → reserve T bs (just e) rs) here-is) i))

    to-an-end : A → (r c d : Nat) → credit-to first T earlier bs r rs ≡ just c → credit first T earlier bs rs ≡ just d → c ≤ d
    to-an-end a r c d i j = by (credit-to-least a r c i)
      where
      by : _ → c ≤ d
      by (t , (f , e)) = subst (_≤ d) e (credit-safe d j t (fst f))
