{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38F, what the stream means, for a sound ledger and right answers.
--
-- * Each certificate is a lower bound: the five different members share at least so many things (`stream-right`), also after any part of the
--   stream, and in the book (`evidence-right`).
-- * For an anchor that is read, each choice of further members with a positive excess is in the stream (`none-left-out`), and the book has at least
--   that number for these five (`kept-for`). That is about the numbers that are read. What isn't known is read as 0, or the anchor is left out.
-- * The stream begins with what CA37F finds first (`first-hit`).
module CA38F.Right where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (# ; _⊕_ ; arrange ; choose ; _<_ ; +-mono ; +-assoc ; +-zero ; difference-least)
open import CA13H.Language using (Var ; _⇔_)
open import CA15C.Finite using (size)
open import CA28P.Lists using (Listing)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (each ; everyone)
open import CA30R.Ledger using (Ledger ; larger)
open import CA31D.Right using () renaming (module Tight to Two)
open import CA34H.Cliques using (names)
open import CA35D.Right using (Picked ; All-in)
open import CA36E.Quads using (Answers ; five)
open import CA36E.Right using (module Fifths)
open import CA37F.Anchor
open import CA37F.Right using (Differ ; differ ; as-five-is ; list-of ; those-of) renaming (module General to Anchored)
open import CA38F.Keys
open import CA38F.Largest
open import CA38F.Stream

private variable
  A B : Set
  n : Nat

------------------------------------------------------------------------
-- 1. Lists and numbers

private
  both-in : {P : A → Set} (as bs : List A) → All-in P as → All-in P bs → All-in P (as ++ bs)
  both-in []       bs _        q = q
  both-in (a ∷ as) bs (p , ps) q = p , both-in as bs ps q

  parts-in : {P : A → Set} (as bs : List A) → All-in P (as ++ bs) → All-in P as × All-in P bs
  parts-in []       bs h        = tt , h
  parts-in (a ∷ as) bs (p , ps) = let q , r = parts-in as bs ps in (p , q) , r

  each-in : {P : A → Set} (as : List A) → ((a : A) → a ∈ as → P a) → All-in P as
  each-in []       f = tt
  each-in (a ∷ as) f = f a (inl refl) , each-in as (λ b m → f b (inr m))

  into-in : {P : A → Set} (m : Maybe A) (as : List A) → ((a : A) → m ≡ just a → P a) → All-in P as → All-in P (into m as)
  into-in nothing  as f h = h
  into-in (just a) as f h = f a refl , h

  less-more : (a b c : Nat) → (a < b) ≡ true → b ≤ c → (a < c) ≡ true
  less-more a       zero    c       () _
  less-more a       (suc b) zero    _  ()
  less-more zero    (suc b) (suc c) _  _ = refl
  less-more (suc a) (suc b) (suc c) e  h = less-more a b c e h

  something-left : (a b k : Nat) → a - b ≡ suc k → (b < a) ≡ true
  something-left zero    zero    k ()
  something-left zero    (suc b) k ()
  something-left (suc a) zero    k _ = refl
  something-left (suc a) (suc b) k e = something-left a b k e

  limit-is : (p : Nat) (es : List A) → all-but-one p es ≡ limit p (size es)
  limit-is p []           = refl
  limit-is p (_ ∷ [])     = refl
  limit-is p (_ ∷ e ∷ es) = cong (p +_) (limit-is p (e ∷ es))

  appended : (as : List A) (b : A) (cs : List A) → (as ++ b ∷ []) ++ cs ≡ as ++ (b ∷ cs)
  appended []       b cs = refl
  appended (a ∷ as) b cs = cong (a ∷_) (appended as b cs)

  and-nothing : (as : List A) → as ++ [] ≡ as
  and-nothing []       = refl
  and-nothing (a ∷ as) = cong (a ∷_) (and-nothing as)

  down : {a b : Nat} → suc a ≡ suc b → a ≡ b
  down = cong λ { zero → zero ; (suc a) → a }

  members-are : (f : Found n) → members f ≡ list-of (five-members f)
  members-are (found (five _ _ _ _ _) _) = refl

------------------------------------------------------------------------
-- 2. One anchor

module _ (ns : Family Nat n) (t : Ledger n) (st : Answers n) where
  private
    N = judged-by ns t st

  -- Nothing that was there is lost.
  picks-rest : (ps : List (Var n)) (p lim k have : Nat) (cs : List (Entry n)) (rs : Ranked n) (rest : List (Found n)) (f : Found n) →
               f ∈ rest → f ∈ picks ns t st ps p lim k have cs rs rest
  picks-rest ps p lim zero    have cs rs                       rest f m = by (N ps p cs)
    where
    by : (a : Maybe (Found n)) → f ∈ into a rest
    by nothing  = m
    by (just _) = inr m
  picks-rest ps p lim (suc k) have cs []                       rest f m = m
  picks-rest ps p lim (suc k) have cs ((es , (v , b)) ∷ rs) rest f m = choosing (f ∈_) (lim < have + all-values (keep (suc k) es))
    (λ _ → picks-rest ps p lim k (have + v) (cs ++ (v , b) ∷ []) rs (picks ns t st ps p lim (suc k) have cs rs rest) f (picks-rest ps p lim (suc k) have cs rs rest f m)) (λ _ → m)

  -- Each choice that says something is there.
  picks-has : (m : Nat) (ps : List (Var n)) (p lim k have : Nat) (chosen es cs : List (Entry n)) (rest : List (Found n)) (f : Found n) →
              Picked cs es → size cs ≡ k → k ≤ m → (lim < have + all-values cs) ≡ true → N ps p (chosen ++ cs) ≡ just f →
              f ∈ picks ns t st ps p lim k have chosen (ranked m es) rest
  picks-has m ps p lim zero    have chosen es             []       rest f pk s h l j =
    subst (λ a → f ∈ into a rest) (sym (trans (cong (N ps p) (sym (and-nothing chosen))) j)) (inl refl)
  picks-has m ps p lim zero    have chosen es             (_ ∷ _)  rest f pk () h l j
  picks-has m ps p lim (suc k) have chosen es             []       rest f pk () h l j
  picks-has m ps p lim (suc k) have chosen []             (c ∷ cs) rest f () s h l j
  picks-has m ps p lim (suc k) have chosen ((v , b) ∷ es) (c ∷ cs) rest f pk s h l j =
      subst (λ c → f ∈ choose c inner rest) (sym open-part) (by pk)
    where
    rs    = ranked m es
    e     = v , b
    later = picks ns t st ps p lim (suc k) have chosen rs rest
    inner = picks ns t st ps p lim k (have + v) (chosen ++ e ∷ []) rs later
    open-part : (lim < have + all-values (keep (suc k) (put m e (top rs)))) ≡ true
    open-part = less-more lim (have + all-values (c ∷ cs)) (have + all-values (keep (suc k) (put m e (top rs)))) l
      (+-mono have have (all-values (c ∷ cs)) (all-values (keep (suc k) (put m e (top rs)))) (≤-refl have)
        (subst (λ q → all-values (c ∷ cs) ≤ all-values (keep q (put m e (top rs)))) s (top-best m (e ∷ es) (c ∷ cs) pk (subst (_≤ m) (sym s) h))))
    by : Picked (c ∷ cs) (e ∷ es) → f ∈ inner
    by (inl (q , pk′)) = picks-has m ps p lim k (have + v) (chosen ++ e ∷ []) es cs later f pk′ (down s) (≤-trans k (suc k) m (up k) h)
        (subst (λ x → (lim < x) ≡ true) (trans (cong (λ c → have + (fst c + all-values cs)) (sym q)) (sym (+-assoc have v (all-values cs)))) l)
        (trans (cong (N ps p) (trans (appended chosen e cs) (cong (λ c → chosen ++ c ∷ cs) q))) j)
      where
      up : (a : Nat) → a ≤ suc a
      up zero    = tt
      up (suc a) = up a
    by (inr pk′) = picks-rest ps p lim k (have + v) (chosen ++ e ∷ []) rs later f (picks-has m ps p lim (suc k) have chosen es (c ∷ cs) rest f pk′ s h l j)

  -- And nothing else
  picks-only : {P : Entry n → Set} {Q : Found n → Set} (ps : List (Var n)) (p lim : Nat) → ((es : List (Entry n)) → All-in P es → (f : Found n) → N ps p es ≡ just f → Q f) →
               (k have : Nat) (cs : List (Entry n)) (rs : Ranked n) (rest : List (Found n)) → All-in P cs → All-in (λ r → P (snd r)) rs → All-in Q rest → All-in Q (picks ns t st ps p lim k have cs rs rest)
  picks-only ps p lim right zero    have cs rs rest c r q = into-in (N ps p cs) rest (right cs c) q
  picks-only ps p lim right (suc k) have cs [] rest c r q = q
  picks-only {Q = Q} ps p lim right (suc k) have cs ((es , (v , b)) ∷ rs) rest c (r , rs′) q = choosing (All-in Q) (lim < have + all-values (keep (suc k) es))
    (λ _ → picks-only ps p lim right k (have + v) (cs ++ (v , b) ∷ []) rs (picks ns t st ps p lim (suc k) have cs rs rest) (both-in cs ((v , b) ∷ []) c (r , tt)) rs′
      (picks-only ps p lim right (suc k) have cs rs rest c rs′ q)) (λ _ → q)

  ----------------------------------------------------------------------
  -- 3. All anchors

  private
    reads : List (Var n) → Var n → Nat
    reads ps b = at-least-of ns t st (b ∷ ps)

  largest-rest : (rs : List (Row ns t st)) (rest : List (Found n)) (f : Found n) → f ∈ rest → f ∈ largest ns t st rs rest
  largest-rest []                   rest f m = m
  largest-rest (row ps p w os ∷ rs) rest f m = by (N ps p (top os))
    where
    by : (a : Maybe (Found n)) → f ∈ into a (largest ns t st rs rest)
    by nothing  = largest-rest rs rest f m
    by (just _) = inr (largest-rest rs rest f m)

  in-rows : (m : Nat) (ss : List (Split n)) (rs : List (Row ns t st)) (f : Found n) → f ∈ all-of-them ns t st rs → f ∈ all-of-them ns t st (rows ns t st m ss rs)
  in-rows m []               rs f q = q
  in-rows m ((ps , os) ∷ ss) rs f q = by (at-most-of ns t st ps)
    where
    rest = in-rows m ss rs f q
    by : (a : Maybe Nat) → f ∈ all-of-them ns t st (row-of ns t st m ps os a (rows ns t st m ss rs))
    by nothing        = rest
    by (just zero)    = rest
    by (just (suc p)) = picks-rest ps (suc p) (limit (suc p) m) m 0 [] (ranked m (entries (reads ps) os)) (all-of-them ns t st (rows ns t st m ss rs)) f rest

  one-row : (m : Nat) (ss : List (Split n)) (rs : List (Row ns t st)) (ps os : List (Var n)) (p : Nat) (cs : List (Entry n)) (f : Found n) →
            (ps , os) ∈ ss → at-most-of ns t st ps ≡ just (suc p) → Picked cs (entries (reads ps) os) → size cs ≡ m → N ps (suc p) cs ≡ just f →
            f ∈ all-of-them ns t st (rows ns t st m ss rs)
  one-row m ((qs , us) ∷ ss) rs ps os p cs f (inl q) a pk s j =
      subst (λ a → f ∈ all-of-them ns t st (row-of ns t st m qs us a (rows ns t st m ss rs))) (sym (trans (cong (λ u → at-most-of ns t st (fst u)) q) a))
        (picks-has m qs (suc p) (limit (suc p) m) m 0 [] (entries (reads qs) us) cs (all-of-them ns t st (rows ns t st m ss rs)) f
          (subst (λ u → Picked cs (entries (reads (fst u)) (snd u))) (sym q) pk) s (≤-refl m) enough (subst (λ u → N (fst u) (suc p) cs ≡ just f) (sym q) j))
    where
    enough : (limit (suc p) m < all-values cs) ≡ true
    enough = subst (λ l → (l < all-values cs) ≡ true) (trans (limit-is (suc p) cs) (cong (limit (suc p)) s))
      (something-left (all-values cs) (all-but-one (suc p) cs) (one-less f) (sym (fst (snd (as-five-is (their-names cs ++ ps) _ f j)))))
  one-row m ((qs , us) ∷ ss) rs ps os p cs f (inr i) a pk s j = by (at-most-of ns t st qs)
    where
    rest = one-row m ss rs ps os p cs f i a pk s j
    by : (a : Maybe Nat) → f ∈ all-of-them ns t st (row-of ns t st m qs us a (rows ns t st m ss rs))
    by nothing        = rest
    by (just zero)    = rest
    by (just (suc q)) = picks-rest qs (suc q) (limit (suc q) m) m 0 [] (ranked m (entries (reads qs) us)) (all-of-them ns t st (rows ns t st m ss rs)) f rest

  -- `ps` is an anchor with an upper number, and `cs` a choice of the others, each with what is known of its share.
  none-left-out : (sizes : List Nat) (r : Nat) (ps os : List (Var n)) (p : Nat) (cs : List (Entry n)) (f : Found n) →
                  r ∈ sizes → (ps , os) ∈ choices r (names (everyone n)) [] → at-most-of ns t st ps ≡ just (suc p) →
                  Picked cs (entries (λ b → at-least-of ns t st (b ∷ ps)) os) → size cs ≡ 5 - r → judged-by ns t st ps (suc p) cs ≡ just f →
                  f ∈ stream ns t st (rows-of ns t st sizes)
  none-left-out sizes r ps os p cs f i s a pk z j = largest-rest (rows-of ns t st sizes) (all-of-them ns t st (rows-of ns t st sizes)) f (go sizes i)
    where
    go : (sizes : List Nat) → r ∈ sizes → f ∈ all-of-them ns t st (rows-of ns t st sizes)
    go (r ∷ sizes) (inl refl) = one-row (5 - r) (choices r (names (everyone n)) []) (rows-of ns t st sizes) ps os p cs f s a pk z j
    go (q ∷ sizes) (inr m)    = in-rows (5 - q) (choices q (names (everyone n)) []) (rows-of ns t st sizes) f (go sizes m)

  -- So the book has it, if it looked at the whole stream.
  kept-for : (sizes : List Nat) (f : Found n) → f ∈ stream ns t st (rows-of ns t st sizes) → shares f ≤ said (in-place (members f)) (collect (stream ns t st (rows-of ns t st sizes)) [])
  kept-for sizes f = retained f (stream ns t st (rows-of ns t st sizes)) []

  -- CA37F's scan that stops at the first five, for one size
  first-of : List (Found n) → Maybe (Found n)
  first-of []      = nothing
  first-of (f ∷ _) = just f

  first-hit : (m : Nat) (ss : List (Split n)) → first-of (largest ns t st (rows ns t st m ss []) []) ≡ scan ns t st first-one m ss
  first-hit m []               = refl
  first-hit m ((ps , os) ∷ ss) = by (at-most-of ns t st ps)
    where
    hit : (a b : Maybe (Found n)) → a ≡ b → first-of (into a (largest ns t st (rows ns t st m ss []) [])) ≡ went-on ns t st first-one m ss first-one b
    hit nothing  _ refl = first-hit m ss
    hit (just _) _ refl = refl
    by : (a : Maybe Nat) → first-of (largest ns t st (row-of ns t st m ps os a (rows ns t st m ss [])) []) ≡ went-on ns t st first-one m ss first-one (tried ns t st ps m os a)
    by nothing        = first-hit m ss
    by (just zero)    = first-hit m ss
    by (just (suc p)) = hit _ _ (cong (N ps (suc p)) (top-is m (reads ps) os))

------------------------------------------------------------------------
-- 4. What a certificate says

module General {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
               (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
               (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Two d Shows listed meet meet-exact number number-right using (Sound)
  open Fifths d Shows listed meet meet-exact number number-right using (Sound₄)
  open Anchored d Shows listed meet meet-exact number number-right using (with-all ; all-met ; anchor ; Common ; at-most-right ; at-least-right)

  -- The excess is a lower bound, never an upper one.
  lower-bound : (p : X) (bs : List X) → all-met p bs - all-but-one (number p) bs ≤ number (with-all p bs)
  lower-bound p bs = difference-least (all-met p bs) (all-but-one (number p) bs) (number (with-all p bs)) (anchor p bs)

  module _ (xs : Family X n) where

    -- Something with at least so many things, all of them in each of these members
    Share : List (Var n) → Nat → Set
    Share ps e = Σ X λ z → ((v : A) → Shows z v → All-in (λ a → Shows (at xs a) v) ps) × (e ≤ number z)

    Right-five : Found n → Set
    Right-five f = Differ (members f) × Share (members f) (shares f)

    -- The same for an entry of the book. The key has the members of some five different ones.
    Right-entry : Certificate n → Set
    Right-entry (k , e) = Σ (List (Var n)) λ ps → (k ≡ in-place ps) × ((size ps ≡ 5) × (Differ ps × (Share ps e × Share k e)))

    module _ (t : Ledger n) (s : Sound xs t) (st : Answers n) (s₄ : Sound₄ xs st) where
      private
        ns = each number xs

        Fits : X → Entry n → Set
        Fits x (v , b) = v ≤ number (meet x (at xs b))

        all-show : (x : X) (ps : List (Var n)) → ((v : A) → Shows x v → All-in (λ a → Shows (at xs a) v) ps) → (es : List (Entry n)) (v : A) →
                   Shows (with-all x (those-of (at xs) (their-names es))) v → All-in (λ a → Shows (at xs a) v) (their-names es ++ ps)
        all-show x ps h []             v q = h v q
        all-show x ps h ((_ , b) ∷ es) v q = let y , z = fst (meet-exact (with-all x (those-of (at xs) (their-names es))) (at xs b) v) q in z , all-show x ps h es v y

        values-below : (x : X) (es : List (Entry n)) → All-in (Fits x) es → all-values es ≤ all-met x (those-of (at xs) (their-names es))
        values-below x []             h        = tt
        values-below x ((v , b) ∷ es) (q , qs) = +-mono v (number (meet x (at xs b))) (all-values es) (all-met x (those-of (at xs) (their-names es))) q (values-below x es qs)

        parts-below : (p q : Nat) → p ≤ q → (es : List (Entry n)) → all-but-one p (those-of (at xs) (their-names es)) ≤ all-but-one q es
        parts-below p q h []           = tt
        parts-below p q h (_ ∷ [])     = tt
        parts-below p q h (_ ∷ e ∷ es) = +-mono p q (all-but-one p (those-of (at xs) (their-names (e ∷ es)))) (all-but-one q (e ∷ es)) h (parts-below p q h (e ∷ es))

        judged-right : (ps : List (Var n)) (p : Nat) (x : X) → Common xs ps x → number x ≤ p → (es : List (Entry n)) → All-in (Fits x) es → (f : Found n) → judged-by ns t st ps p es ≡ just f → Right-five f
        judged-right ps p x h l es b f e = subst Differ (sym same) (subst Differ q (differ _ u)) , with-all x ys
            , (λ v w → subst (All-in _) (trans q (sym same)) (all-show x ps (λ v → fst (h v)) es v w))
            , subst (_≤ number (with-all x ys)) (sym k) (difference-least (all-values es) (all-but-one p es) (number (with-all x ys))
                (≤-trans (all-values es) (all-met x ys) (all-but-one p es + number (with-all x ys)) (values-below x es b)
                  (≤-trans (all-met x ys) (all-but-one (number x) ys + number (with-all x ys)) (all-but-one p es + number (with-all x ys)) (anchor x ys)
                    (+-mono (all-but-one (number x) ys) (all-but-one p es) (number (with-all x ys)) (number (with-all x ys)) (parts-below (number x) p l es) (≤-refl (number (with-all x ys)))))))
          where
          ys   = those-of (at xs) (their-names es)
          is   = as-five-is (their-names es ++ ps) (all-values es - all-but-one p es) f e
          q    = fst is
          k    = fst (snd is)
          u    = snd (snd is)
          same = members-are f

        -- What is read of an anchor is right.
        Right-row : Row ns t st → Set
        Right-row (row ps p m os) = Σ X λ x → Common xs ps x × ((number x ≤ p) × (All-in (Fits x) (top os) × All-in (λ r → Fits x (snd r)) os))

        ranked-fits : {P : Entry n → Set} (m : Nat) (es : List (Entry n)) → All-in P es → All-in P (top (ranked m es)) × All-in (λ r → P (snd r)) (ranked m es)
        ranked-fits m []       _        = tt , tt
        ranked-fits m (e ∷ es) (p , ps) = let q , r = ranked-fits m es ps in all-put m e (top (ranked m es)) p q , p , r

        entries-fit : (ps : List (Var n)) (x : X) → Common xs ps x → (os : List (Var n)) → All-in (Fits x) (entries (λ b → at-least-of ns t st (b ∷ ps)) os)
        entries-fit ps x h []       = tt
        entries-fit ps x h (b ∷ os) = at-least-right xs t s st s₄ (b ∷ ps) (meet x (at xs b)) with-one , entries-fit ps x h os
          where
          with-one : Common xs (b ∷ ps) (meet x (at xs b))
          with-one v = (λ w → let y , z = fst (meet-exact x (at xs b) v) w in z , fst (h v) y) , λ (z , y) → snd (meet-exact x (at xs b) v) (snd (h v) y , z)

        rows-right : (m : Nat) (ss : List (Split n)) (rs : List (Row ns t st)) → All-in Right-row rs → All-in Right-row (rows ns t st m ss rs)
        rows-right m []               rs h = h
        rows-right m ((ps , os) ∷ ss) rs h = by (at-most-of ns t st ps) refl
          where
          rest = rows-right m ss rs h
          by : (a : Maybe Nat) → at-most-of ns t st ps ≡ a → All-in Right-row (row-of ns t st m ps os a (rows ns t st m ss rs))
          by nothing        _ = rest
          by (just zero)    _ = rest
          by (just (suc p)) e = let x , c , l = at-most-right xs t s st s₄ ps (suc p) e in (x , c , l , ranked-fits m _ (entries-fit ps x c os)) , rest

        rows-of-right : (sizes : List Nat) → All-in Right-row (rows-of ns t st sizes)
        rows-of-right []          = tt
        rows-of-right (r ∷ sizes) = rows-right (5 - r) (choices r (names (everyone n)) []) (rows-of ns t st sizes) (rows-of-right sizes)

        largest-right : (rs : List (Row ns t st)) (rest : List (Found n)) → All-in Right-row rs → All-in Right-five rest → All-in Right-five (largest ns t st rs rest)
        largest-right []                   rest _                            q = q
        largest-right (row ps p m os ∷ rs) rest ((x , c , l , f , _) , h) q = into-in _ _ (judged-right ps p x c l (top os) f) (largest-right rs rest h q)

        all-right : (rs : List (Row ns t st)) → All-in Right-row rs → All-in Right-five (all-of-them ns t st rs)
        all-right []                   _                            = tt
        all-right (row ps p m os ∷ rs) ((x , c , l , _ , g) , h) = picks-only ns t st ps p (limit p m) (judged-right ps p x c l) m 0 [] os (all-of-them ns t st rs) tt g (all-right rs h)

      stream-right : (sizes : List Nat) → All-in Right-five (stream ns t st (rows-of ns t st sizes))
      stream-right sizes = largest-right (rows-of ns t st sizes) _ (rows-of-right sizes) (all-right (rows-of ns t st sizes) (rows-of-right sizes))

    private
      kept-in : {P : Found n → Set} (b : Nat) (fs : List (Found n)) → All-in P fs → All-in P (keep b fs) × All-in P (leave b fs)
      kept-in zero    fs       h        = tt , h
      kept-in (suc b) []       h        = tt , tt
      kept-in (suc b) (f ∷ fs) (p , ps) = let q , r = kept-in b fs ps in (p , q) , r

    entry-right : (f : Found n) → Right-five f → Right-entry (certificate f)
    entry-right f@(found (five _ _ _ _ _) _) (u , z , h , l) = members f , refl , refl , u , (z , h , l) , z , (λ v w → in-key v (h v w)) , l
      where
      one : {P : Var n → Set} (ps : List (Var n)) → All-in P ps → (a : Var n) → a ∈ ps → P a
      one {P = P} (b ∷ ps) (p , _)  a (inl e) = subst P e p
      one         (b ∷ ps) (_ , ps′) a (inr m) = one ps ps′ a m
      in-key : (v : A) → All-in (λ a → Shows (at xs a) v) (members f) → All-in (λ a → Shows (at xs a) v) (in-place (members f))
      in-key v w = each-in (in-place (members f)) λ a m → one (members f) w a (fst (in-place-has (members f) a) m)

    private
      better-entry : (fs : List (Found n)) (b : Book n) → All-in Right-five fs → All-in Right-entry b → All-in Right-entry (collect fs b)
      better-entry fs b h = collect-keeps Right-entry fs b (each-right fs h)
        where
        each-right : (fs : List (Found n)) → All-in Right-five fs → All-in (λ f → Right-entry (certificate f)) fs
        each-right []       _        = tt
        each-right (f ∷ fs) (p , ps) = entry-right f p , each-right fs ps

    -- After so many certificates, for any sizes. What is collected later may come from a ledger that knows more.
    evidence-right : (t : Ledger n) → Sound xs t → (st : Answers n) → Sound₄ xs st → (b : Nat) (sizes : List Nat) → All-in Right-entry (evidence (each number xs) t st b sizes)
    evidence-right t s st s₄ b sizes = better-entry _ [] (fst (kept-in b _ (stream-right t s st s₄ sizes))) tt

    later-right : (t : Ledger n) → Sound xs t → (st : Answers n) → Sound₄ xs st → (sizes : List Nat) (b c : Nat) (old : Book n) → All-in Right-entry old →
                  All-in Right-entry (collect (keep c (leave b (stream (each number xs) t st (rows-of (each number xs) t st sizes)))) old)
    later-right t s st s₄ sizes b c old = better-entry _ old (fst (kept-in c _ (snd (kept-in b _ (stream-right t s st s₄ sizes)))))
