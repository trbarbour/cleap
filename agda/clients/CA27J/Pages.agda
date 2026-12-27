{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27J, the least budget that tells two searches apart, by pages from their beginning.
-- For q ≥ 2 the caller asks each search for its pages for 2, 3, ..., q transitions, so q - 1
-- pages. The page for 0 shows nothing, and the page for 2 says all that the one for 1 does:
-- a search that is over after two transitions was over after one.
module CA27J.Pages where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst; Dec; yes; no; Discrete)
open import Kics.Runtime
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (Keeping; by-rounds-in)
open import CA23C.Trace hiding (told)
open import CA24C.Observed using (notes)
open import CA25K.Probing
open import CA25K.Reading
open import CA25K.Right
open import CA27J.Held
open import CA27J.Words using (note)

private variable
  A : Set

module _ (d : Discrete A) where

  -- The pages for 2 differ. Was one search over by then?
  at-two : Status → Status → Maybe Nat
  at-two cut cut = just 2
  at-two _   _   = just 1

  by-fresh : (q : Nat) → Caller (Shown A) (Maybe Nat)
  fresh-if : (q : Nat) (v w : Shown A) {P : Set} → Dec P → Caller (Shown A) (Maybe Nat)
  by-fresh zero          = done nothing
  by-fresh (suc zero)    = probe-both (1 answers-within 1) λ v w → last (shown-same d v w)
    where
    last : {P : Set} → Dec P → Caller (Shown A) (Maybe Nat)
    last (yes _) = done nothing
    last (no _)  = done (just 1)
  by-fresh (suc (suc q)) = probe-both (2 answers-within 2) λ v w → fresh-if q v w (shown-same d v w)
  fresh-if q v w (yes _) = pages d q 3
  fresh-if q v w (no _)  = done (at-two (snd v) (snd w))

  -- At most q - 1 pages of each search, for q ≥ 2.
  fresh-few : (q : Nat) (see : Views (Shown A)) → length (asked see (by-fresh (suc (suc q)))) ≤ suc q + suc q
  fresh-few q see = by (shown-same d (see one _) (see other _))
    where
    +-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
    +-suc zero    n = refl
    +-suc (suc m) n = cong suc (+-suc m n)
    from-b : (n b : Nat) → length (asked see (pages d n b)) ≤ n + n
    from-b zero    b = tt
    from-b (suc n) b with shown-same d (see one (b answers-within b)) (see other (b answers-within b))
    ... | no _  = subst (1 ≤_) (sym (+-suc n n)) tt
    ... | yes _ = subst (suc (length (asked see (pages d n (suc b)))) ≤_) (sym (+-suc n n)) (from-b n (suc b))
    by : {P : Set} (e : Dec P) → suc (suc (length (asked see (fresh-if q (see one _) (see other _) e)))) ≤ suc q + suc q
    by (no _)  = subst (1 ≤_) (sym (+-suc q q)) tt
    by (yes _) = subst (suc (length (asked see (pages d q 3))) ≤_) (sym (+-suc q q)) (from-b q 3)

  module _ (h h′ : Keeping) (first first′ : Nat) (t t′ : Tree A) where

    private
      x = by-rounds-in h first t
      y = by-rounds-in h′ first′ t′
      see = views h h′ x y

      n₁ n₂ : Nat → Trace A
      n₁ q = notes h q x
      n₂ q = notes h′ q y

      page₁ : (q b : Nat) → b ≤ q → see one (b answers-within b) ≡ page-in b b (n₁ q)
      page₁ q b l = look-is h q b b x l
      page₂ : (q b : Nat) → b ≤ q → see other (b answers-within b) ≡ page-in b b (n₂ q)
      page₂ q b l = look-is h′ q b b y l

      truth-at : (q : Nat) → Truth d (n₁ q) (n₂ q) (apart d (n₁ q) (n₂ q))
      truth-at q = truth d q (n₁ q) (n₂ q) (notes-fit h q x) (notes-fit h′ q y)

      going≢ended : going ≡ ended {A} → ⊥
      going≢ended ()

      one-more-goes : (z : Nat → Trace A) → Begins z → (q : Nat) → shows (z (suc q)) ≡ cut
      one-more-goes z (leaf nothing e)  q = cong shows (e q)
      one-more-goes z (leaf (just v) e) q = cong shows (e q)
      one-more-goes z (goes _ _ e)      q = cong shows (e q)

      -- The status after two transitions, for a search that isn't over after one.
      Goes-on : Trace A → Set
      Goes-on t = Σ (Trace A) λ u → (t ≡ silent u) × ((shows u ≡ cut) × (snd (page-in 2 2 t) ≡ cut))

      Leaf : Trace A → Set
      Leaf t = Σ (Maybe A) λ l → t ≡ note l ended

      which : (z : Nat → Trace A) → Begins z → (q : Nat) → Leaf (z (suc (suc q))) ⊎ Goes-on (z (suc (suc q)))
      which z (leaf l e)   q = inl (l , e (suc q))
      which z (goes y t e) q with two-last y t q
      ... | l , (s , (o , r)) = inr (_ , (e (suc q) , (trans (cong shows r) (note-cut l) , trans (cong (λ t → snd (page-in 2 2 t)) (trans (e (suc q)) (cong silent r))) (after l))))
        where
        note-cut : (l : Maybe A) {t : Trace A} → shows (note l t) ≡ cut
        note-cut nothing  = refl
        note-cut (just _) = refl
        still : (q : Nat) → shows (trace q s) ≡ cut
        still q with trace q s | alive-shows s q o
        ... | _ | c = c
        after : (l : Maybe A) → snd (page-in 2 2 (silent (note l (trace q s)))) ≡ cut
        after nothing  = still q
        after (just _) = still q

      one≢two : exhausted ≡ cut → ⊥
      one≢two ()

      over-other : (a : Status) → at-two a exhausted ≡ just 1
      over-other exhausted = refl
      over-other cut       = refl

      -- A leaf has the same page for 1 and for 2, and is over in it.
      leaf-page : (l : Maybe A) → (snd (page-in 2 2 (note l ended)) ≡ exhausted) × (page-in 1 1 (note l ended) ≡ page-in 2 2 (note l ended))
      leaf-page nothing  = refl , refl
      leaf-page (just _) = refl , refl

      -- What the pages for 2 say of two such notes: both go on after a transition, and then the
      -- pages for 1 are the same; or one is over, and then the pages for 2 say what those for 1 do.
      Both-go One-over : Trace A → Trace A → Set
      Both-go t u  = (at-two (snd (page-in 2 2 t)) (snd (page-in 2 2 u)) ≡ just 2) × (page-in 1 1 t ≡ page-in 1 1 u)
      One-over t u = (at-two (snd (page-in 2 2 t)) (snd (page-in 2 2 u)) ≡ just 1)
                   × ((page-in 1 1 t ≡ page-in 1 1 u → page-in 2 2 t ≡ page-in 2 2 u) × (page-in 2 2 t ≡ page-in 2 2 u → page-in 1 1 t ≡ page-in 1 1 u))

      first-page : {t : Trace A} → Goes-on t → page-in 1 1 t ≡ ([] , cut)
      first-page (_ , (refl , (c , _))) = cong ([] ,_) c

      compared : {t u : Trace A} → Leaf t ⊎ Goes-on t → Leaf u ⊎ Goes-on u → Both-go t u ⊎ One-over t u
      compared (inl (l , refl)) (inl (k , refl)) = inr
        ( trans (cong (λ s → at-two s _) (fst (leaf-page l))) refl
        , ((λ e → trans (sym (snd (leaf-page l))) (trans e (snd (leaf-page k)))) , λ e → trans (snd (leaf-page l)) (trans e (sym (snd (leaf-page k))))))
      compared (inl (l , refl)) (inr g@(_ , (_ , (_ , c)))) = inr
        ( trans (cong (λ s → at-two s _) (fst (leaf-page l))) refl
        , ((λ e → ⊥-elim (one≢two (trans (sym (trans (cong snd (snd (leaf-page l))) (fst (leaf-page l)))) (cong snd (trans e (first-page g))))))
        ,  λ e → ⊥-elim (one≢two (trans (sym (fst (leaf-page l))) (trans (cong snd e) c)))))
      compared (inr g@(_ , (_ , (_ , c)))) (inl (l , refl)) = inr
        ( trans (cong (at-two _) (fst (leaf-page l))) (over-other _)
        , ((λ e → ⊥-elim (one≢two (trans (sym (trans (cong snd (snd (leaf-page l))) (fst (leaf-page l)))) (cong snd (trans (sym e) (first-page g))))))
        ,  λ e → ⊥-elim (one≢two (trans (sym (fst (leaf-page l))) (trans (cong snd (sym e)) c)))))
      compared (inr g@(_ , (_ , (_ , c)))) (inr g′@(_ , (_ , (_ , c′)))) = inl
        (trans (cong (λ s → at-two s _) c) (cong (at-two cut) c′) , trans (first-page g) (sym (first-page g′)))

      at-first : {t : Trace A} → Leaf t ⊎ Goes-on t → shows t ≡ cut
      at-first (inl (nothing , refl)) = refl
      at-first (inl (just _ , refl))  = refl
      at-first (inr (_ , (refl , _))) = refl

      not-0 : {t u : Trace A} → Place d A t u 0 → shows t ≡ shows u → ⊥
      not-0 p = by p refl
        where
        by : {t u : Trace A} {j : Nat} → Place d A t u j → j ≡ 0 → shows t ≡ shows u → ⊥
        by (status-now n)  _ = n
        by (values _)      ()
        by only-one        ()
        by only-other      ()
        by (both-silent _) ()
        by (both-yield _)  ()

      module _ {t u : Trace A} (a : Leaf t ⊎ Goes-on t) (b : Leaf u ⊎ Goes-on u) where

        differs : {j : Nat} → Place d A t u j → (page-in 2 2 t ≡ page-in 2 2 u → ⊥) → at-two (snd (page-in 2 2 t)) (snd (page-in 2 2 u)) ≡ just j
        differs {zero}              p ne = ⊥-elim (not-0 p (trans (at-first a) (sym (at-first b))))
        differs {suc (suc (suc j))} p ne = ⊥-elim (ne (before d p 2 2 tt))
        differs {suc zero}          p ne with compared a b
        ... | inl (_ , same)    = ⊥-elim (at-it d p 1 tt same)
        ... | inr (e , _)       = e
        differs {suc (suc zero)}    p ne with compared a b
        ... | inl (e , _)       = e
        ... | inr (_ , (f , _)) = ⊥-elim (ne (f (before d p 1 1 tt)))

        -- Equal pages for 2 leave no difference before 3.
        same-first : page-in 2 2 t ≡ page-in 2 2 u → page-in 1 1 t ≡ page-in 1 1 u
        same-first e with compared a b
        ... | inl (_ , same)    = same
        ... | inr (_ , (_ , g)) = g e

        agrees : {j : Nat} → Place d A t u j → page-in 2 2 t ≡ page-in 2 2 u → 3 ≤ j
        agrees {zero}              p e = ⊥-elim (not-0 p (trans (at-first a) (sym (at-first b))))
        agrees {suc zero}          p e = ⊥-elim (at-it d p 1 tt (same-first e))
        agrees {suc (suc zero)}    p e = ⊥-elim (at-it d p 2 tt e)
        agrees {suc (suc (suc j))} p e = tt

    -- The caller finds just what `apart` reads from the notes: CA24C's least budget.
    fresh-find : (q : Nat) → result see (by-fresh q) ≡ apart d (n₁ q) (n₂ q)
    fresh-find zero = sym (none (truth-at 0))
      where
      none : {m : Maybe Nat} → Truth d (n₁ 0) (n₂ 0) m → m ≡ nothing
      none (same-notes _)      = refl
      none (place-at zero p)   = ⊥-elim (not-0 p (trans (cong shows (starts-going h first t)) (sym (cong shows (starts-going h′ first′ t′)))))
      none (place-at (suc j) p) = ⊥-elim (place-within d 0 (notes-fit h 0 x) (notes-fit h′ 0 y) p)
    fresh-find (suc zero) = by (truth-at 1)
      where
      cuts : shows (n₁ 1) ≡ shows (n₂ 1)
      cuts = trans (one-more-goes n₁ (begins h first t) 0) (sym (one-more-goes n₂ (begins h′ first′ t′) 0))
      at-one : {j : Nat} → Place d A (n₁ 1) (n₂ 1) j → j ≤ 1 → j ≡ 1
      at-one {zero}        p              l = ⊥-elim (not-0 p cuts)
      at-one {suc zero}    p              l = refl
      at-one {suc (suc _)} p              ()
      by : {m : Maybe Nat} → Truth d (n₁ 1) (n₂ 1) m → result see (by-fresh 1) ≡ m
      by T with shown-same d (see one (1 answers-within 1)) (see other (1 answers-within 1))
      by (same-notes r)   | yes _ = refl
      by (same-notes r)   | no ne = ⊥-elim (ne (trans (page₁ 1 1 tt) (trans (cong (page-in 1 1) r) (sym (page₂ 1 1 tt)))))
      by (place-at j p)   | no _  = cong just (sym (at-one p (place-within d 1 (notes-fit h 1 x) (notes-fit h′ 1 y) p)))
      by (place-at j p)   | yes e = ⊥-elim (at-it d (subst (Place d A _ _) (at-one p (place-within d 1 (notes-fit h 1 x) (notes-fit h′ 1 y) p)) p) 1 tt (trans (sym (page₁ 1 1 tt)) (trans e (page₂ 1 1 tt))))
    fresh-find (suc (suc q)) = by (truth-at n)
      where
      n = suc (suc q)
      a = which n₁ (begins h first t) q
      b = which n₂ (begins h′ first′ t′) q
      l₂ = page₁ n 2 tt
      r₂ = page₂ n 2 tt
      count : q + 3 ≡ suc n
      count = trans (+-suc q 2) (cong suc (trans (+-suc q 1) (cong suc (trans (+-suc q 0) (cong suc (+0 q))))))
        where
        +-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
        +-suc zero    n = refl
        +-suc (suc m) n = cong suc (+-suc m n)
        +0 : (m : Nat) → m + 0 ≡ m
        +0 zero    = refl
        +0 (suc m) = cong suc (+0 m)
      go = pages-go d n (n₁ n) (n₂ n) (notes-fit h n x) (notes-fit h′ n y) see (page₁ n) (page₂ n) q 3 count
      by : {m : Maybe Nat} → Truth d (n₁ n) (n₂ n) m → result see (by-fresh n) ≡ m
      by T with shown-same d (see one (2 answers-within 2)) (see other (2 answers-within 2))
      by (same-notes r) | yes _ = go (same-notes r) λ _ ()
      by (same-notes r) | no ne = ⊥-elim (ne (trans l₂ (trans (cong (page-in 2 2) r) (sym r₂))))
      by (place-at j p) | yes e = go (place-at j p) λ i s → subst (3 ≤_) (is-just s) (agrees a b p (trans (sym l₂) (trans e r₂)))
        where
        is-just : {i j : Nat} → just i ≡ just j → i ≡ j
        is-just {i} e = cong (λ { nothing → i ; (just k) → k }) e
      by (place-at j p) | no ne = trans (cong (λ s → at-two (snd (fst s)) (snd (snd s))) (pair l₂ r₂)) (differs a b p λ e → ne (trans l₂ (trans e (sym r₂))))
        where
        pair : {B C : Set} {b b′ : B} {c c′ : C} → b ≡ b′ → c ≡ c′ → (b , c) ≡ (b′ , c′)
        pair refl refl = refl

    -- Equal pages for 2 have equal pages for 1 before them. So 1 is never the only budget.
    two-then-one : see one (2 answers-within 2) ≡ see other (2 answers-within 2) → see one (1 answers-within 1) ≡ see other (1 answers-within 1)
    two-then-one e = trans (page₁ 2 1 tt) (trans (same-first (which n₁ (begins h first t) 0) (which n₂ (begins h′ first′ t′) 0) (trans (sym (page₁ 2 2 tt)) (trans e (page₂ 2 2 tt)))) (sym (page₂ 2 1 tt)))
