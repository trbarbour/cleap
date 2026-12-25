{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15E, the status. A refuted subtree has no answers, but the reference may still
-- be cut in it. Here is when it can't be, for a tree that reads only the unknowns of the
-- context: when the fuel is at least the number of unknowns that are still open. With
-- that test, and the reference itself where it fails, the whole outcome is the same.
module CA15E.Settled where

open import Kics.Base
open import Kics.Bag hiding (yes; no)
open import Kics.Runtime hiding (run)
open import CA13H.Language
open import CA15E.Assignments
open import CA15E.Prune
open import CA15E.Sound

------------------------------------------------------------------------
-- Every choice that opens an unknown leaves fewer open

private
  ≤-trans : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
  ≤-trans zero    b       c       p q = tt
  ≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q

  at-most-means : (a b : Nat) → at-most a b ≡ true → a ≤ b
  at-most-means zero    b       e = tt
  at-most-means (suc a) (suc b) e = at-most-means a b e
  at-most-means (suc a) zero    ()

  settled-or : (c d : Maybe Bool) (a b : Nat) → ((x : Bool) → c ≡ just x → d ≡ just x) → a ≤ b → if-open d a ≤ if-open c b
  settled-or nothing  nothing  a b h p = p
  settled-or nothing  (just _) a b h p = ≤-suc a b p
  settled-or (just x) d        a b h p = subst (λ d → if-open d a ≤ b) (sym (h x refl)) p

  no-more : (n : Nat) (key : Var n → ID) (i : ID) (b : Bool) (δ : Decisions) → decided i δ ≡ nothing → opens n key ((i , b) ∷ δ) ≤ opens n key δ
  no-more zero    key i b δ o = tt
  no-more (suc n) key i b δ o = settled-or (decided j δ) (decided j ((i , b) ∷ δ)) _ _ (kept i b δ o j) (no-more n (λ x → key (inr x)) i b δ o)
    where j = key (inl tt)

fewer : (n : Nat) (key : Var n → ID) (x : Var n) (b : Bool) (δ : Decisions) → decided (key x) δ ≡ nothing
      → suc (opens n key ((key x , b) ∷ δ)) ≤ opens n key δ
fewer (suc n) key (inl tt) b δ o = subst₂ (λ c d → suc (if-open d (opens n older ((key (inl tt) , b) ∷ δ))) ≤ if-open c (opens n older δ)) (sym o) (sym (newest-decided (key (inl tt)) b δ))
  (no-more n older (key (inl tt)) b δ o)
  where
  older : Var n → ID
  older x = key (inr x)
  subst₂ : {B C : Set} (P : B → C → Set) {x x′ : B} {y y′ : C} → x ≡ x′ → y ≡ y′ → P x y → P x′ y′
  subst₂ P refl refl p = p
fewer (suc n) key (inr x) b δ o = step (decided j δ) (decided j ((key (inr x) , b) ∷ δ)) (kept (key (inr x)) b δ o j)
  (fewer n (λ x → key (inr x)) x b δ o)
  where
  j = key (inl tt)
  step : (c d : Maybe Bool) {a a′ : Nat} → ((x : Bool) → c ≡ just x → d ≡ just x) → suc a ≤ a′ → suc (if-open d a) ≤ if-open c a′
  step nothing  nothing  h p = p
  step nothing  (just _) {a} {a′} h p = ≤-suc (suc a) a′ p
  step (just y) d        {a} {a′} h p = subst (λ d → suc (if-open d a) ≤ a′) (sym (h y refl)) p

module _ {A : Set} (n : Nat) (key : Var n → ID) where

  enough  : (m : Nat) (δ : Decisions) (h : Hinted n A) → Closed n key h → opens n key δ ≤ m → Exhausted (status (search m δ (erase h)))
  enoughC : (c : Maybe Bool) (m : Nat) (δ : Decisions) (i : ID) (l r : Hinted n A) → decided i δ ≡ c → Closed n key (choice i l r) → opens n key δ ≤ m
          → Exhausted (status (searchC c m δ i (erase l) (erase r)))
  enough m δ (ret _)        c p = tt
  enough m δ (choice i l r) c p = enoughC (decided i δ) m δ i l r refl c p
  enough m δ fail           c p = tt
  enough m δ (under _ h)    c p = enough m δ h c p
  enoughC (just false) m δ i l r o (_ , cl , cr) p = enough m δ l cl p
  enoughC (just true)  m δ i l r o (_ , cl , cr) p = enough m δ r cr p
  enoughC nothing m δ i l r o ((x , refl) , cl , cr) p = opened m λ b → ≤-trans (suc (opens n key ((i , b) ∷ δ))) (opens n key δ) m (fewer n key x b δ o) p
    where
    two : (p q : Status) → Exhausted p → Exhausted q → Exhausted (both p q)
    two exhausted exhausted _ _ = tt
    opened : (m : Nat) → ((b : Bool) → suc (opens n key ((i , b) ∷ δ)) ≤ m) → Exhausted (status (searchC nothing m δ i (erase l) (erase r)))
    opened zero    h = ⊥-elim (h false)
    opened (suc m) h = two _ _ (enough m _ l cl (h false)) (enough m _ r cr (h true))

  ----------------------------------------------------------------------
  -- The report settled

  module _ (k : Nat) where

    private
      is-exhausted : (p : Status) → Exhausted p → exhausted ≡ p
      is-exhausted exhausted _ = refl

      one-right : (a : Bool) (u : Skip n A) → (a ≡ true → exhausted ≡ status (reference u)) → settle-one n key k a u ≡ status (reference u)
      one-right true  u h = h refl
      one-right false u h = refl

    ample-right : (u : Skip n A) → Closed n key (subtree u) → ample n key k u ≡ true → exhausted ≡ status (reference u)
    ample-right u c e = is-exhausted _ (enough (fuel u) (decisions u) (subtree u) c (at-most-means (opens n key (decisions u)) (fuel u) e))

    settle-right : (us : List (Skip n A)) → Each (λ u → Closed n key (subtree u)) us → settle n key k us ≡ owing us
    settle-right []       _       = refl
    settle-right (u ∷ us) (c , d) = trans (cong (λ s → both s (settle n key k us)) (one-right (ample n key k u) u (ample-right u c)))
                                          (cong (both (status (reference u))) (settle-right us d))

    -- What is skipped is a part of the tree.
    skips-closed  : (m : Nat) (δ : Decisions) (s : Known n) (h : Hinted n A) → Closed n key h → Each (λ u → Closed n key (subtree u)) (skipped (prune n key k m δ s h))
    skips-closedC : (c : Maybe Bool) (m : Nat) (δ : Decisions) (s : Known n) (i : ID) (l r : Hinted n A) → Closed n key l → Closed n key r
                  → Each (λ u → Closed n key (subtree u)) (skipped (pruneC n key k c m δ s i l r))
    skips-closedE : (c : Checked n) (m : Nat) (δ : Decisions) (h : Hinted n A) → Closed n key h → Each (λ u → Closed n key (subtree u)) (skipped (enterC n key k c m δ h))
    skips-closed m δ s (ret _)        c = tt
    skips-closed m δ s (choice i l r) (_ , cl , cr) = skips-closedC (decided i δ) m δ s i l r cl cr
    skips-closed m δ s fail           c = tt
    skips-closed m δ s (under cs h)   c = skips-closedE (check n k s cs) m δ h c
    skips-closedC (just false) m       δ s i l r cl cr = skips-closed m δ s l cl
    skips-closedC (just true)  m       δ s i l r cl cr = skips-closed m δ s r cr
    skips-closedC nothing      zero    δ s i l r cl cr = tt
    skips-closedC nothing      (suc m) δ s i l r cl cr = each-++ (skipped (enter n key k m _ s (told n key k {A} i false) l))
      (skips-closedE (check n k s (told n key k {A} i false)) m _ l cl) (skips-closedE (check n k s (told n key k {A} i true)) m _ r cr)
    skips-closedE refuted     m δ h c = c , tt
    skips-closedE (open-as s) m δ h c = skips-closed m δ s h c

    module _ (m : Nat) (h : Hinted n A) (j : Justified n key h) (c : Closed n key h) where

      private
        R = begin n key k m h
        S = begin-same n key k m h j

      status-settled : both (walked R) (settle n key k (skipped R)) ≡ status (search m [] (erase h))
      status-settled = trans (cong (both (walked R)) (settle-right (skipped R) (skips-closed m [] (nothing-known n) h c))) (Same.status-same S)

      -- The whole outcome, at every fuel and every budget
      same-outcome : finish n key k R ≡ search m [] (erase h)
      same-outcome = pair (Same.answers-same S) status-settled
        where
        pair : {xs ys : List A} {p q : Status} → xs ≡ ys → p ≡ q → outcome xs p ≡ outcome ys q
        pair refl refl = refl

      Right : Told → Set
      Right (it-is s) = s ≡ status (search m [] (erase h))
      Right not-known = ⊤

      -- What is said of the status without more search is right.
      status-right : Right (status-known n key k R)
      status-right = by (walked R) (all-ample n key k (skipped R)) status-settled (λ e → all-exhausted (skipped R) e)
        where
        all-exhausted : (us : List (Skip n A)) → all-ample n key k us ≡ true → exhausted ≡ settle n key k us
        all-exhausted []       e = refl
        all-exhausted (u ∷ us) e = go (ample n key k u) e
          where
          go : (a : Bool) → (a && all-ample n key k us) ≡ true → exhausted ≡ both (settle-one n key k a u) (settle n key k us)
          go true  e = all-exhausted us e
          go false ()
        by : (w : Status) (a : Bool) → both w (settle n key k (skipped R)) ≡ status (search m [] (erase h))
           → (a ≡ true → exhausted ≡ settle n key k (skipped R)) → Right (tells w a)
        by cut       a     e f = e
        by exhausted true  e f = trans (f refl) e
        by exhausted false e f = tt
