{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25E, the argument for one stopped block, on trees. A paid prefix with a solution has a
-- win below it. With one unit more the prefix becomes two, and the win is below one of them. So
-- the prefixes that can win don't get fewer, and each one leads to its own wins.
module CA25E.Trees where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import Kics.Bag using (sym ; trans ; cong ; subst ; to ; from)
open import Kics.Runtime using (ID ; Tree ; ret ; fail ; choice ; Decisions ; decided ; sameID ; _≤_ ; search ; answers)
open import CA14C.Contract using (≤-or-more ; at-fuel)
open import CA14C.Program using (Keys ; Bits ; Guards ; program ; draw ; test ; when ; check ; satisfies ; map)
open import CA18D.Word using (need ; known ; shut ; shut-more ; sameID-self ; sameID-sound)
open import CA19B.Table using (follow)
open import CA19B.Told using (solved ; fixed-word ; paid)
open import CA20C.Ends
open import CA22I.Bounds using (two^ ; if-true ; some ; feasible)
open import CA23F.Interval using (all-rows ; per-row)
open import CA23F.Numbers
open import CA23F.Truth using (Same-keys ; same-need ; same-fill)
open import CA21E.Fates using () renaming (two^ to power)

private variable
  A B : Set

------------------------------------------------------------------------
-- 1. A win somewhere below, with some fuel

Winnable : Decisions → Tree A → Set
Winnable {A} δ t = Σ Nat λ g → Σ (List (ID × Bool)) λ q → Σ A λ v → (q , won v) ∈ ends g δ t

on : Bool → Tree A → Tree A → Tree A
on false l r = l
on true  l r = r

private
  to-map : (g : A → B) (xs : List A) {x : A} → x ∈ xs → g x ∈ map g xs
  to-map g (x ∷ xs) (inl e) = inl (cong g e)
  to-map g (x ∷ xs) (inr m) = inr (to-map g xs m)

  of-step : (i : ID) (b : Bool) (es : List (End A)) {q : List (ID × Bool)} {v : A} → (q , won v) ∈ map (step i b) es → Σ (List (ID × Bool)) λ q′ → (q′ , won v) ∈ es
  of-step i b ((r , _) ∷ es) (inl e) = r , inl (cong (r ,_) (cong snd e))
  of-step i b (_ ∷ es)       (inr m) = let q , k = of-step i b es m in q , inr k

  at-known : (b : Bool) (g : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → endsC (just b) g δ i l r ≡ ends g δ (on b l r)
  at-known false g δ i l r = refl
  at-known true  g δ i l r = refl

  known-ends : (b : Bool) (g : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → decided i δ ≡ just b → ends g δ (choice i l r) ≡ ends g δ (on b l r)
  known-ends b g δ i l r u = trans (cong (λ c → endsC c g δ i l r) u) (at-known b g δ i l r)

  open-ends : (g : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → decided i δ ≡ nothing → ends g δ (choice i l r) ≡ endsC nothing g δ i l r
  open-ends g δ i l r u = cong (λ c → endsC c g δ i l r) u

  below : (δ : Decisions) (i : ID) (l r : Tree A) → decided i δ ≡ nothing → (b : Bool) (g : Nat) (q : List (ID × Bool)) (v : A)
        → (q , won v) ∈ ends g ((i , b) ∷ δ) (on b l r) → ((i , b) ∷ q , won v) ∈ ends (suc g) δ (choice i l r)
  below δ i l r u false g q v m = subst ((_ , won v) ∈_) (sym (open-ends (suc g) δ i l r u)) (∈-++ˡ _ (to-map (step i false) _ m))
  below δ i l r u true  g q v m = subst ((_ , won v) ∈_) (sym (open-ends (suc g) δ i l r u)) (∈-++ʳ (map (step i false) (ends g ((i , false) ∷ δ) l)) (to-map (step i true) _ m))

win-known : (b : Bool) (δ : Decisions) (i : ID) (l r : Tree A) → decided i δ ≡ just b → Winnable δ (choice i l r) → Winnable δ (on b l r)
win-known b δ i l r u (g , q , v , m) = g , q , v , subst ((q , won v) ∈_) (known-ends b g δ i l r u) m

known-win : (b : Bool) (δ : Decisions) (i : ID) (l r : Tree A) → decided i δ ≡ just b → Winnable δ (on b l r) → Winnable δ (choice i l r)
known-win b δ i l r u (g , q , v , m) = g , q , v , subst ((q , won v) ∈_) (sym (known-ends b g δ i l r u)) m

win-open : (δ : Decisions) (i : ID) (l r : Tree A) → decided i δ ≡ nothing → Winnable δ (choice i l r) → Winnable ((i , false) ∷ δ) l ⊎ Winnable ((i , true) ∷ δ) r
win-open δ i l r u (g , q , v , m) = go g (subst ((q , won v) ∈_) (open-ends g δ i l r u) m)
  where
  go : (g : Nat) → (q , won v) ∈ endsC nothing g δ i l r → Winnable ((i , false) ∷ δ) l ⊎ Winnable ((i , true) ∷ δ) r
  go zero    (inl ())
  go zero    (inr ())
  go (suc g) m = which (∈-++⁻ (map (step i false) (ends g ((i , false) ∷ δ) l)) m)
    where
    which : _ ⊎ _ → Winnable ((i , false) ∷ δ) l ⊎ Winnable ((i , true) ∷ δ) r
    which (inl m) = let q , k = of-step i false _ m in inl (g , q , v , k)
    which (inr m) = let q , k = of-step i true  _ m in inr (g , q , v , k)

open-win : (δ : Decisions) (i : ID) (l r : Tree A) → decided i δ ≡ nothing → (b : Bool) → Winnable ((i , b) ∷ δ) (on b l r) → Winnable δ (choice i l r)
open-win δ i l r u b (g , q , v , m) = suc g , _ , v , below δ i l r u b g q v m

------------------------------------------------------------------------
-- 2. A test that is true exactly where a win is left, now and under all later decisions

Extends : Decisions → Decisions → Set
Extends δ ε = (j : ID) (b : Bool) → decided j δ ≡ just b → decided j ε ≡ just b

Tells : (Decisions → Bool) → Decisions → Tree A → Set
Tells φ δ t = (ε : Decisions) → Extends δ ε → (φ ε ≡ true → Winnable ε t) × (Winnable ε t → φ ε ≡ true)

private
  newest : (i : ID) (b : Bool) (δ : Decisions) → decided i ((i , b) ∷ δ) ≡ just b
  newest i b δ with sameID i i | sameID-self i
  ... | true | _ = refl

  not-both : {b : Bool} → _≡_ {A = Maybe Bool} nothing (just b) → ⊥
  not-both ()

  one-more : (i : ID) (b : Bool) (δ : Decisions) → decided i δ ≡ nothing → Extends δ ((i , b) ∷ δ)
  one-more i b δ u j c e with sameID j i in q
  ... | true  = ⊥-elim (not-both (trans (sym u) (trans (cong (λ k → decided k δ) (sym (sameID-sound j i q))) e)))
  ... | false = e

tells-known : (φ : Decisions → Bool) (b : Bool) (δ : Decisions) (i : ID) (l r : Tree A) → decided i δ ≡ just b → Tells φ δ (choice i l r) → Tells φ δ (on b l r)
tells-known φ b δ i l r u h ε x = let u′ = x i b u ; f , g = h ε x in (λ e → win-known b ε i l r u′ (f e)) , λ w → g (known-win b ε i l r u′ w)

tells-open : (φ : Decisions → Bool) (δ : Decisions) (i : ID) (l r : Tree A) → decided i δ ≡ nothing → Tells φ δ (choice i l r) → (b : Bool) → Tells φ ((i , b) ∷ δ) (on b l r)
tells-open φ δ i l r u h b ε x = let u′ = x i b (newest i b δ) ; f , g = h ε (λ j c e → x j c (one-more i b δ u j c e)) in
  (λ e → win-known b ε i l r u′ (f e)) , λ w → g (known-win b ε i l r u′ w)

------------------------------------------------------------------------
-- 3. Numbers read off the ends. The two of this study differ at a halted end only.

total : (Kind A → Decisions → Nat) → Decisions → List (End A) → Nat
total c δ []             = 0
total c δ ((r , k) ∷ es) = c k (follow δ r) + total c δ es

private
  total-++ : (c : Kind A → Decisions → Nat) (δ : Decisions) (es fs : List (End A)) → total c δ (es ++ fs) ≡ total c δ es + total c δ fs
  total-++ c δ []             fs = refl
  total-++ c δ ((r , k) ∷ es) fs = trans (cong (c k (follow δ r) +_) (total-++ c δ es fs)) (sym (+-assoc (c k (follow δ r)) _ _))

  total-step : (c : Kind A → Decisions → Nat) (δ : Decisions) (i : ID) (b : Bool) (es : List (End A)) → total c δ (map (step i b) es) ≡ total c ((i , b) ∷ δ) es
  total-step c δ i b []             = refl
  total-step c δ i b ((r , k) ∷ es) = cong (c k (follow ((i , b) ∷ δ) r) +_) (total-step c δ i b es)

total-sides : (c : Kind A → Decisions → Nat) (δ : Decisions) (i : ID) (es fs : List (End A))
            → total c δ (map (step i false) es ++ map (step i true) fs) ≡ total c ((i , false) ∷ δ) es + total c ((i , true) ∷ δ) fs
total-sides c δ i es fs = trans (total-++ c δ (map (step i false) es) _) (plus (total-step c δ i false es) (total-step c δ i true fs))

module _ (m : Nat) (ws : Keys m) (φ : Decisions → Bool) where

  rows-left : Decisions → Nat
  rows-left ε = two^ (need m ε ws)

  low : Nat → Kind A → Decisions → Nat
  low w (won _) ε = rows-left ε
  low w lost    ε = 0
  low w halted  ε = if-true (φ ε) w

  high : Kind A → Decisions → Nat
  high (won _) ε = rows-left ε
  high lost    ε = 0
  high halted  ε = if-true (φ ε) (rows-left ε)

  -- Every win below leaves `w` assignments.
  Each-win : Nat → Decisions → Tree A → Set
  Each-win {A} w δ t = (g : Nat) (q : List (ID × Bool)) (v : A) → (q , won v) ∈ ends g δ t → rows-left (follow δ q) ≡ w

  private
    each-known : (w : Nat) (b : Bool) (δ : Decisions) (i : ID) (l r : Tree A) → decided i δ ≡ just b → Each-win w δ (choice i l r) → Each-win w δ (on b l r)
    each-known w b δ i l r u h g q v k = h g q v (subst ((q , won v) ∈_) (sym (known-ends b g δ i l r u)) k)

    each-open : (w : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → decided i δ ≡ nothing → Each-win w δ (choice i l r) → (b : Bool) → Each-win w ((i , b) ∷ δ) (on b l r)
    each-open w δ i l r u h b g q v k = h (suc g) ((i , b) ∷ q) v (below δ i l r u b g q v k)

  -- One win below gives `w` at any fuel.
  at-least : (w : Nat) (f : Nat) (δ : Decisions) (t : Tree A) → Tells φ δ t → Each-win w δ t → Winnable δ t → w ≤ total (low w) δ (ends f δ t)
  at-least w f δ (ret v)        h e _                      = ≤-trans w (rows-left δ) (rows-left δ + 0) (≤-same (sym (e 0 [] v (inl refl)))) (≤-more (rows-left δ) 0)
  at-least w f δ fail           h e (g , q , v , inl ())
  at-least w f δ fail           h e (g , q , v , inr ())
  at-least {A} w f δ (choice i l r) h e x = go (decided i δ) refl f
    where
    go : (c : Maybe Bool) → decided i δ ≡ c → (f : Nat) → w ≤ total (low w) δ (endsC c f δ i l r)
    go (just false) u f       = at-least w f δ l (tells-known φ false δ i l r u h) (each-known w false δ i l r u e) (win-known false δ i l r u x)
    go (just true)  u f       = at-least w f δ r (tells-known φ true  δ i l r u h) (each-known w true  δ i l r u e) (win-known true  δ i l r u x)
    go nothing      u zero    = subst (λ b → w ≤ if-true b w + 0) (sym (snd (h δ λ _ _ e → e) x)) (≤-more w 0)
    go nothing      u (suc f) = subst (w ≤_) (sym (total-sides (low w) δ i (ends f _ l) _)) (which (win-open δ i l r u x))
      where
      L = total (low w) ((i , false) ∷ δ) (ends f ((i , false) ∷ δ) l)
      R = total (low w) ((i , true) ∷ δ) (ends f ((i , true) ∷ δ) r)
      which : _ → w ≤ L + R
      which (inl y) = ≤-trans w L (L + R) (at-least w f _ l (tells-open φ δ i l r u h false) (each-open w δ i l r u e false) y) (≤-more L R)
      which (inr y) = ≤-trans w R (L + R) (at-least w f _ r (tells-open φ δ i l r u h true) (each-open w δ i l r u e true) y) (subst (R ≤_) (+-comm R L) (≤-more R L))

  -- With one unit more the sum isn't less.
  grows : (w : Nat) (f : Nat) (δ : Decisions) (t : Tree A) → Tells φ δ t → Each-win w δ t → total (low w) δ (ends f δ t) ≤ total (low w) δ (ends (suc f) δ t)
  grows w f δ (ret v)            h e = ≤-refl (rows-left δ + 0)
  grows w f δ fail               h e = tt
  grows {A} w f δ (choice i l r) h e = go (decided i δ) refl f
    where
    go : (c : Maybe Bool) → decided i δ ≡ c → (f : Nat) → total (low w) δ (endsC c f δ i l r) ≤ total (low w) δ (endsC c (suc f) δ i l r)
    go (just false) u f       = grows w f δ l (tells-known φ false δ i l r u h) (each-known w false δ i l r u e)
    go (just true)  u f       = grows w f δ r (tells-known φ true  δ i l r u h) (each-known w true  δ i l r u e)
    go nothing      u zero    = by (φ δ) refl
      where
      by : (b : Bool) → φ δ ≡ b → if-true b w + 0 ≤ total (low w) δ (endsC nothing 1 δ i l r)
      by false _ = tt
      by true  s = subst (_≤ total (low w) δ (endsC nothing 1 δ i l r)) (sym (+-zero w))
        (subst (λ c → w ≤ total (low w) δ (endsC c 1 δ i l r)) u (at-least w 1 δ (choice i l r) h e (fst (h δ λ _ _ e → e) s)))
    go nothing      u (suc f) = subst (_≤ total (low w) δ (endsC nothing (suc (suc f)) δ i l r)) (sym (total-sides (low w) δ i (ends f _ l) _))
      (subst (total (low w) ((i , false) ∷ δ) (ends f _ l) + total (low w) ((i , true) ∷ δ) (ends f _ r) ≤_) (sym (total-sides (low w) δ i (ends (suc f) _ l) _))
        (≤-plus (total (low w) ((i , false) ∷ δ) (ends f _ l)) (total (low w) ((i , false) ∷ δ) (ends (suc f) _ l)) (total (low w) ((i , true) ∷ δ) (ends f _ r)) (total (low w) ((i , true) ∷ δ) (ends (suc f) _ r))
          (grows w f _ l (tells-open φ δ i l r u h false) (each-open w δ i l r u e false)) (grows w f _ r (tells-open φ δ i l r u h true) (each-open w δ i l r u e true))))

  -- Without a win below, the upper number is 0.
  none-left : (f : Nat) (δ : Decisions) (t : Tree A) → Tells φ δ t → (Winnable δ t → ⊥) → total high δ (ends f δ t) ≡ 0
  none-left f δ (ret v)            h no = ⊥-elim (no (0 , [] , v , inl refl))
  none-left f δ fail               h no = refl
  none-left {A} f δ (choice i l r) h no = go (decided i δ) refl f
    where
    go : (c : Maybe Bool) → decided i δ ≡ c → (f : Nat) → total high δ (endsC c f δ i l r) ≡ 0
    go (just false) u f       = none-left f δ l (tells-known φ false δ i l r u h) (λ x → no (known-win false δ i l r u x))
    go (just true)  u f       = none-left f δ r (tells-known φ true  δ i l r u h) (λ x → no (known-win true δ i l r u x))
    go nothing      u zero    = by (φ δ) refl
      where
      by : (b : Bool) → φ δ ≡ b → if-true b (rows-left δ) + 0 ≡ 0
      by false _ = refl
      by true  s = ⊥-elim (no (fst (h δ λ _ _ e → e) s))
    go nothing      u (suc f) = trans (total-sides high δ i (ends f _ l) _) (plus
      (none-left f _ l (tells-open φ δ i l r u h false) (λ x → no (open-win δ i l r u false x))) (none-left f _ r (tells-open φ δ i l r u h true) (λ x → no (open-win δ i l r u true x))))

------------------------------------------------------------------------
-- 4. CA22I's question to the solver is such a test for a block.

private
  some-won : (es : List (End A)) {v : A} → Successful es v → Σ (List (ID × Bool)) λ q → (q , won v) ∈ es
  some-won es ((q , won _)  , m , refl) = q , m
  some-won es ((q , lost)   , m , ())
  some-won es ((q , halted) , m , ())

module _ (n : Nat) (ks : Keys n) (gs : Guards n) (g : Bits n → A) where

  asked-right : (ε : Decisions) → (feasible n ks gs ε ≡ true → Winnable ε (program n ks gs g)) × (Winnable ε (program n ks gs g) → feasible n ks gs ε ≡ true)
  asked-right ε = (λ e → wins (solved n ε ks gs) refl e) , λ { (f , q , v , m) → back f v (from (occurrences f ε (program n ks gs g)) ((q , won v) , m , refl)) }
    where
    N = need n ε ks
    full : (n : Nat) (xs : List A) → answers (paid n n xs) ≡ xs
    full n xs = go (≤-or-more n n)
      where
      never : (n : Nat) → suc n ≤ n → ⊥
      never (suc n) p = never n p
      go : (c : (n ≤ n) ⊎ (suc n ≤ n)) → answers (at-fuel {n = n} {n} c xs) ≡ xs
      go (inl _) = refl
      go (inr p) = ⊥-elim (never n p)
    wins : (xs : List (Bits n)) → solved n ε ks gs ≡ xs → some xs ≡ true → Winnable ε (program n ks gs g)
    wins []       e ()
    wins (ρ ∷ xs) e _ = let q , m = some-won (ends N ε (program n ks gs g)) (to (occurrences N ε (program n ks gs g)) (subst (g ρ ∈_) (sym all) (inl refl))) in N , q , g ρ , m
      where
      all : answers (search N ε (program n ks gs g)) ≡ map g (ρ ∷ xs)
      all = trans (cong answers (fixed-word n N ε ks gs g)) (trans (full N _) (cong (map g) e))
    back : (f : Nat) (v : A) → v ∈ answers (search f ε (program n ks gs g)) → feasible n ks gs ε ≡ true
    back f v m = go (≤-or-more N f) (solved n ε ks gs) (subst (v ∈_) (cong answers (fixed-word n f ε ks gs g)) m)
      where
      go : (c : (N ≤ f) ⊎ (suc f ≤ N)) (xs : List (Bits n)) → v ∈ answers (at-fuel {n = N} {f} c (map g xs)) → some xs ≡ true
      go (inl _) []       ()
      go (inl _) (_ ∷ _)  _ = refl
      go (inr _) xs       ()

------------------------------------------------------------------------
-- 5. Each win of a block leaves CA23F's number of assignments.

same-power : (k : Nat) → two^ k ≡ power k
same-power zero    = refl
same-power (suc k) = cong (_* 2) (same-power k)

module _ (m : Nat) (ws : Keys m) (φ : Decisions → Bool) where

  private
    E : Nat → Decisions → Tree A → Set
    E = Each-win m ws φ

    other-bit : (i : ID) (b c : Bool) (δ : Decisions) → Same-keys ((i , b) ∷ δ) ((i , c) ∷ δ)
    other-bit i b c δ j = trans (shut-more i b δ j) (sym (shut-more i c δ j))

    decided-before : (i : ID) (b : Bool) (δ : Decisions) → shut δ i ≡ true → Same-keys δ ((i , b) ∷ δ)
    decided-before i b δ e j = trans (go (sameID j i) refl) (sym (shut-more i b δ j))
      where
      go : (s : Bool) → sameID j i ≡ s → shut δ j ≡ (s || shut δ j)
      go true  q = subst (λ k → shut δ k ≡ true) (sym (sameID-sound j i q)) e
      go false q = refl

    tested : (w : Nat) (n : Nat) (gs : Guards n) (ρ : Bits n) (v : A) (δ : Decisions) → rows-left m ws φ δ ≡ w → E w δ (test n gs ρ (ret v))
    tested w n []       ρ v δ e g q v′ (inl x) = trans (cong (λ q → rows-left m ws φ (follow δ q)) (sym (cong fst x))) e
    tested w n []       ρ v δ e g q v′ (inr ())
    tested w n (a ∷ gs) ρ v δ e = go (check n ρ a)
      where
      go : (b : Bool) → E w δ (when b (test n gs ρ (ret v)))
      go true  = tested w n gs ρ v δ e
      go false g q v′ (inl ())
      go false g q v′ (inr ())

    drawn : (w : Nat) (n : Nat) (δ : Decisions) (ks : Keys n) (k : Bits n → Tree A) → ((δ : Decisions) (ρ : Bits n) → rows-left m ws φ δ ≡ w → E w δ (k ρ))
          → per-row m ws n δ ks ≡ w → E w δ (draw n ks k)
    drawn w zero    δ _        k leaf e = leaf δ tt (trans (same-power (need m δ ws)) e)
    drawn {A = A} w (suc n) δ (i , is) k leaf e g q v = go (decided i δ) refl g q
      where
      K : Bool → Tree A
      K b = draw n is λ ρ → k (b , ρ)
      same-side : (b : Bool) → decided i δ ≡ just b → E w δ (K b)
      same-side b u = drawn w n δ is _ (λ δ ρ → leaf δ (b , ρ)) (trans (same-fill m ws n δ _ (decided-before i false δ (cong known u)) is) e)
      new-side : (b : Bool) → E w ((i , b) ∷ δ) (K b)
      new-side b = drawn w n ((i , b) ∷ δ) is _ (λ δ ρ → leaf δ (b , ρ)) (trans (same-fill m ws n _ _ (other-bit i b false δ) is) e)
      go : (c : Maybe Bool) → decided i δ ≡ c → (g : Nat) (q : List (ID × Bool)) → (q , won v) ∈ endsC c g δ i (K false) (K true) → rows-left m ws φ (follow δ q) ≡ w
      go (just false) u g       q x = same-side false u g q v x
      go (just true)  u g       q x = same-side true u g q v x
      go nothing      u zero    q (inl ())
      go nothing      u zero    q (inr ())
      go nothing      u (suc g) q x = which (∈-++⁻ (map (step i false) (ends g _ (K false))) x)
        where
        back : (b : Bool) (es : List (End A)) → (q , won v) ∈ map (step i b) es → Σ (List (ID × Bool)) λ q′ → ((q′ , won v) ∈ es) × (q ≡ (i , b) ∷ q′)
        back b [] ()
        back b ((r , _) ∷ es) (inl e) = r , inl (cong (r ,_) (cong snd e)) , sym (cong fst e)
        back b (_ ∷ es)       (inr m) = let q′ , k , s = back b es m in q′ , inr k , s
        one-side : (b : Bool) → (q , won v) ∈ map (step i b) (ends g ((i , b) ∷ δ) (K b)) → rows-left m ws φ (follow δ q) ≡ w
        one-side b y = let q′ , k , s = back b _ y in trans (cong (λ q → rows-left m ws φ (follow δ q)) s) (new-side b g q′ v k)
        which : _ ⊎ _ → rows-left m ws φ (follow δ q) ≡ w
        which (inl y) = one-side false y
        which (inr y) = one-side true y

  block-wins-weigh : (n : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) (g : Bits n → A) → E (per-row m ws n δ ks) δ (program n ks gs g)
  block-wins-weigh n δ ks gs g = drawn (per-row m ws n δ ks) n δ ks _ (λ δ ρ e → tested _ n gs ρ (g ρ) δ e) refl
