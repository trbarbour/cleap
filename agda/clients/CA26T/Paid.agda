{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26T: the prefixes that f units pay for. They are the ends of the bounded search, they
-- all decide the same keys, and the solutions under them, one after the other, are the solutions
-- of the block in its own order. The last holds for any test of a row, also for one that isn't a
-- conjunction of guards.
module CA26T.Paid where

open import Kics.Base
open import Kics.Bag using (to ; from ; sym ; trans ; cong ; subst ; each)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Paths using (Fits ; FitsC ; same-bit≅ ; and≅)
open import CA15A.Solve using (in-order)
open import CA18D.Order using (select-cong)
open import CA18D.Paths using (fits→ ; fits← ; consistent≅)
open import CA18D.Word hiding (known)
import CA18D.Word as W
open import CA19B.Told using (told ; told-right ; satisfies-++ ; solved)
open import CA19B.Table using (follow)
open import CA20C.Ends using (End ; Kind ; won ; lost ; halted ; step ; ends ; endsC)
open import CA26T.Prefixes

private variable
  A B C : Set

private
  two : (f : A → B → C) {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
  two f refl refl = refl

  ++-[] : (xs : List A) → xs ++ [] ≡ xs
  ++-[] []       = refl
  ++-[] (x ∷ xs) = cong (x ∷_) (++-[] xs)

  ++-assoc : (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-assoc []       ys zs = refl
  ++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

  each-++ : (xs ys : List A) (h : A → List B) → each (xs ++ ys) h ≡ each xs h ++ each ys h
  each-++ []       ys h = refl
  each-++ (x ∷ xs) ys h = trans (cong (h x ++_) (each-++ xs ys h)) (sym (++-assoc (h x) (each xs h) (each ys h)))

  map-++ : (g : A → B) (xs ys : List A) → map g (xs ++ ys) ≡ map g xs ++ map g ys
  map-++ g []       ys = refl
  map-++ g (x ∷ xs) ys = cong (g x ∷_) (map-++ g xs ys)

  map-map : (g : B → C) (h : A → B) (xs : List A) → map g (map h xs) ≡ map (λ x → g (h x)) xs
  map-map g h []       = refl
  map-map g h (x ∷ xs) = cong (g (h x) ∷_) (map-map g h xs)

  each-same : (h k : A → List B) (xs : List A) → ((x : A) → x ∈ xs → h x ≡ k x) → each xs h ≡ each xs k
  each-same h k []       e = refl
  each-same h k (x ∷ xs) e = two _++_ (e x (inl refl)) (each-same h k xs λ y m → e y (inr m))

  each-map : (g : B → C) (h : A → List B) (xs : List A) → each xs (λ x → map g (h x)) ≡ map g (each xs h)
  each-map g h []       = refl
  each-map g h (x ∷ xs) = trans (cong (map g (h x) ++_) (each-map g h xs)) (sym (map-++ g (h x) (each xs h)))

  select-++ : (p : A → Bool) (xs ys : List A) → select p (xs ++ ys) ≡ select p xs ++ select p ys
  select-++ p []       ys = refl
  select-++ p (x ∷ xs) ys with p x
  ... | true  = cong (x ∷_) (select-++ p xs ys)
  ... | false = select-++ p xs ys

  select-map : (p : B → Bool) (g : A → B) (xs : List A) → select p (map g xs) ≡ map g (select (λ x → p (g x)) xs)
  select-map p g []       = refl
  select-map p g (x ∷ xs) with p (g x)
  ... | true  = cong (g x ∷_) (select-map p g xs)
  ... | false = select-map p g xs

  none : (xs : List A) → select (λ _ → false) xs ≡ []
  none []       = refl
  none (_ ∷ xs) = none xs

  &&-assoc : (a b c : Bool) → ((a && b) && c) ≡ (a && (b && c))
  &&-assoc true  b c = refl
  &&-assoc false b c = refl

------------------------------------------------------------------------
-- 1. The consistent rows that pass a test, by the first position

fitting-with : (n : Nat) → Decisions → Keys n → (Bits n → Bool) → List (Bits n)
fitting-with n δ ks p = select (λ ρ → consistent n δ ks ρ && p ρ) (rows n)

solved-fitting : (n : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) → solved n δ ks gs ≡ fitting-with n δ ks (satisfies n gs)
solved-fitting n δ ks gs = trans (in-order n (told n δ ks ++ gs))
  (select-cong (λ ρ → trans (satisfies-++ n (told n δ ks) gs ρ) (cong (_&& satisfies n gs ρ) (told-right n δ ks ρ))) (rows n))

private
  bool-ext : (a b : Bool) → (a ≡ true → b ≡ true) → (b ≡ true → a ≡ true) → a ≡ b
  bool-ext true  b f g = sym (f refl)
  bool-ext false true  f g = g refl
  bool-ext false false f g = refl

  at-first : Maybe Bool → (n : Nat) → Decisions → ID → Bool → Keys n → Bits n → Bool
  at-first (just c) n δ i b ks ρ = same-bit c b && consistent n δ ks ρ
  at-first nothing  n δ i b ks ρ = consistent n ((i , b) ∷ δ) ks ρ

  head : (n : Nat) (δ : Decisions) (i : ID) (b : Bool) (ks : Keys n) (ρ : Bits n) (m : Maybe Bool) → decided i δ ≡ m
       → consistent (suc n) δ (i , ks) (b , ρ) ≡ at-first m n δ i b ks ρ
  head n δ i b ks ρ m u = bool-ext _ _
    (λ e → there m (subst (λ m → FitsC m n δ i ks b ρ) u (fits← (suc n) δ (i , ks) (b , ρ) (to (consistent≅ (suc n) δ (i , ks) (b , ρ)) e))))
    (λ e → from (consistent≅ (suc n) δ (i , ks) (b , ρ)) (fits→ (suc n) δ (i , ks) (b , ρ) (subst (λ m → FitsC m n δ i ks b ρ) (sym u) (here m e))))
    where
    yes-test : (δ : Decisions) → Fits n δ ks ρ → consistent n δ ks ρ ≡ true
    yes-test δ p = from (consistent≅ n δ ks ρ) (fits→ n δ ks ρ p)
    yes-fits : (δ : Decisions) → consistent n δ ks ρ ≡ true → Fits n δ ks ρ
    yes-fits δ e = fits← n δ ks ρ (to (consistent≅ n δ ks ρ) e)
    to-and : {x y : Bool} → x ≡ true → y ≡ true → (x && y) ≡ true
    to-and refl e = e
    there : (m : Maybe Bool) → FitsC m n δ i ks b ρ → at-first m n δ i b ks ρ ≡ true
    there (just c) (q , p) = to-and (from (same-bit≅ c b) q) (yes-test δ p)
    there nothing  p       = yes-test ((i , b) ∷ δ) p
    here : (m : Maybe Bool) → at-first m n δ i b ks ρ ≡ true → FitsC m n δ i ks b ρ
    here (just c) e = let q = to (and≅ (same-bit c b) _) e in to (same-bit≅ c b) (fst q) , yes-fits δ (snd q)
    here nothing  e = yes-fits ((i , b) ∷ δ) e

  -- The rows whose first bit is b
  side : (n : Nat) (δ : Decisions) (i : ID) (ks : Keys n) (p : Bits (suc n) → Bool) (b : Bool) (m : Maybe Bool) → decided i δ ≡ m
       → select (λ ρ → consistent (suc n) δ (i , ks) ρ && p ρ) (map (b ,_) (rows n)) ≡ map (b ,_) (select (λ ρ → at-first m n δ i b ks ρ && p (b , ρ)) (rows n))
  side n δ i ks p b m u = trans (select-map (λ ρ → consistent (suc n) δ (i , ks) ρ && p ρ) (b ,_) (rows n))
    (cong (map (b ,_)) (select-cong (λ ρ → cong (_&& p (b , ρ)) (head n δ i b ks ρ m u)) (rows n)))

  both-sides : (n : Nat) (δ : Decisions) (i : ID) (ks : Keys n) (p : Bits (suc n) → Bool) (m : Maybe Bool) → decided i δ ≡ m
             → fitting-with (suc n) δ (i , ks) p ≡ map (false ,_) (select (λ ρ → at-first m n δ i false ks ρ && p (false , ρ)) (rows n))
                                                ++ map (true ,_) (select (λ ρ → at-first m n δ i true ks ρ && p (true , ρ)) (rows n))
  both-sides n δ i ks p m u = trans (select-++ _ (map (false ,_) (rows n)) (map (true ,_) (rows n))) (two _++_ (side n δ i ks p false m u) (side n δ i ks p true m u))

  at-known : (n : Nat) (δ : Decisions) (i : ID) (ks : Keys n) (p : Bits (suc n) → Bool) (c : Bool) → decided i δ ≡ just c
           → fitting-with (suc n) δ (i , ks) p ≡ map (c ,_) (fitting-with n δ ks λ ρ → p (c , ρ))
  at-known n δ i ks p false u = trans (both-sides n δ i ks p _ u) (trans (cong (λ zs → map (false ,_) (fitting-with n δ ks λ ρ → p (false , ρ)) ++ map (true ,_) zs) (none (rows n))) (++-[] _))
  at-known n δ i ks p true  u = trans (both-sides n δ i ks p _ u) (cong (λ zs → map (false ,_) zs ++ map (true ,_) (fitting-with n δ ks λ ρ → p (true , ρ))) (none (rows n)))

------------------------------------------------------------------------
-- 2. What was decided stays decided.

private
  newest : (i : ID) (b : Bool) (δ : Decisions) → decided i ((i , b) ∷ δ) ≡ just b
  newest i b δ rewrite sameID-self i = refl

  not-both : {b : Bool} → _≡_ {A = Maybe Bool} nothing (just b) → ⊥
  not-both ()

  stays : (i : ID) (b : Bool) (δ : Decisions) → decided i δ ≡ nothing → (j : ID) (c : Bool) → decided j δ ≡ just c → decided j ((i , b) ∷ δ) ≡ just c
  stays i b δ u j c v = go (sameID j i) refl
    where
    go : (s : Bool) → sameID j i ≡ s → decided j ((i , b) ∷ δ) ≡ just c
    go s e with sameID j i | sameID-sound j i
    ... | true  | same = ⊥-elim (not-both (trans (sym u) (trans (cong (λ k → decided k δ) (sym (same refl))) v)))
    ... | false | _    = v

keeps : (n f : Nat) (δ : Decisions) (ks : Keys n) (ε : Decisions) → ε ∈ paid n f δ ks → (j : ID) (c : Bool) → decided j δ ≡ just c → decided j ε ≡ just c
keeps zero    f δ _        ε (inl e) j c v = trans (cong (decided j) (sym e)) v
keeps (suc n) f δ (i , is) ε m       j c v = go (decided i δ) refl f m
  where
  go : (d : Maybe Bool) → decided i δ ≡ d → (f : Nat) → ε ∈ paidC d n f δ i is → decided j ε ≡ just c
  go (just _) u f       m       = keeps n f δ is ε m j c v
  go nothing  u zero    (inl e) = trans (cong (decided j) (sym e)) v
  go nothing  u (suc f) m       = by (∈-++⁻ (paid n f ((i , false) ∷ δ) is) m)
    where
    by : (ε ∈ paid n f ((i , false) ∷ δ) is) ⊎ (ε ∈ paid n f ((i , true) ∷ δ) is) → decided j ε ≡ just c
    by (inl l) = keeps n f ((i , false) ∷ δ) is ε l j c (stays i false δ u j c v)
    by (inr l) = keeps n f ((i , true) ∷ δ) is ε l j c (stays i true δ u j c v)

------------------------------------------------------------------------
-- 3. The rows under all prefixes are the rows of the block, in the same order.

split-rows : (n f : Nat) (δ : Decisions) (ks : Keys n) (p : Bits n → Bool) → each (paid n f δ ks) (λ ε → fitting-with n ε ks p) ≡ fitting-with n δ ks p
split-rows zero    f δ ks       p = ++-[] _
split-rows (suc n) f δ (i , is) p = go (decided i δ) refl f
  where
  L = λ ε → fitting-with (suc n) ε (i , is) p
  -- All prefixes of a list that starts from ε give the first position the bit c.
  inner : (c : Bool) (f : Nat) (ε : Decisions) → decided i ε ≡ just c → each (paid n f ε is) L ≡ map (c ,_) (fitting-with n ε is λ ρ → p (c , ρ))
  inner c f ε u = trans (each-same L (λ ε → map (c ,_) (fitting-with n ε is λ ρ → p (c , ρ))) (paid n f ε is) (λ η m → at-known n η i is p c (keeps n f ε is η m i c u)))
    (trans (each-map (c ,_) (λ ε → fitting-with n ε is λ ρ → p (c , ρ)) (paid n f ε is)) (cong (map (c ,_)) (split-rows n f ε is λ ρ → p (c , ρ))))
  go : (d : Maybe Bool) → decided i δ ≡ d → (f : Nat) → each (paidC d n f δ i is) L ≡ L δ
  go (just c) u f       = trans (inner c f δ u) (sym (at-known n δ i is p c u))
  go nothing  u zero    = ++-[] _
  go nothing  u (suc f) = trans (each-++ (paid n f ((i , false) ∷ δ) is) (paid n f ((i , true) ∷ δ) is) L)
    (trans (two _++_ (inner false f ((i , false) ∷ δ) (newest i false δ)) (inner true f ((i , true) ∷ δ) (newest i true δ))) (sym (both-sides n δ i is p nothing u)))

split-solved : (n f : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) → each (paid n f δ ks) (λ ε → solved n ε ks gs) ≡ solved n δ ks gs
split-solved n f δ ks gs = trans (each-same _ _ (paid n f δ ks) λ ε _ → solved-fitting n ε ks gs) (trans (split-rows n f δ ks (satisfies n gs)) (sym (solved-fitting n δ ks gs)))

------------------------------------------------------------------------
-- 4. All prefixes decide the same keys.

same-keys-paid : (n f : Nat) (δ δ′ : Decisions) → ((j : ID) → shut δ j ≡ shut δ′ j) → (ks : Keys n) (ε : Decisions) → ε ∈ paid n f δ ks
               → (j : ID) → shut ε j ≡ shut (one-paid n f δ′ ks) j
same-keys-paid zero    f δ δ′ h _        ε (inl e) j = trans (cong (λ ε → shut ε j) (sym e)) (h j)
same-keys-paid (suc n) f δ δ′ h (i , is) ε m       j = go (decided i δ) (decided i δ′) refl refl f m
  where
  more : (b : Bool) (j : ID) → shut ((i , b) ∷ δ) j ≡ shut ((i , false) ∷ δ′) j
  more b j = trans (shut-more i b δ j) (trans (cong (sameID j i ||_) (h j)) (sym (shut-more i false δ′ j)))
  alike : {d d′ : Maybe Bool} → decided i δ ≡ d → decided i δ′ ≡ d′ → W.known d ≡ W.known d′
  alike u v = trans (cong W.known (sym u)) (trans (h i) (cong W.known v))
  go : (d d′ : Maybe Bool) → decided i δ ≡ d → decided i δ′ ≡ d′ → (f : Nat) → ε ∈ paidC d n f δ i is → shut ε j ≡ shut (one-paidC d′ n f δ′ i is) j
  go (just _) (just _) u v f       m       = same-keys-paid n f δ δ′ h is ε m j
  go (just _) nothing  u v f       m       with alike u v
  ... | ()
  go nothing  (just _) u v f       m       with alike u v
  ... | ()
  go nothing  nothing  u v zero    (inl e) = trans (cong (λ ε → shut ε j) (sym e)) (h j)
  go nothing  nothing  u v (suc f) m       = by (∈-++⁻ (paid n f ((i , false) ∷ δ) is) m)
    where
    by : (ε ∈ paid n f ((i , false) ∷ δ) is) ⊎ (ε ∈ paid n f ((i , true) ∷ δ) is) → shut ε j ≡ shut (one-paid n f ((i , false) ∷ δ′) is) j
    by (inl l) = same-keys-paid n f ((i , false) ∷ δ) ((i , false) ∷ δ′) (more false) is ε l j
    by (inr l) = same-keys-paid n f ((i , true) ∷ δ) ((i , false) ∷ δ′) (more true) is ε l j

marks-cong : (n : Nat) (δ ε : Decisions) → ((j : ID) → shut δ j ≡ shut ε j) → (ks : Keys n) → marks n δ ks ≡ marks n ε ks
marks-cong zero    δ ε e _        = refl
marks-cong (suc n) δ ε e (i , is) = pair (e i) (marks-cong n δ ε e is)
  where
  pair : {b c : Bool} {f g : Bits n} → b ≡ c → f ≡ g → _≡_ {A = Bits (suc n)} (b , f) (c , g)
  pair refl refl = refl

------------------------------------------------------------------------
-- 5. They are what the bounded search reached with f units, in its order. If the fuel is short,
-- all of them were stopped.

private
  One-end : Tree A → Set
  One-end {A} t = (f : Nat) (δ : Decisions) → Σ (Kind A) λ k → ends f δ t ≡ ([] , k) ∷ []

  tested : (n : Nat) (gs : Guards n) (ρ : Bits n) (v : A) → One-end (test n gs ρ (ret v))
  tested n []       ρ v f δ = won v , refl
  tested n (g ∷ gs) ρ v f δ with check n ρ g
  ... | true  = tested n gs ρ v f δ
  ... | false = lost , refl

  ended : Decisions → End A → Decisions
  ended δ e = follow δ (fst e)

  stepped : (i : ID) (b : Bool) (δ : Decisions) (es : List (End A)) → map (ended δ) (map (step i b) es) ≡ map (ended ((i , b) ∷ δ)) es
  stepped i b δ es = map-map (ended δ) (step i b) es

  drawn-ends : (n f : Nat) (δ : Decisions) (ks : Keys n) (k : Bits n → Tree A) → ((ρ : Bits n) → One-end (k ρ)) → map (ended δ) (ends f δ (draw n ks k)) ≡ paid n f δ ks
  drawn-ends zero    f δ _        k h = cong (map (ended δ)) (snd (h tt f δ))
  drawn-ends (suc n) f δ (i , is) k h = go (decided i δ) f
    where
    l = λ b → draw n is λ ρ → k (b , ρ)
    ih : (b : Bool) (f : Nat) (δ : Decisions) → map (ended δ) (ends f δ (l b)) ≡ paid n f δ is
    ih b f δ = drawn-ends n f δ is (λ ρ → k (b , ρ)) λ ρ → h (b , ρ)
    go : (d : Maybe Bool) (f : Nat) → map (ended δ) (endsC d f δ i (l false) (l true)) ≡ paidC d n f δ i is
    go (just false) f       = ih false f δ
    go (just true)  f       = ih true f δ
    go nothing      zero    = refl
    go nothing      (suc f) = trans (map-++ (ended δ) (map (step i false) (ends f _ (l false))) _)
      (two _++_ (trans (stepped i false δ (ends f _ (l false))) (ih false f _)) (trans (stepped i true δ (ends f _ (l true))) (ih true f _)))

paid-ends : (n f : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) (g : Bits n → A) → map (λ e → follow δ (fst e)) (ends f δ (program n ks gs g)) ≡ paid n f δ ks
paid-ends n f δ ks gs g = drawn-ends n f δ ks (λ ρ → test n gs ρ (ret (g ρ))) λ ρ → tested n gs ρ (g ρ)

private
  of-map : (h : A → B) (xs : List A) {y : B} → y ∈ map h xs → Σ A λ x → (x ∈ xs) × (h x ≡ y)
  of-map h (x ∷ xs) (inl e) = x , inl refl , e
  of-map h (x ∷ xs) (inr m) = let z , i , e = of-map h xs m in z , inr i , e

  need-more : (n : Nat) (δ : Decisions) (i : ID) (b : Bool) (is : Keys n) → length (open-keys n (λ j → sameID j i || shut δ j) is) ≡ need n ((i , b) ∷ δ) is
  need-more n δ i b is = cong length (open-keys-cong n _ _ (λ j → sym (shut-more i b δ j)) is)

  short-draw : (n f : Nat) (δ : Decisions) (ks : Keys n) (k : Bits n → Tree A) → suc f ≤ need n δ ks → (e : End A) → e ∈ ends f δ (draw n ks k) → snd e ≡ halted
  short-draw (suc n) f δ (i , is) k s e m = go (decided i δ) f s m
    where
    l = λ b → draw n is λ ρ → k (b , ρ)
    go : (d : Maybe Bool) (f : Nat) → suc f ≤ length (open-keysC (W.known d) n (shut δ) i is) → e ∈ endsC d f δ i (l false) (l true) → snd e ≡ halted
    go (just false) f       s m       = short-draw n f δ is _ s e m
    go (just true)  f       s m       = short-draw n f δ is _ s e m
    go nothing      zero    s (inl q) = cong snd (sym q)
    go nothing      (suc f) s m       = by (∈-++⁻ (map (step i false) (ends f ((i , false) ∷ δ) (l false))) m)
      where
      half : (b : Bool) → e ∈ map (step i b) (ends f ((i , b) ∷ δ) (l b)) → snd e ≡ halted
      half b m = let e′ , i′ , q = of-map (step i b) (ends f ((i , b) ∷ δ) (l b)) m in
        trans (cong snd (sym q)) (short-draw n f ((i , b) ∷ δ) is _ (subst (suc f ≤_) (need-more n δ i b is) s) e′ i′)
      by : (e ∈ map (step i false) (ends f ((i , false) ∷ δ) (l false))) ⊎ (e ∈ map (step i true) (ends f ((i , true) ∷ δ) (l true))) → snd e ≡ halted
      by (inl m) = half false m
      by (inr m) = half true m

all-stopped : (n f : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) (g : Bits n → A) → suc f ≤ need n δ ks → (e : End A) → e ∈ ends f δ (program n ks gs g) → snd e ≡ halted
all-stopped n f δ ks gs g = short-draw n f δ ks λ ρ → test n gs ρ (ret (g ρ))
