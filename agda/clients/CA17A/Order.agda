{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17A, the order in which CA14G's rounds return their answers. The reference is
-- the list of all derivations from left to right, which is the depth-first order. The
-- rounds return it sorted by the limit at which each one is first within reach, and what
-- is reached at one limit stays from left to right. With steps of one from a first limit
-- b, that limit is max b (price). All is said of derivations, and not only of values, so
-- an exchange of two equal answers would be a different list.
module CA17A.Order where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA10E.Budgets using (≤-trans)
open import CA10E.Fuel using (need)
open import CA11E.Price using (price; price≤need)
open import CA14G.Bands using (band; bandC; band-prices; band-pricesC)
open import CA14G.Counts using (last-limit)
open import CA14G.Rounds using (keeping; repeating; expected; keeping-is; same-rounds)
open import CA17A.Sorting

private variable
  A B : Set

------------------------------------------------------------------------
-- The reference: all derivations from left to right

Success : Decisions → Tree A → Set
Success {A} δ t = Σ A (Derivation δ t)

SuccessC : Maybe Bool → Decisions → ID → Tree A → Tree A → Set
SuccessC {A} d δ i l r = Σ A (DerivationC d δ i l r)

on-left : (δ : Decisions) (i : ID) (l r : Tree A) → Success ((i , false) ∷ δ) l → SuccessC nothing δ i l r
on-left δ i l r (v , d) = v , inl d

on-right : (δ : Decisions) (i : ID) (l r : Tree A) → Success ((i , true) ∷ δ) r → SuccessC nothing δ i l r
on-right δ i l r (v , d) = v , inr d

successes  : (δ : Decisions) (t : Tree A) → List (Success δ t)
successesC : (d : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) → List (SuccessC d δ i l r)
successes δ (ret v)        = (v , refl) ∷ []
successes δ (choice i l r) = successesC (decided i δ) δ i l r
successes δ fail           = []
successesC (just false) δ i l r = successes δ l
successesC (just true)  δ i l r = successes δ r
successesC nothing      δ i l r = map (on-left δ i l r) (successes ((i , false) ∷ δ) l) ++ map (on-right δ i l r) (successes ((i , true) ∷ δ) r)

cost : (δ : Decisions) (t : Tree A) → Success δ t → Nat
cost δ t (_ , d) = price δ t d

------------------------------------------------------------------------
-- A list, with what a reader says of each of its positions, in the order of the list

readings : {D : A → Set} (xs : List A) → ((v : A) → v ∈ xs → D v) → List (Σ A D)
readings []       r = []
readings (x ∷ xs) r = (x , r x (inl refl)) ∷ readings xs (λ v m → r v (inr m))

read-values : {D : A → Set} (xs : List A) (r : (v : A) → v ∈ xs → D v) → map fst (readings {D = D} xs r) ≡ xs
read-values []       r = refl
read-values (x ∷ xs) r = cong (x ∷_) (read-values xs (λ v m → r v (inr m)))

private
  readings-same : {D : A → Set} (xs : List A) (r s : (v : A) → v ∈ xs → D v) → ((v : A) (m : v ∈ xs) → r v m ≡ s v m) → readings {D = D} xs r ≡ readings xs s
  readings-same []       r s h = refl
  readings-same {A} {D} (x ∷ xs) r s h = cons (h x (inl refl)) (readings-same xs _ _ λ v m → h v (inr m))
    where
    cons : {d e : D x} {ds es : List (Σ A D)} → d ≡ e → ds ≡ es → _≡_ {A = List (Σ A D)} ((x , d) ∷ ds) ((x , e) ∷ es)
    cons refl refl = refl

  readings-map : {D E : A → Set} (f : {v : A} → D v → E v) (xs : List A) (r : (v : A) → v ∈ xs → D v)
               → readings {D = E} xs (λ v m → f (r v m)) ≡ map (λ { (v , d) → v , f d }) (readings {D = D} xs r)
  readings-map f []       r = refl
  readings-map f (x ∷ xs) r = cong ((x , f (r x (inl refl))) ∷_) (readings-map f xs (λ v m → r v (inr m)))

  readings-++ : {D : A → Set} (xs ys : List A) (r : (v : A) → v ∈ (xs ++ ys) → D v)
              → readings {D = D} (xs ++ ys) r ≡ readings xs (λ v m → r v (∈-++ˡ xs m)) ++ readings ys (λ v m → r v (∈-++ʳ xs m))
  readings-++ []       ys r = refl
  readings-++ (x ∷ xs) ys r = cong ((x , r x (inl refl)) ∷_) (readings-++ xs ys (λ v m → r v (inr m)))

  _⊹_ : {xs ys us ws : List A} → xs ≡ us → ys ≡ ws → xs ++ ys ≡ us ++ ws
  refl ⊹ refl = refl

  sides : (δ : Decisions) (i : ID) (l r : Tree A) {v : A} {X Y : Set} → (X → Derivation ((i , false) ∷ δ) l v) → (Y → Derivation ((i , true) ∷ δ) r v)
        → X ⊎ Y → DerivationC nothing δ i l r v
  sides δ i l r g h (inl a) = inl (g a)
  sides δ i l r g h (inr b) = inr (h b)

  -- Two parts, each read by its own reader, are the two sides of an open choice.
  parts : (δ : Decisions) (i : ID) (l r : Tree A) (xs ys : List A)
          (f : (v : A) → v ∈ (xs ++ ys) → DerivationC nothing δ i l r v)
          (g : (v : A) → v ∈ xs → Derivation ((i , false) ∷ δ) l v) (h : (v : A) → v ∈ ys → Derivation ((i , true) ∷ δ) r v)
        → ((v : A) (m : v ∈ (xs ++ ys)) → f v m ≡ sides δ i l r (g v) (h v) (∈-++⁻ xs m))
        → {L : List (Success ((i , false) ∷ δ) l)} {R : List (Success ((i , true) ∷ δ) r)} → readings xs g ≡ L → readings ys h ≡ R
        → readings {D = DerivationC nothing δ i l r} (xs ++ ys) f ≡ map (on-left δ i l r) L ++ map (on-right δ i l r) R
  parts δ i l r xs ys f g h e p q = trans (readings-++ xs ys f)
    (trans (readings-same xs _ (λ v m → inl (g v m)) (λ v m → trans (e v (∈-++ˡ xs m)) (cong (sides δ i l r (g v) (h v)) (to-from (∈-++ xs) (inl m))))
             ⊹ readings-same ys _ (λ v m → inr (h v m)) (λ v m → trans (e v (∈-++ʳ xs m)) (cong (sides δ i l r (g v) (h v)) (to-from (∈-++ xs) (inr m)))))
      (trans (readings-map inl xs g ⊹ readings-map inr ys h) (cong (map (on-left δ i l r)) p ⊹ cong (map (on-right δ i l r)) q)))

------------------------------------------------------------------------
-- A test of the price, on the two sides of an open choice

costC : (d : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) → SuccessC d δ i l r → Nat
costC d δ i l r (_ , e) = priceC d δ i l r e
  where open import CA11E.Price using (priceC)

upto : Nat → Nat → Bool
upto n p = p ≤ᵇ n

between : (n m : Nat) → Nat → Bool
between n m p = (suc n ≤ᵇ p) && (p ≤ᵇ m)

private
  select-sides : (p q : Nat → Bool) → ((c : Nat) → p (suc c) ≡ q c) → (δ : Decisions) (i : ID) (l r : Tree A)
               → select (λ o → p (costC nothing δ i l r o)) (successesC nothing δ i l r)
               ≡ map (on-left δ i l r) (select (λ o → q (cost _ l o)) (successes ((i , false) ∷ δ) l)) ++ map (on-right δ i l r) (select (λ o → q (cost _ r o)) (successes ((i , true) ∷ δ) r))
  select-sides p q h δ i l r = trans (select-++ (λ o → p (costC nothing δ i l r o)) (map (on-left δ i l r) (successes _ l)) (map (on-right δ i l r) (successes _ r)))
    (trans (select-map (λ o → p (costC nothing δ i l r o)) (on-left δ i l r) (successes _ l)) (cong (map (on-left δ i l r)) (select-same (λ o → p (suc (cost _ l o))) (λ o → q (cost _ l o)) (λ o → h (cost _ l o)) (successes _ l)))
      ⊹ trans (select-map (λ o → p (costC nothing δ i l r o)) (on-right δ i l r) (successes _ r)) (cong (map (on-right δ i l r)) (select-same (λ o → p (suc (cost _ r o))) (λ o → q (cost _ r o)) (λ o → h (cost _ r o)) (successes _ r))))

  select-none : (p : A → Bool) → ((x : A) → p x ≡ false) → (xs : List A) → select p xs ≡ []
  select-none p h []       = refl
  select-none p h (x ∷ xs) = trans (cong (λ b → put b x (select p xs)) (h x)) (select-none p h xs)

------------------------------------------------------------------------
-- What the first round returns, position by position, and what each later one does. The
-- readers are those of Kics.Runtime and CA14G.

search-reads  : (n : Nat) (δ : Decisions) (t : Tree A)
              → readings (answers (search n δ t)) (λ _ → sound n δ t) ≡ select (λ o → upto n (cost δ t o)) (successes δ t)
search-readsC : (d : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
              → readings (answers (searchC d n δ i l r)) (λ _ → soundC d n δ i l r) ≡ select (λ o → upto n (costC d δ i l r o)) (successesC d δ i l r)
search-reads n δ (ret v)        = refl
search-reads n δ (choice i l r) = search-readsC (decided i δ) n δ i l r
search-reads n δ fail           = refl
search-readsC (just false) n       δ i l r = search-reads n δ l
search-readsC (just true)  n       δ i l r = search-reads n δ r
search-readsC nothing      zero    δ i l r = sym (trans (select-sides (upto zero) (λ _ → false) (λ _ → refl) δ i l r)
  (cong (map (on-left δ i l r)) (select-none (λ _ → false) (λ _ → refl) (successes _ l)) ⊹ cong (map (on-right δ i l r)) (select-none (λ _ → false) (λ _ → refl) (successes _ r))))
search-readsC nothing      (suc n) δ i l r = trans
  (parts δ i l r (answers (search n _ l)) (answers (search n _ r)) (λ _ → soundC nothing (suc n) δ i l r) (λ _ → sound n _ l) (λ _ → sound n _ r)
    (λ _ m → joint (∈-++⁻ (answers (search n _ l)) m)) (search-reads n _ l) (search-reads n _ r))
  (sym (select-sides (upto (suc n)) (upto n) (λ _ → refl) δ i l r))
  where
  joint : {v : _} (s : (v ∈ answers (search n ((i , false) ∷ δ) l)) ⊎ (v ∈ answers (search n ((i , true) ∷ δ) r)))
        → soundJ n δ i l r s ≡ sides δ i l r (sound n _ l) (sound n _ r) s
  joint (inl a) = refl
  joint (inr b) = refl

band-reads  : (n g : Nat) (δ : Decisions) (t : Tree A)
            → readings (band n g δ t) (λ _ m → fst (to (band-prices n g δ t) m)) ≡ select (λ o → between n (n + suc g) (cost δ t o)) (successes δ t)
band-readsC : (d : Maybe Bool) (n g : Nat) (δ : Decisions) (i : ID) (l r : Tree A)
            → readings (bandC d n g δ i l r) (λ _ m → fst (to (band-pricesC d n g δ i l r) m)) ≡ select (λ o → between n (n + suc g) (costC d δ i l r o)) (successesC d δ i l r)
band-reads n g δ (ret v)        = refl
band-reads n g δ (choice i l r) = band-readsC (decided i δ) n g δ i l r
band-reads n g δ fail           = refl
band-readsC (just false) n       g δ i l r = band-reads n g δ l
band-readsC (just true)  n       g δ i l r = band-reads n g δ r
band-readsC nothing      zero    g δ i l r = trans
  (parts δ i l r (answers (search g _ l)) (answers (search g _ r)) (λ _ m → fst (to (band-pricesC nothing zero g δ i l r) m)) (λ _ → sound g _ l) (λ _ → sound g _ r)
    (λ _ m → joint m) (search-reads g _ l) (search-reads g _ r))
  (sym (select-sides (between zero (suc g)) (upto g) (λ _ → refl) δ i l r))
  where
  joint : {v : _} (m : v ∈ (answers (search g ((i , false) ∷ δ) l) ++ answers (search g ((i , true) ∷ δ) r)))
        → fst (to (band-pricesC nothing zero g δ i l r) m) ≡ sides δ i l r (sound g _ l) (sound g _ r) (∈-++⁻ (answers (search g ((i , false) ∷ δ) l)) m)
  joint m with ∈-++⁻ (answers (search g ((i , false) ∷ δ) l)) m
  ... | inl a = refl
  ... | inr b = refl
band-readsC nothing      (suc n) g δ i l r = trans
  (parts δ i l r (band n g _ l) (band n g _ r) (λ _ m → fst (to (band-pricesC nothing (suc n) g δ i l r) m))
    (λ _ m → fst (to (band-prices n g _ l) m)) (λ _ m → fst (to (band-prices n g _ r) m))
    (λ _ m → joint m) (band-reads n g _ l) (band-reads n g _ r))
  (sym (select-sides (between (suc n) (suc n + suc g)) (between n (n + suc g)) (λ _ → refl) δ i l r))
  where
  joint : {v : _} (m : v ∈ (band n g ((i , false) ∷ δ) l ++ band n g ((i , true) ∷ δ) r))
        → fst (to (band-pricesC nothing (suc n) g δ i l r) m)
        ≡ sides δ i l r (λ m → fst (to (band-prices n g _ l) m)) (λ m → fst (to (band-prices n g _ r) m)) (∈-++⁻ (band n g ((i , false) ∷ δ) l) m)
  joint m with ∈-++⁻ (band n g ((i , false) ∷ δ) l) m
  ... | inl a = refl
  ... | inr b = refl

------------------------------------------------------------------------
-- The limits of the rounds, and the one at which a price is first within reach

further : Nat → List Nat → List Nat
further n []       = []
further n (g ∷ gs) = (n + suc g) ∷ further (n + suc g) gs

landing  : Nat → List Nat → Nat → Nat
landing′ : Bool → Nat → Nat → List Nat → Nat → Nat
landing n []       p = n
landing n (g ∷ gs) p = landing′ (p ≤ᵇ n) n (n + suc g) gs p
landing′ true  n m gs p = n
landing′ false n m gs p = landing m gs p

private
  n<n+ : (n g : Nat) → suc n ≤ n + suc g
  n<n+ zero    g = tt
  n<n+ (suc n) g = n<n+ n g

  <→≤ : (m n : Nat) → suc m ≤ n → m ≤ n
  <→≤ m n = ≤-trans m (suc m) n (≤-suc m m (≤-refl m))

  landing-low : (n : Nat) (gs : List Nat) (p : Nat) → p ≤ n → landing n gs p ≡ n
  landing-low n []       p h = refl
  landing-low n (g ∷ gs) p h = cong (λ b → landing′ b n (n + suc g) gs p) (≤ᵇ-true p n h)

  landing-next : (n g : Nat) (gs : List Nat) (p : Nat) → suc n ≤ p → landing n (g ∷ gs) p ≡ landing (n + suc g) gs p
  landing-next n g gs p h = cong (λ b → landing′ b n (n + suc g) gs p) (≤ᵇ-false p n h)

  landing-from : (n : Nat) (gs : List Nat) (p : Nat) → n ≤ landing n gs p
  landing-from n []       p = ≤-refl n
  landing-from n (g ∷ gs) p with p ≤ᵇ n
  ... | true  = ≤-refl n
  ... | false = ≤-trans n (n + suc g) _ (<→≤ n (n + suc g) (n<n+ n g)) (landing-from (n + suc g) gs p)

  <-not-≤ : (m n : Nat) → suc n ≤ m → m ≤ n → ⊥
  <-not-≤ (suc m) (suc n) p q = <-not-≤ m n p q

  landing-high : (n : Nat) (gs : List Nat) (p : Nat) → suc n ≤ p → p ≤ last-limit n gs → suc n ≤ landing n gs p
  landing-high n []       p h k = ⊥-elim (<-not-≤ p n h k)
  landing-high n (g ∷ gs) p h k = subst (suc n ≤_) (sym (landing-next n g gs p h)) (≤-trans (suc n) (n + suc g) _ (n<n+ n g) (landing-from (n + suc g) gs p))

  last-from : (n : Nat) (gs : List Nat) → n ≤ last-limit n gs
  last-from n []       = ≤-refl n
  last-from n (g ∷ gs) = ≤-trans n (n + suc g) _ (<→≤ n (n + suc g) (n<n+ n g)) (last-from (n + suc g) gs)

  &&-false : (b : Bool) → (b && false) ≡ false
  &&-false true  = refl
  &&-false false = refl

  and : {a b c d : Bool} → a ≡ c → b ≡ d → (a && b) ≡ (c && d)
  and refl refl = refl

  if-within : (p k : Nat) (b : Bool) → (p ≤ k → b ≡ false) → ((p ≤ᵇ k) && b) ≡ false
  if-within p k b h with p ≤ᵇ k | compare p k
  ... | true  | q = h q
  ... | false | q = refl

  -- What the first limit reaches.
  first-test : (n : Nat) (gs : List Nat) (p : Nat) → ((p ≤ᵇ last-limit n gs) && (landing n gs p == n)) ≡ (p ≤ᵇ n)
  first-test n gs p with p ≤ᵇ n | compare p n
  ... | true  | h = and (≤ᵇ-true p (last-limit n gs) (≤-trans p n _ h (last-from n gs))) (trans (cong (_== n) (landing-low n gs p h)) (==-refl n))
  ... | false | h = if-within p (last-limit n gs) _ λ k → ==-above (landing n gs p) n (landing-high n gs p h k)

  -- κ is the landing of a run that began earlier.
  Continues : (κ : Nat → Nat) (n : Nat) (gs : List Nat) → Set
  Continues κ n gs = ((p : Nat) → p ≤ n → κ p ≤ n) × ((p : Nat) → suc n ≤ p → κ p ≡ landing n gs p)

  continues : (κ : Nat → Nat) (n g : Nat) (gs : List Nat) → Continues κ n (g ∷ gs) → Continues κ (n + suc g) gs
  continues κ n g gs (low , high) = low′ , λ p h → trans (high p (≤-trans (suc n) (suc (n + suc g)) p (<→≤ n (n + suc g) (n<n+ n g)) h)) (landing-next n g gs p (≤-trans (suc n) (suc (n + suc g)) p (<→≤ n (n + suc g) (n<n+ n g)) h))
    where
    low′ : (p : Nat) → p ≤ n + suc g → κ p ≤ n + suc g
    low′ p h with p ≤ᵇ n | compare p n
    ... | true  | q = ≤-trans (κ p) n (n + suc g) (low p q) (<→≤ n (n + suc g) (n<n+ n g))
    ... | false | q = subst (_≤ n + suc g) (sym (trans (high p q) (trans (landing-next n g gs p q) (landing-low (n + suc g) gs p h)))) (≤-refl (n + suc g))

  -- What a later limit adds.
  next-test : (κ : Nat → Nat) (n g : Nat) (gs : List Nat) → Continues κ n (g ∷ gs) → (p : Nat)
            → ((p ≤ᵇ last-limit (n + suc g) gs) && (κ p == n + suc g)) ≡ between n (n + suc g) p
  next-test κ n g gs c@(low , high) p with p ≤ᵇ n | compare p n
  ... | true  | h = trans (and refl (==-below (κ p) (n + suc g) (≤-trans (suc (κ p)) (suc n) (n + suc g) (low p h) (n<n+ n g))))
                      (trans (&&-false _) (sym (cong (_&& (p ≤ᵇ n + suc g)) (≤ᵇ-false (suc n) p h))))
  ... | false | h with p ≤ᵇ n + suc g | compare p (n + suc g)
  ...   | true  | k = trans (and (≤ᵇ-true p _ (≤-trans p (n + suc g) _ k (last-from (n + suc g) gs)))
                        (trans (cong (_== n + suc g) (trans (high p h) (trans (landing-next n g gs p h) (landing-low (n + suc g) gs p k)))) (==-refl (n + suc g))))
                      (sym (cong (_&& true) (≤ᵇ-true (suc n) p h)))
  ...   | false | k = trans (if-within p (last-limit (n + suc g) gs) _ λ q → ==-above (κ p) (n + suc g)
                        (subst (suc (n + suc g) ≤_) (sym (snd (continues κ n g gs c) p k)) (landing-high (n + suc g) gs p k q)))
                      (sym (&&-false _))

------------------------------------------------------------------------
-- All that the rounds return, and its order

-- So many more rounds, each with the limit one higher.
steps : Nat → List Nat
steps zero    = []
steps (suc m) = 0 ∷ steps m

emitted : List (Outcome A) → List A
emitted []       = []
emitted (o ∷ os) = answers o ++ emitted os

module _ {A : Set} (δ : Decisions) (t : Tree A) where

  -- What each position in each round stands for, in the order of the rounds.
  later-read : Nat → List Nat → List (Success δ t)
  later-read n []       = []
  later-read n (g ∷ gs) = readings (band n g δ t) (λ _ m → fst (to (band-prices n g δ t) m)) ++ later-read (n + suc g) gs

  returned : Nat → List Nat → List (Success δ t)
  returned n gs = readings (answers (search n δ t)) (λ _ → sound n δ t) ++ later-read n gs

  private
    later-values : (n : Nat) (gs : List Nat) → emitted (expected δ t n gs) ≡ map fst (later-read n gs)
    later-values n []       = refl
    later-values n (g ∷ gs) = trans (sym (read-values (band n g δ t) _) ⊹ later-values (n + suc g) gs) (sym (map-++ fst (readings (band n g δ t) _) (later-read (n + suc g) gs)))

  -- These are the answers of the machine that keeps what waits, and of the other one.
  returned-values : (n : Nat) (gs : List Nat) → emitted (keeping δ t n gs) ≡ map fst (returned n gs)
  returned-values n gs = trans (cong emitted (keeping-is δ t n gs))
    (trans (sym (read-values (answers (search n δ t)) _) ⊹ later-values n gs) (sym (map-++ fst (readings (answers (search n δ t)) _) (later-read n gs))))

  returned-values′ : (n : Nat) (gs : List Nat) → emitted (repeating δ t n gs) ≡ map fst (returned n gs)
  returned-values′ n gs = trans (cong emitted (sym (same-rounds δ t n gs))) (returned-values n gs)

  -- The derivations up to a price, from left to right.
  reached : Nat → List (Success δ t)
  reached m = select (λ o → upto m (cost δ t o)) (successes δ t)

  private
    class-is : (κ : Nat → Nat) (m c : Nat) (q : Nat → Bool) → ((p : Nat) → ((p ≤ᵇ m) && (κ p == c)) ≡ q p)
             → class (λ o → κ (cost δ t o)) c (reached m) ≡ select (λ o → q (cost δ t o)) (successes δ t)
    class-is κ m c q h = trans (select-twice (λ o → κ (cost δ t o) == c) (λ o → upto m (cost δ t o)) (successes δ t))
      (select-same (λ o → upto m (cost δ t o) && (κ (cost δ t o) == c)) (λ o → q (cost δ t o)) (λ o → h (cost δ t o)) (successes δ t))

    later-classes : (κ : Nat → Nat) (n : Nat) (gs : List Nat) → Continues κ n gs
                  → later-read n gs ≡ classes (λ o → κ (cost δ t o)) (further n gs) (reached (last-limit n gs))
    later-classes κ n []       c = refl
    later-classes κ n (g ∷ gs) c =
      trans (band-reads n g δ t) (sym (class-is κ (last-limit (n + suc g) gs) (n + suc g) (between n (n + suc g)) (next-test κ n g gs c)))
        ⊹ later-classes κ (n + suc g) gs (continues κ n g gs c)

    returned-classes : (n : Nat) (gs : List Nat) → returned n gs ≡ classes (λ o → landing n gs (cost δ t o)) (n ∷ further n gs) (reached (last-limit n gs))
    returned-classes n gs =
      trans (search-reads n δ t) (sym (class-is (landing n gs) (last-limit n gs) n (upto n) (first-test n gs)))
        ⊹ later-classes (landing n gs) n gs ((λ p h → subst (_≤ n) (sym (landing-low n gs p h)) (≤-refl n)) , λ _ _ → refl)

    above : (key : Success δ t → Nat) (c n : Nat) (gs : List Nat) → suc c ≤ n + 1 → Above key c (further n gs)
    above key c n []       h = tt
    above key c n (g ∷ gs) h = c<m , above key c (n + suc g) gs (≤-trans (suc c) (n + suc g) _ c<m (n≤n+1 (n + suc g)))
      where
      n≤n+1 : (m : Nat) → m ≤ m + 1
      n≤n+1 zero    = tt
      n≤n+1 (suc m) = n≤n+1 m
      least : (n g : Nat) → n + 1 ≤ n + suc g
      least zero    g = tt
      least (suc n) g = least n g
      c<m = ≤-trans (suc c) (n + 1) (n + suc g) h (least n g)

    rising : (key : Success δ t → Nat) (n : Nat) (gs : List Nat) → Rising key (n ∷ further n gs)
    rising key n []       = tt , tt
    rising key n (g ∷ gs) = above key n n (g ∷ gs) (n<n+ n 0) , rising key (n + suc g) gs

    among : (key : Success δ t → Nat) (n : Nat) (gs : List Nat) (p : Nat) → Among key (landing n gs p) (n ∷ further n gs)
    among key n []       p = inl refl
    among key n (g ∷ gs) p with p ≤ᵇ n
    ... | true  = inl refl
    ... | false = inr (≤-trans (suc n) (n + suc g) _ (n<n+ n g) (landing-from (n + suc g) gs p) , among key (n + suc g) gs p)

    for-all : (key : Success δ t → Nat) {P : Success δ t → Set} → ((o : Success δ t) → P o) → (os : List (Success δ t)) → All key P os
    for-all key h []       = tt
    for-all key h (o ∷ os) = h o , for-all key h os

  -- Any list of limits.
  order : (n : Nat) (gs : List Nat) → returned n gs ≡ sort (λ o → landing n gs (cost δ t o)) (reached (last-limit n gs))
  order n gs = trans (returned-classes n gs)
    (classes-sort key (n ∷ further n gs) (rising key n gs) (reached (last-limit n gs)) (for-all key (λ o → among key n gs (cost δ t o)) (reached (last-limit n gs))))
    where key = λ o → landing n gs (cost δ t o)

  ----------------------------------------------------------------------
  -- Steps of one

  private
    +-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
    +-suc zero    n = refl
    +-suc (suc m) n = cong suc (+-suc m n)

    +-zero : (m : Nat) → m + 0 ≡ m
    +-zero zero    = refl
    +-zero (suc m) = cong suc (+-zero m)

    last-step : (b m : Nat) → last-limit b (steps m) ≡ b + m
    last-step b zero    = sym (+-zero b)
    last-step b (suc m) = trans (last-step (b + 1) m) (trans (cong (_+ m) (trans (+-suc b 0) (cong suc (+-zero b)))) (sym (+-suc b m)))

    max-low : (b p : Nat) → p ≤ b → max b p ≡ b
    max-low zero    zero    h = refl
    max-low (suc b) zero    h = refl
    max-low (suc b) (suc p) h = cong suc (max-low b p h)

    max-high : (b p : Nat) → b ≤ p → max b p ≡ p
    max-high zero    p       h = refl
    max-high (suc b) (suc p) h = cong suc (max-high b p h)

    one-up : (b : Nat) → b + 1 ≡ suc b
    one-up b = trans (+-suc b 0) (cong suc (+-zero b))

    landing-step : (b m p : Nat) → p ≤ last-limit b (steps m) → landing b (steps m) p ≡ max b p
    landing-step b zero    p h = sym (max-low b p h)
    landing-step b (suc m) p h with p ≤ᵇ b | compare p b
    ... | true  | q = sym (max-low b p q)
    ... | false | q = trans (landing-step (b + 1) m p h) (trans (max-high (b + 1) p (subst (_≤ p) (sym (one-up b)) q)) (sym (max-high b p (<→≤ b p q))))

    chosen : (key : Success δ t → Nat) (p : Success δ t → Bool) {P : Success δ t → Set} → ((o : Success δ t) → p o ≡ true → P o) → (os : List (Success δ t)) → All key P (select p os)
    chosen key p h []       = tt
    chosen key p h (o ∷ os) with p o | h o
    ... | true  | q = q refl , chosen key p h os
    ... | false | q = chosen key p h os

    ≤ᵇ-reads : (m n : Nat) → (m ≤ᵇ n) ≡ true → m ≤ n
    ≤ᵇ-reads m n e with m ≤ᵇ n | compare m n
    ... | true  | p = p
    ... | false | p = ⊥-elim (true≢false (sym e))

  -- After m more rounds the client has all up to the price b + m, sorted by max b (price).
  unit-order : (b m : Nat) → returned b (steps m) ≡ sort (λ o → max b (cost δ t o)) (reached (b + m))
  unit-order b m = trans (order b (steps m))
    (trans (sort-same _ (λ o → max b (cost δ t o)) (reached (last-limit b (steps m)))
              (chosen (λ o → landing b (steps m) (cost δ t o)) (λ o → upto (last-limit b (steps m)) (cost δ t o))
                (λ o e → landing-step b m (cost δ t o) (≤ᵇ-reads (cost δ t o) _ e)) (successes δ t)))
      (cong (λ k → sort (λ o → max b (cost δ t o)) (reached k)) (last-step b m)))

  all-reached : (m : Nat) → need δ t ≤ m → reached m ≡ successes δ t
  all-reached m h = select-all (λ o → upto m (cost δ t o)) (λ { (v , d) → ≤ᵇ-true (price δ t d) m (≤-trans (price δ t d) (need δ t) m (price≤need δ t d) h) }) (successes δ t)

  -- With enough rounds: the conjecture.
  whole-order : (b m : Nat) → need δ t ≤ b + m → returned b (steps m) ≡ sort (λ o → max b (cost δ t o)) (successes δ t)
  whole-order b m h = trans (unit-order b m) (cong (sort (λ o → max b (cost δ t o))) (all-reached (b + m) h))

  -- The reference is indeed what the depth-first search returns, each position with its
  -- derivation, when the fuel is enough. Kics.Runtime's `exact` says that it has them all once.
  depth-first : (n : Nat) → need δ t ≤ n → readings (answers (search n δ t)) (λ _ → sound n δ t) ≡ successes δ t
  depth-first n h = trans (search-reads n δ t) (all-reached n h)

  -- From limit 0, the cheapest first, and equal prices from left to right.
  cheapest-first : (m : Nat) → need δ t ≤ m → returned 0 (steps m) ≡ sort (cost δ t) (successes δ t)
  cheapest-first = whole-order 0

  -- From a limit that is enough, the depth-first order, however many rounds follow.
  one-high-limit : (b m : Nat) → need δ t ≤ b → returned b (steps m) ≡ successes δ t
  one-high-limit b m h = trans (whole-order b m (≤-trans (need δ t) b (b + m) h (b≤ b m)))
    (level-sort (λ o → max b (cost δ t o)) b (successes δ t)
      (for-all (λ o → max b (cost δ t o)) (λ { (v , d) → max-low b (price δ t d) (≤-trans (price δ t d) (need δ t) b (price≤need δ t d) h) }) (successes δ t)))
    where
    b≤ : (b m : Nat) → b ≤ b + m
    b≤ zero    m = tt
    b≤ (suc b) m = b≤ b m
