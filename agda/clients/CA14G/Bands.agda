{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14G, the account that both searches are held to. No machine is here. `defer`
-- lists the open choices that a limit leaves, from left to right. `band n g` has the
-- answers that a limit of n + g + 1 adds to one of n. What is found below the choices
-- that wait is exactly that, in the same order, and the choices that wait then are those
-- that the higher limit leaves from the root.
module CA14G.Bands where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA10E.Budgets using (≤-trans)
open import CA11E.Price using (price; priceC; searched-priced; admitted; ≤-prop)
open import CA10E.Fuel using (searched)
open import CA11F.Machine using (Item; item)
open import CA11F.Meaning using (++-assoc; ++-[]; rest)
open import CA14G.Machine using (Waiting; waits; module Keep)
open Keep using (finished)

private variable
  A : Set
  v : A

------------------------------------------------------------------------
-- What a limit leaves

defer  : Nat → Decisions → Tree A → List (Waiting A)
deferC : Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → List (Waiting A)
defer n δ (ret _)        = []
defer n δ (choice i l r) = deferC (decided i δ) n δ i l r
defer n δ fail           = []
deferC (just false) n       δ i l r = defer n δ l
deferC (just true)  n       δ i l r = defer n δ r
deferC nothing      zero    δ i l r = waits δ i l r ∷ []
deferC nothing      (suc n) δ i l r = defer n ((i , false) ∷ δ) l ++ defer n ((i , true) ∷ δ) r

finished-++ : (us ws : List (Waiting A)) → finished (us ++ ws) ≡ both (finished us) (finished ws)
finished-++ []       ws = refl
finished-++ (_ ∷ _)  ws = refl

-- Nothing waits exactly when the search is exhausted.
same-status  : (n : Nat) (δ : Decisions) (t : Tree A) → finished (defer n δ t) ≡ status (search n δ t)
same-statusC : (d : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → finished (deferC d n δ i l r) ≡ status (searchC d n δ i l r)
same-status n δ (ret _)        = refl
same-status n δ (choice i l r) = same-statusC (decided i δ) n δ i l r
same-status n δ fail           = refl
same-statusC (just false) n       δ i l r = same-status n δ l
same-statusC (just true)  n       δ i l r = same-status n δ r
same-statusC nothing      zero    δ i l r = refl
same-statusC nothing      (suc n) δ i l r =
  trans (finished-++ (defer n _ l) (defer n _ r)) (cong₂ both (same-status n _ l) (same-status n _ r))
  where
  cong₂ : {B C D : Set} (f : B → C → D) {a b : B} {c d : C} → a ≡ b → c ≡ d → f a c ≡ f b d
  cong₂ f refl refl = refl

------------------------------------------------------------------------
-- What a higher limit adds, found from the root

band  : (n g : Nat) → Decisions → Tree A → List A
bandC : Maybe Bool → (n g : Nat) → Decisions → ID → Tree A → Tree A → List A
band n g δ (ret _)        = []
band n g δ (choice i l r) = bandC (decided i δ) n g δ i l r
band n g δ fail           = []
bandC (just false) n       g δ i l r = band n g δ l
bandC (just true)  n       g δ i l r = band n g δ r
bandC nothing      zero    g δ i l r = answers (search g ((i , false) ∷ δ) l) ++ answers (search g ((i , true) ∷ δ) r)
bandC nothing      (suc n) g δ i l r = band n g ((i , false) ∷ δ) l ++ band n g ((i , true) ∷ δ) r

-- The items of the next round, from left to right.
sides : Nat → List (Waiting A) → List (Item A)
sides g []                   = []
sides g (waits δ i l r ∷ ws) = item g ((i , false) ∷ δ) l ∷ item g ((i , true) ∷ δ) r ∷ sides g ws

sides-++ : (g : Nat) (us ws : List (Waiting A)) → sides g (us ++ ws) ≡ sides g us ++ sides g ws
sides-++ g []                   ws = refl
sides-++ g (waits δ i l r ∷ us) ws = cong (λ k → item g _ l ∷ item g _ r ∷ k) (sides-++ g us ws)

found : List (Item A) → List A
found k = answers (rest k)

found-++ : (j k : List (Item A)) → found (j ++ k) ≡ found j ++ found k
found-++ []               k = refl
found-++ (item n δ t ∷ j) k = trans (cong (answers (search n δ t) ++_) (found-++ j k)) (sym (++-assoc (answers (search n δ t)) _ _))

private
  _⊹_ : {xs ys us ws : List A} → xs ≡ us → ys ≡ ws → xs ++ ys ≡ us ++ ws
  refl ⊹ refl = refl

-- Going on from what waits finds what beginning again adds, in the same order.
below  : (n g : Nat) (δ : Decisions) (t : Tree A) → found (sides g (defer n δ t)) ≡ band n g δ t
belowC : (d : Maybe Bool) (n g : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → found (sides g (deferC d n δ i l r)) ≡ bandC d n g δ i l r
below n g δ (ret _)        = refl
below n g δ (choice i l r) = belowC (decided i δ) n g δ i l r
below n g δ fail           = refl
belowC (just false) n       g δ i l r = below n g δ l
belowC (just true)  n       g δ i l r = below n g δ r
belowC nothing      zero    g δ i l r = cong (answers (search g _ l) ++_) (++-[] (answers (search g _ r)))
belowC nothing      (suc n) g δ i l r =
  trans (cong found (sides-++ g (defer n _ l) (defer n _ r)))
    (trans (found-++ (sides g (defer n _ l)) (sides g (defer n _ r))) (below n g _ l ⊹ below n g _ r))

------------------------------------------------------------------------
-- What waits after the next round

left-by : List (Item A) → List (Waiting A)
left-by []               = []
left-by (item n δ t ∷ k) = defer n δ t ++ left-by k

left-by-++ : (j k : List (Item A)) → left-by (j ++ k) ≡ left-by j ++ left-by k
left-by-++ []               k = refl
left-by-++ (item n δ t ∷ j) k = trans (cong (defer n δ t ++_) (left-by-++ j k)) (sym (++-assoc (defer n δ t) _ _))

deeper  : (n g : Nat) (δ : Decisions) (t : Tree A) → left-by (sides g (defer n δ t)) ≡ defer (n + suc g) δ t
deeperC : (d : Maybe Bool) (n g : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → left-by (sides g (deferC d n δ i l r)) ≡ deferC d (n + suc g) δ i l r
deeper n g δ (ret _)        = refl
deeper n g δ (choice i l r) = deeperC (decided i δ) n g δ i l r
deeper n g δ fail           = refl
deeperC (just false) n       g δ i l r = deeper n g δ l
deeperC (just true)  n       g δ i l r = deeper n g δ r
deeperC nothing      zero    g δ i l r = cong (defer g _ l ++_) (++-[] (defer g _ r))
deeperC nothing      (suc n) g δ i l r =
  trans (cong left-by (sides-++ g (defer n _ l) (defer n _ r)))
    (trans (left-by-++ (sides g (defer n _ l)) (sides g (defer n _ r))) (deeper n g _ l ⊹ deeper n g _ r))

------------------------------------------------------------------------
-- Which occurrences a round returns: those whose price is above the old limit and within
-- the new one, each once. A price is CA11E's: the open choices on the way.

Within : {D : Set} → (D → Nat) → Nat → Set
Within {D} p f = Σ D λ d → p d ≤ f

Between : {D : Set} → (D → Nat) → (n m : Nat) → Set
Between {D} p n m = Σ D λ d → (suc n ≤ p d) × (p d ≤ m)

affordable : (f : Nat) (δ : Decisions) (t : Tree A) → v ∈ answers (search f δ t) ≅ Within (price {v = v} δ t) f
affordable f δ t = admitted (searched-priced δ t) f

private
  split : {B C : Set} {P : B ⊎ C → Set} → (Σ B λ b → P (inl b)) ⊎ (Σ C λ c → P (inr c)) ≅ Σ (B ⊎ C) P
  split = iso (λ { (inl (b , p)) → inl b , p ; (inr (c , p)) → inr c , p }) (λ { (inl b , p) → inl (b , p) ; (inr c , p) → inr (c , p) })
              (λ { (inl _) → refl ; (inr _) → refl }) (λ { (inl _ , _) → refl ; (inr _ , _) → refl })

  free : {D : Set} {P : D → Set} → Σ D P ≅ Σ D (λ d → ⊤ × P d)
  free = Σ≅ λ _ → iso (tt ,_) snd (λ _ → refl) (λ _ → refl)

band-prices  : (n g : Nat) (δ : Decisions) (t : Tree A) → v ∈ band n g δ t ≅ Between (price {v = v} δ t) n (n + suc g)
band-pricesC : (d : Maybe Bool) (n g : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → v ∈ bandC d n g δ i l r ≅ Between (priceC {v = v} d δ i l r) n (n + suc g)
band-prices n g δ (ret _)        = iso (λ ()) (λ { (_ , () , _) }) (λ ()) (λ { (_ , () , _) })
band-prices n g δ (choice i l r) = band-pricesC (decided i δ) n g δ i l r
band-prices n g δ fail           = iso (λ ()) (λ { (() , _) }) (λ ()) (λ { (() , _) })
band-pricesC (just false) n       g δ i l r = band-prices n g δ l
band-pricesC (just true)  n       g δ i l r = band-prices n g δ r
band-pricesC nothing      zero    g δ i l r =
  ∈-++ (answers (search g _ l)) ∘≅ ((affordable g _ l ∘≅ free) ⊎≅ (affordable g _ r ∘≅ free)) ∘≅ split
band-pricesC nothing      (suc n) g δ i l r =
  ∈-++ (band n g _ l) ∘≅ (band-prices n g _ l ⊎≅ band-prices n g _ r) ∘≅ split

-- So nothing is returned in two rounds, and nothing is left between them.
private
  parted : (p n m : Nat) → n ≤ m → (p ≤ n) ⊎ ((suc n ≤ p) × (p ≤ m)) ≅ p ≤ m
  parted p n m h = iso go back (λ { (inl a) → low a ; (inr b) → high b }) (λ q → ≤-prop p m _ q)
    where
    go : (p ≤ n) ⊎ ((suc n ≤ p) × (p ≤ m)) → p ≤ m
    go (inl a)       = ≤-trans p n m a h
    go (inr (_ , b)) = b
    which : (p n : Nat) → (p ≤ n) ⊎ (suc n ≤ p)
    which zero    n       = inl tt
    which (suc p) zero    = inr tt
    which (suc p) (suc n) = which p n
    back : p ≤ m → (p ≤ n) ⊎ ((suc n ≤ p) × (p ≤ m))
    back q = sort (which p n)
      where
      sort : (p ≤ n) ⊎ (suc n ≤ p) → (p ≤ n) ⊎ ((suc n ≤ p) × (p ≤ m))
      sort (inl a) = inl a
      sort (inr b) = inr (b , q)
    never : (p n : Nat) → p ≤ n → suc n ≤ p → ⊥
    never (suc p) (suc n) a b = never p n a b
    low : (a : p ≤ n) → back (go (inl a)) ≡ inl a
    low a with which p n
    ... | inl b = cong inl (≤-prop p n b a)
    ... | inr b = ⊥-elim (never p n a b)
    high : (b : (suc n ≤ p) × (p ≤ m)) → back (go (inr b)) ≡ inr b
    high (b , c) with which p n
    ... | inl a  = ⊥-elim (never p n a b)
    ... | inr b′ = cong (λ b → inr (b , c)) (≤-prop (suc n) p b′ b)

  under : {D : Set} (p : D → Nat) (n m : Nat) → n ≤ m → Within p n ⊎ Between p n m ≅ Within p m
  under p n m h = both-in ∘≅ Σ≅ λ d → parted (p d) n m h
    where
    both-in : Within p n ⊎ Between p n m ≅ Σ _ λ d → (p d ≤ n) ⊎ ((suc n ≤ p d) × (p d ≤ m))
    both-in = iso (λ { (inl (d , a)) → d , inl a ; (inr (d , b)) → d , inr b }) (λ { (d , inl a) → inl (d , a) ; (d , inr b) → inr (d , b) })
                  (λ { (inl _) → refl ; (inr _) → refl }) (λ { (_ , inl _) → refl ; (_ , inr _) → refl })

n≤n+ : (n g : Nat) → n ≤ n + g
n≤n+ zero    g = tt
n≤n+ (suc n) g = n≤n+ n g

-- The old answers and the new ones are together those of the higher limit.
together : (n g : Nat) (δ : Decisions) (t : Tree A)
         → v ∈ (answers (search n δ t) ++ band n g δ t) ≅ v ∈ answers (search (n + suc g) δ t)
together n g δ t = ∈-++ (answers (search n δ t)) ∘≅ (affordable n δ t ⊎≅ band-prices n g δ t) ∘≅ under (price δ t) n (n + suc g) (n≤n+ n (suc g)) ∘≅ flip (affordable (n + suc g) δ t)
  where
  flip : {B C : Set} → B ≅ C → C ≅ B
  flip f = iso (from f) (to f) (to-from f) (from-to f)
