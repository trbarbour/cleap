{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26E, the theorems, for all keys, decisions and guards. The links hold of the same rows
-- as CA19B's first conditions, and the solver gives the same rows in the same order. There is one
-- condition for each position that costs nothing, so conditions and price together are the number
-- of positions. No more keys are compared than by CA19B.
module CA26E.Exact where

open import Kics.Base
open import Kics.Bag using (_≅_ ; to ; from ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Decisions ; decided ; sameID ; _≤_)
open import CA14C.Program
open import CA14C.Paths using (Fits ; FitsC ; same-bit≅ ; and≅)
open import CA15A.Solve using (by-store ; in-order)
open import CA15C.Finite using (size)
open import CA18D.Order using (select-cong)
open import CA18D.Paths using (fits→ ; fits← ; consistent≅)
open import CA18D.Word hiding (known)
import CA18D.Word as W
open import CA19B.Told using (satisfies-++)
open import CA26E.Pairs using (told ; told-right ; solved-by-pairs)
open import CA26E.Linked

private
  two : (f : Bool → Bool → Bool) {a a′ b b′ : Bool} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
  two f refl refl = refl

------------------------------------------------------------------------
-- 1. Only what is decided for each key matters. An earlier position is a decision too.

presets-cong : (n : Nat) (δ ε : Decisions) → ((i : ID) → decided i δ ≡ decided i ε) → (ks : Keys n) (ρ : Bits n) → presets n δ ks ρ ≡ presets n ε ks ρ
presets-cong zero    δ ε e _        _       = refl
presets-cong (suc n) δ ε e (i , is) (b , ρ) = two _&&_ (cong (λ m → preset m b) (e i)) (presets-cong n δ ε e is ρ)

consistent-cong : (n : Nat) (δ ε : Decisions) → ((i : ID) → decided i δ ≡ decided i ε) → (ks : Keys n) (ρ : Bits n) → consistent n δ ks ρ ≡ consistent n ε ks ρ
consistent-cong n δ ε e ks ρ = cong (_&& aliases n ks ρ) (presets-cong n δ ε e ks ρ)

or-else : Maybe Bool → Maybe Bool → Maybe Bool
or-else (just c) m = just c
or-else nothing  m = m

decided-++ : (i : ID) (δ ε : Decisions) → decided i (δ ++ ε) ≡ or-else (decided i δ) (decided i ε)
decided-++ i []            ε = refl
decided-++ i ((j , b) ∷ δ) ε with sameID i j
... | true  = refl
... | false = decided-++ i δ ε

-- The bits that a row has at the representatives
bits-at : (m : Nat) → Bits m → Seen m → Decisions
bits-at m ω []             = []
bits-at m ω ((i , x) ∷ xs) = (i , look m ω x) ∷ bits-at m ω xs

private
  through : (m : Nat) → Bits m → Maybe (Var m) → Maybe Bool
  through m ω nothing  = nothing
  through m ω (just x) = just (look m ω x)

  bits-found : (m : Nat) (ω : Bits m) (i : ID) (xs : Seen m) → decided i (bits-at m ω xs) ≡ through m ω (representative i xs)
  bits-found m ω i []             = refl
  bits-found m ω i ((j , x) ∷ xs) with sameID i j
  ... | true  = refl
  ... | false = bits-found m ω i xs

  bool-ext : (a b : Bool) → (a ≡ true → b ≡ true) → (b ≡ true → a ≡ true) → a ≡ b
  bool-ext true  b f g = sym (f refl)
  bool-ext false true  f g = g refl
  bool-ext false false f g = refl

  -- CA18D's test at the first position, in CA14C's form that adds decisions on the way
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
    there : (m : Maybe Bool) → FitsC m n δ i ks b ρ → at-first m n δ i b ks ρ ≡ true
    there (just c) (q , p) = to-and (from (same-bit≅ c b) q) (yes-test δ p)
      where
      to-and : {x y : Bool} → x ≡ true → y ≡ true → (x && y) ≡ true
      to-and refl e = e
    there nothing  p       = yes-test ((i , b) ∷ δ) p
    here : (m : Maybe Bool) → at-first m n δ i b ks ρ ≡ true → FitsC m n δ i ks b ρ
    here (just c) e = let q = to (and≅ (same-bit c b) _) e in to (same-bit≅ c b) (fst q) , yes-fits δ (snd q)
    here nothing  e = yes-fits ((i , b) ∷ δ) e

------------------------------------------------------------------------
-- 2. The links hold of a row exactly if it is consistent.

private
  over : {n m : Nat} → (Var (suc n) → Var m) → Var n → Var m
  over at x = at (inr x)

links-right : {m : Nat} (n : Nat) (δ : Decisions) (at : Var n → Var m) (seen : Seen m) (ks : Keys n) (ω : Bits m) (ρ : Bits n)
            → ((x : Var n) → look m ω (at x) ≡ look n ρ x) → satisfies m (links n δ at seen ks) ω ≡ consistent n (δ ++ bits-at m ω seen) ks ρ
links-right zero        δ at seen _        ω _       e = refl
links-right {m} (suc n) δ at seen (i , is) ω (b , ρ) e = trans (by (decided i δ) (representative i seen) refl refl) (sym (head n all i b is ρ _ refl))
  where
  all = δ ++ bits-at m ω seen
  rest = links-right n δ (over at) seen is ω ρ (λ x → e (inr x))
  found : (d : Maybe Bool) (r : Maybe (Var m)) → decided i δ ≡ d → representative i seen ≡ r → decided i all ≡ or-else d (through m ω r)
  found d r p q = trans (decided-++ i δ (bits-at m ω seen)) (trans (cong (λ d → or-else d (decided i (bits-at m ω seen))) p)
    (cong (or-else d) (trans (bits-found m ω i seen) (cong (through m ω) q))))
  told-here : (c : Bool) → decided i all ≡ just c → (same-bit c (look m ω (at (inl tt))) && satisfies m (links n δ (over at) seen is) ω) ≡ at-first (decided i all) n all i b is ρ
  told-here c p = trans (two _&&_ (cong (same-bit c) (e (inl tt))) rest) (cong (λ d → at-first d n all i b is ρ) (sym p))
  by : (d : Maybe Bool) (r : Maybe (Var m)) → decided i δ ≡ d → representative i seen ≡ r
     → satisfies m (linksL (lesson d r) n δ at seen i is) ω ≡ at-first (decided i all) n all i b is ρ
  by (just c) r        p q = told-here c (found (just c) r p q)
  by nothing  (just y) p q = told-here (look m ω y) (found nothing (just y) p q)
  by nothing  nothing  p q = trans (links-right n δ (over at) ((i , at (inl tt)) ∷ seen) is ω ρ (λ x → e (inr x)))
    (trans (consistent-cong n (δ ++ ((i , look m ω (at (inl tt))) ∷ bits-at m ω seen)) ((i , b) ∷ all) later is ρ)
      (cong (λ d → at-first d n all i b is ρ) (sym (found nothing nothing p q))))
    where
    -- The new key is open, so it doesn't matter on which side it stands.
    later : (j : ID) → decided j (δ ++ ((i , look m ω (at (inl tt))) ∷ bits-at m ω seen)) ≡ decided j ((i , b) ∷ all)
    later j = trans (decided-++ j δ _) (trans (cong (λ c → or-else (decided j δ) (decided j ((i , c) ∷ bits-at m ω seen))) (e (inl tt))) (go (sameID j i) refl))
      where
      go : (s : Bool) → sameID j i ≡ s → or-else (decided j δ) (decided j ((i , b) ∷ bits-at m ω seen)) ≡ decided j ((i , b) ∷ all)
      go s h with sameID j i | sameID-sound j i
      ... | true  | same = trans (cong (λ d → or-else d (just b)) (trans (cong (λ j → decided j δ) (same refl)) p)) refl
      ... | false | _    = sym (decided-++ j δ (bits-at m ω seen))

private
  nothing-more : (δ : Decisions) → (i : ID) → decided i (δ ++ []) ≡ decided i δ
  nothing-more δ i = trans (decided-++ i δ []) (alone (decided i δ))
    where
    alone : (d : Maybe Bool) → or-else d nothing ≡ d
    alone (just _) = refl
    alone nothing  = refl

linked-right : (n : Nat) (δ : Decisions) (ks : Keys n) (ρ : Bits n) → satisfies n (linked n δ ks) ρ ≡ consistent n δ ks ρ
linked-right n δ ks ρ = trans (links-right n δ (λ x → x) [] ks ρ ρ (λ _ → refl)) (consistent-cong n (δ ++ []) δ (nothing-more δ) ks ρ)

same-models : (n : Nat) (δ : Decisions) (ks : Keys n) (ρ : Bits n) → satisfies n (linked n δ ks) ρ ≡ satisfies n (told n δ ks) ρ
same-models n δ ks ρ = trans (linked-right n δ ks ρ) (sym (told-right n δ ks ρ))

-- The rows, in the same order
same-rows : (n : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) → solved-by-links n δ ks gs ≡ solved-by-pairs n δ ks gs
same-rows n δ ks gs = trans (in-order n (linked n δ ks ++ gs)) (trans
  (select-cong (λ ρ → trans (satisfies-++ n (linked n δ ks) gs ρ) (trans (cong (_&& satisfies n gs ρ) (same-models n δ ks ρ)) (sym (satisfies-++ n (told n δ ks) gs ρ)))) (rows n))
  (sym (in-order n (told n δ ks ++ gs))))

------------------------------------------------------------------------
-- 3. How many conditions. The keys that cost a unit are those that `need` counts.

private
  is-some : {A : Set} → Maybe A → Bool
  is-some (just _) = true
  is-some nothing  = false

  settled : {m : Nat} → Decisions → Seen m → ID → Bool
  settled δ seen j = shut δ j || is-some (representative j seen)

  settled-more : {m : Nat} (δ : Decisions) (seen : Seen m) (i : ID) (x : Var m) (j : ID) → settled δ ((i , x) ∷ seen) j ≡ (sameID j i || settled δ seen j)
  settled-more δ seen i x j = go (shut δ j) (sameID j i)
    where
    go : (d s : Bool) → (d || is-some (if-same s x (representative j seen))) ≡ (s || (d || is-some (representative j seen)))
    go true  true  = refl
    go true  false = refl
    go false true  = refl
    go false false = refl

  one-later : (a b : Nat) → a + suc b ≡ suc (a + b)
  one-later zero    b = refl
  one-later (suc a) b = cong suc (one-later a b)

  links-count : {m : Nat} (n : Nat) (δ : Decisions) (at : Var n → Var m) (seen : Seen m) (ks : Keys n)
              → size (links n δ at seen ks) + length (open-keys n (settled δ seen) ks) ≡ n
  links-count zero    δ at seen _        = refl
  links-count (suc n) δ at seen (i , is) = by (decided i δ) (representative i seen) refl refl
    where
    s = settled δ seen
    s-is : {d : Maybe Bool} {r : Maybe (Var _)} → decided i δ ≡ d → representative i seen ≡ r → s i ≡ (W.known d || is-some r)
    s-is {d} p q = trans (cong (λ d → W.known d || is-some (representative i seen)) p) (cong (λ r → W.known d || is-some r) q)
    by : (d : Maybe Bool) (r : Maybe (Var _)) → decided i δ ≡ d → representative i seen ≡ r
       → size (linksL (lesson d r) n δ at seen i is) + length (open-keysC (s i) n s i is) ≡ suc n
    by (just c) r        p q = trans (cong (λ b → suc (size (links n δ (over at) seen is) + length (open-keysC b n s i is))) (s-is p q)) (cong suc (links-count n δ (over at) seen is))
    by nothing  (just y) p q = trans (cong (λ b → suc (size (links n δ (over at) seen is) + length (open-keysC b n s i is))) (s-is p q)) (cong suc (links-count n δ (over at) seen is))
    by nothing  nothing  p q = trans (cong (λ b → size (links n δ (over at) more is) + length (open-keysC b n s i is)) (s-is p q))
      (trans (one-later (size (links n δ (over at) more is)) _) (cong suc (trans
        (cong (λ ks → size (links n δ (over at) more is) + length ks) (sym (open-keys-cong n _ _ (settled-more δ seen i (at (inl tt))) is)))
        (links-count n δ (over at) more is))))
      where more = (i , at (inl tt)) ∷ seen

  no-more : (b : Bool) → (b || false) ≡ b
  no-more true  = refl
  no-more false = refl

-- A position costs a unit, or it brings one condition.
conditions : (n : Nat) (δ : Decisions) (ks : Keys n) → size (linked n δ ks) + need n δ ks ≡ n
conditions n δ ks = trans (cong (λ js → size (linked n δ ks) + length js) (open-keys-cong n _ _ (λ j → sym (no-more (shut δ j))) ks)) (links-count n δ (λ x → x) [] ks)

------------------------------------------------------------------------
-- 4. How many comparisons: at most one for each pair of positions, which CA19B always needs

private
  ≤-same : (a : Nat) → a ≤ a
  ≤-same zero    = tt
  ≤-same (suc a) = ≤-same a

  ≤-trans : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
  ≤-trans zero    b       c       p q = tt
  ≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q

  ≤-suc : (a : Nat) → a ≤ suc a
  ≤-suc zero    = tt
  ≤-suc (suc a) = ≤-suc a

  ≤-more : (k b c : Nat) → b ≤ c → b ≤ k + c
  ≤-more zero    b c p = p
  ≤-more (suc k) b c p = ≤-trans b (k + c) (suc (k + c)) (≤-more k b c p) (≤-suc (k + c))

  both : (a b c d : Nat) → a ≤ c → b ≤ d → a + b ≤ c + d
  both zero    b c       d p q = ≤-more c b d q
  both (suc a) b (suc c) d p q = both a b c d p q

  steps-≤ : {m : Nat} (i : ID) (seen : Seen m) → steps i seen ≤ size seen
  steps-≤ i []             = tt
  steps-≤ i ((j , _) ∷ xs) with sameID i j
  ... | true  = tt
  ... | false = steps-≤ i xs

  -- Each of n positions with those before it, if z came before all of them
  before : Nat → Nat → Nat
  before zero    z = 0
  before (suc n) z = z + before n (suc z)

  before-suc : (n z : Nat) → before n (suc z) ≡ n + before n z
  before-suc zero    z = refl
  before-suc (suc n) z = cong suc (trans (cong (z +_) (before-suc n (suc z))) (swap z n (before n (suc z))))
    where
    swap : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
    swap zero    b c = refl
    swap (suc a) b c = trans (cong suc (swap a b c)) (sym (one-later b (a + c)))

  before-pairs : (n : Nat) → before n 0 ≡ pairs n
  before-pairs zero    = refl
  before-pairs (suc n) = trans (before-suc n 0) (cong (n +_) (before-pairs n))

  wider : (n z : Nat) → before n z ≤ before n (suc z)
  wider n z = subst (before n z ≤_) (sym (before-suc n z)) (≤-more n (before n z) (before n z) (≤-same (before n z)))

  below : {m : Nat} (n : Nat) (δ : Decisions) (at : Var n → Var m) (seen : Seen m) (ks : Keys n) → comparisons n δ at seen ks ≤ before n (size seen)
  below zero    δ at seen _        = tt
  below (suc n) δ at seen (i , is) = by (lesson (decided i δ) (representative i seen))
    where
    z = size seen
    rest : comparisons n δ (over at) seen is ≤ before n (suc z)
    rest = ≤-trans (comparisons n δ (over at) seen is) (before n z) (before n (suc z)) (below n δ (over at) seen is) (wider n z)
    by : (l : Lesson _) → comparisonsL l n δ at seen i is ≤ z + before n (suc z)
    by (known c) = ≤-more z (comparisons n δ (over at) seen is) (before n (suc z)) rest
    by (link y)  = both (steps i seen) (comparisons n δ (over at) seen is) z (before n (suc z)) (steps-≤ i seen) rest
    by new       = both (steps i seen) (comparisons n δ (over at) ((i , at (inl tt)) ∷ seen) is) z (before n (suc z)) (steps-≤ i seen) (below n δ (over at) ((i , at (inl tt)) ∷ seen) is)

compared-≤ : (n : Nat) (δ : Decisions) (ks : Keys n) → compared n δ ks ≤ pairs n
compared-≤ n δ ks = subst (compared n δ ks ≤_) (before-pairs n) (below n δ (λ x → x) [] ks)
