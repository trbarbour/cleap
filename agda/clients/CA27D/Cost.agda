{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27D, what the index costs, as counts of the definitions: bits of names compared, writes,
-- and nodes and bits kept. The pass asks once for each position and writes once for each different
-- open key. No count depends on how large a name is as a number, only on how many bits it has.
module CA27D.Cost where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Decisions ; decided ; sameID ; _≤_ ; ≤-refl ; ≤-suc ; mapMaybe)
open import CA10C.Polynomials using (+-suc ; +-assoc ; +-comm)
open import CA10D.Agreement using (newest)
open import CA10E.Budgets using (≤-trans)
open import CA11C.Agreement using (at-put)
open import CA11C.Compressed using (Trie ; leaf ; node ; at ; put ; putM ; Meet ; same ; beyond ; inside ; apart ; meet)
open import CA11C.Size using (nodes ; bits ; put-nodes ; put-bits ; +-mono) renaming (length to long)
open import CA14C.Program using (Keys ; Var ; Term ; bit)
open import CA18D.Word using (length ; open-keys ; open-keysC ; open-keys-cong ; shut ; need)
open import CA27D.Exact using (decisions-right)
open import CA27D.Index
open import Agda.Builtin.Nat using (_*_)

private variable
  V : Set
  m : Nat

------------------------------------------------------------------------
-- 1. One question to a trie, and one write

-- Steps of `meet` along one label: a step for each shared bit, and one that ends it
meets : ID → ID → Nat
meets (false ∷ w) (false ∷ i) = suc (meets w i)
meets (true ∷ w)  (true ∷ i)  = suc (meets w i)
meets _           _           = 1

compared  : Trie V → ID → Nat
comparedM : Meet → Trie V → Trie V → Nat
compared leaf           i = 0
compared (node w _ l r) i = meets w i + comparedM (meet w i) l r
comparedM (beyond false i) l r = compared l i
comparedM (beyond true i)  l r = compared r i
comparedM _                l r = 0

-- Steps of `common`, which a write takes to copy the shared bits if it parts a label from the key. It goes
-- through the same bits as `meet` once more, and through one that ends it.
copied  : Trie V → ID → Nat
copiedM : Meet → ID → ID → Trie V → Trie V → Nat
copied leaf           i = 0
copied (node w _ l r) i = copiedM (meet w i) w i l r
copiedM (beyond false j) w i l r = copied l j
copiedM (beyond true j)  w i l r = copied r j
copiedM (apart _ _ _)    w i l r = meets w i
copiedM _                w i l r = 0

written : Trie V → ID → Nat
written T i = compared T i + copied T i

-- The nodes that a write makes. All others are shared with the old trie.
made  : ID → Trie V → Nat
madeM : Meet → Trie V → Trie V → Nat
made i leaf           = 1
made i (node w _ l r) = madeM (meet w i) l r
madeM same             l r = 1
madeM (beyond false i) l r = suc (made i l)
madeM (beyond true i)  l r = suc (made i r)
madeM (inside _ _)     l r = 2
madeM (apart _ _ _)    l r = 3

-- The name's own bits bound both, however many names the trie has.
compared-≤ : (T : Trie V) (i : ID) → compared T i ≤ suc (long i)
compared-≤ leaf           i = tt
compared-≤ (node w _ l r) i = along w i
  where
  along : (w i : ID) → meets w i + comparedM (meet w i) l r ≤ suc (long i)
  along []          []          = tt
  along []          (false ∷ i) = compared-≤ l i
  along []          (true ∷ i)  = compared-≤ r i
  along (false ∷ w) []          = tt
  along (true ∷ w)  []          = tt
  along (false ∷ w) (false ∷ i) = along w i
  along (true ∷ w)  (true ∷ i)  = along w i
  along (false ∷ w) (true ∷ i)  = tt
  along (true ∷ w)  (false ∷ i) = tt

private
  rest : Meet → Nat
  rest (beyond _ j) = long j
  rest _            = 0

  rest-shorter : (w i : ID) → rest (meet w i) ≤ long i
  rest-shorter []          []          = tt
  rest-shorter []          (b ∷ i)     = ≤-suc (long i) (long i) (≤-refl (long i))
  rest-shorter (false ∷ w) []          = tt
  rest-shorter (true ∷ w)  []          = tt
  rest-shorter (false ∷ w) (false ∷ i) = ≤-suc (rest (meet w i)) (long i) (rest-shorter w i)
  rest-shorter (true ∷ w)  (true ∷ i)  = ≤-suc (rest (meet w i)) (long i) (rest-shorter w i)
  rest-shorter (false ∷ w) (true ∷ i)  = tt
  rest-shorter (true ∷ w)  (false ∷ i) = tt

  if-apart : Meet → Nat → Nat
  if-apart (apart _ _ _) n = n
  if-apart _             n = 0

  one-more : (M : Meet) (n k : Nat) → if-apart M n ≤ k → if-apart M (suc n) ≤ suc k
  one-more same          n k h = tt
  one-more (beyond _ _)  n k h = tt
  one-more (inside _ _)  n k h = tt
  one-more (apart _ _ _) n k h = h

  before-end : (w i : ID) → if-apart (meet w i) (meets w i) ≤ long i
  before-end []          []          = tt
  before-end []          (b ∷ i)     = tt
  before-end (false ∷ w) []          = tt
  before-end (true ∷ w)  []          = tt
  before-end (false ∷ w) (false ∷ i) = one-more (meet w i) (meets w i) (long i) (before-end w i)
  before-end (true ∷ w)  (true ∷ i)  = one-more (meet w i) (meets w i) (long i) (before-end w i)
  before-end (false ∷ w) (true ∷ i)  = tt
  before-end (true ∷ w)  (false ∷ i) = tt

copied-≤ : (T : Trie V) (i : ID) → copied T i ≤ long i
copied-≤ leaf           i = tt
copied-≤ (node w _ l r) i = by (meet w i) refl
  where
  by : (M : Meet) → meet w i ≡ M → copiedM M w i l r ≤ long i
  by same             e = tt
  by (inside _ _)     e = tt
  by (beyond false j) e = ≤-trans (copied l j) (long j) (long i) (copied-≤ l j) (subst (λ M → rest M ≤ long i) e (rest-shorter w i))
  by (beyond true j)  e = ≤-trans (copied r j) (long j) (long i) (copied-≤ r j) (subst (λ M → rest M ≤ long i) e (rest-shorter w i))
  by (apart b u j)    e = subst (λ M → if-apart M (meets w i) ≤ long i) e (before-end w i)

written-≤ : (T : Trie V) (i : ID) → written T i ≤ suc (long i) + long i
written-≤ T i = +-mono (compared T i) (suc (long i)) (copied T i) (long i) (compared-≤ T i) (copied-≤ T i)

made-≤ : (i : ID) (T : Trie V) → made i T ≤ 2 + long i
made-≤ i leaf           = tt
made-≤ i (node w _ l r) = along w i
  where
  along : (w i : ID) → madeM (meet w i) l r ≤ 2 + long i
  along []          []          = tt
  along []          (false ∷ i) = made-≤ i l
  along []          (true ∷ i)  = made-≤ i r
  along (false ∷ w) []          = tt
  along (true ∷ w)  []          = tt
  along (false ∷ w) (false ∷ i) = ≤-suc (madeM (meet w i) l r) (2 + long i) (along w i)
  along (true ∷ w)  (true ∷ i)  = ≤-suc (madeM (meet w i) l r) (2 + long i) (along w i)
  along (false ∷ w) (true ∷ i)  = tt
  along (true ∷ w)  (false ∷ i) = tt

------------------------------------------------------------------------
-- 2. The whole pass. `f` says what one position costs, by the index's answer, the key and the index.

spent : (Maybe (Term m) → ID → Index m → Nat) → (n : Nat) → (Var n → Var m) → Index m → Keys n → Nat
spent f zero    to T _        = 0
spent f (suc n) to T (i , is) = f (at T i) i T + spent f n (λ x → to (inr x)) (learn (at T i) i (to (inl tt)) T) is

-- Only a key that isn't there yet costs something.
if-new : (ID → Index m → Nat) → Maybe (Term m) → ID → Index m → Nat
if-new g (just _) i T = 0
if-new g nothing  i T = g i T

-- Steps along the bits of names by the questions and by the writes, the writes, and the nodes that they make
asking writing writes making : (n : Nat) → Decisions → Keys n → Nat
asking  n δ ks = spent (λ _ i T → compared T i) n (λ x → x) (decisions δ) ks
writing n δ ks = spent (if-new (λ i T → written T i)) n (λ x → x) (decisions δ) ks
writes  n δ ks = spent (if-new (λ _ _ → 1)) n (λ x → x) (decisions δ) ks
making  n δ ks = spent (if-new (λ i T → made i T)) n (λ x → x) (decisions δ) ks

total : (ID → Nat) → List ID → Nat
total g []       = 0
total g (i ∷ is) = g i + total g is

each-key : (n : Nat) → Keys n → List ID
each-key zero    _        = []
each-key (suc n) (i , is) = i ∷ each-key n is

private
  spent-≤ : (f g : Maybe (Term m) → ID → Index m → Nat) → ((r : Maybe (Term m)) (i : ID) (T : Index m) → f r i T ≤ g r i T)
          → (n : Nat) (to : Var n → Var m) (T : Index m) (ks : Keys n) → spent f n to T ks ≤ spent g n to T ks
  spent-≤ f g p zero    to T _        = tt
  spent-≤ f g p (suc n) to T (i , is) = +-mono (f (at T i) i T) (g (at T i) i T) _ _ (p (at T i) i T) (spent-≤ f g p n _ _ is)

  spent-all : (g : ID → Nat) (n : Nat) (to : Var n → Var m) (T : Index m) (ks : Keys n) → spent (λ _ i _ → g i) n to T ks ≡ total g (each-key n ks)
  spent-all g zero    to T _        = refl
  spent-all g (suc n) to T (i , is) = cong (g i +_) (spent-all g n _ _ is)

  is-some : {A : Set} → Maybe A → Bool
  is-some (just _) = true
  is-some nothing  = false

  held : Index m → ID → Bool
  held T i = is-some (at T i)

  held-more : (T : Index m) (i : ID) (t : Term m) (j : ID) → held (put i t T) j ≡ (sameID j i || held T j)
  held-more T i t j rewrite at-put i t T j with sameID j i
  ... | true  = refl
  ... | false = refl

  -- The new keys are the open ones, each at its first position.
  spent-new : (g : ID → Nat) (n : Nat) (to : Var n → Var m) (T : Index m) (ks : Keys n) → spent (if-new (λ i _ → g i)) n to T ks ≡ total g (open-keys n (held T) ks)
  spent-new g zero    to T _        = refl
  spent-new {m} g (suc n) to T (i , is) = go (at T i)
    where
    go : (r : Maybe (Term m)) → if-new (λ i _ → g i) r i T + spent (if-new (λ i _ → g i)) n (λ x → to (inr x)) (learn r i (to (inl tt)) T) is
                              ≡ total g (open-keysC (is-some r) n (held T) i is)
    go (just _) = spent-new g n _ T is
    go nothing  = cong (g i +_) (trans (spent-new g n _ (put i (Term.var (to (inl tt))) T) is) (cong (total g) (open-keys-cong n _ _ (held-more T i _) is)))

  held-decided : (δ : Decisions) (i : ID) → held (decisions {m} δ) i ≡ shut δ i
  held-decided δ i = trans (cong is-some (decisions-right δ i)) (go (decided i δ))
    where
    go : (d : Maybe Bool) → is-some (mapMaybe (bit {m}) d) ≡ CA18D.Word.known d
    go (just _) = refl
    go nothing  = refl

  open-from : (n : Nat) (δ : Decisions) (ks : Keys n) → open-keys n (held (decisions {m} δ)) ks ≡ open-keys n (shut δ) ks
  open-from n δ ks = open-keys-cong n _ _ (held-decided δ) ks

  total-one : (is : List ID) → total (λ _ → 1) is ≡ length is
  total-one []       = refl
  total-one (_ ∷ is) = cong suc (total-one is)

-- ONE WRITE FOR EACH DIFFERENT OPEN KEY, which is also what the draws cost
writes-exact : (n : Nat) (δ : Decisions) (ks : Keys n) → writes n δ ks ≡ need n δ ks
writes-exact n δ ks = trans (spent-new (λ _ → 1) n (λ x → x) (decisions δ) ks) (trans (total-one _) (cong length (open-from n δ ks)))

-- What is compared: at most the bits of each name and one more, once for each position. A write
-- compares as much once more, and may copy the shared bits.
asking-≤ : (n : Nat) (δ : Decisions) (ks : Keys n) → asking n δ ks ≤ total (λ i → suc (long i)) (each-key n ks)
asking-≤ n δ ks = subst (asking n δ ks ≤_) (spent-all (λ i → suc (long i)) n (λ x → x) (decisions δ) ks)
  (spent-≤ _ _ (λ _ i T → compared-≤ T i) n (λ x → x) (decisions δ) ks)

private
  new-≤ : (f : ID → Index m → Nat) (g : ID → Nat) → ((i : ID) (T : Index m) → f i T ≤ g i) → (r : Maybe (Term m)) (i : ID) (T : Index m) → if-new f r i T ≤ if-new (λ i _ → g i) r i T
  new-≤ f g p (just _) i T = tt
  new-≤ f g p nothing  i T = p i T

  by-new : (f : {m : Nat} → ID → Index m → Nat) (g : ID → Nat) → ({m : Nat} (i : ID) (T : Index m) → f i T ≤ g i)
         → (n : Nat) (δ : Decisions) (ks : Keys n) → spent (if-new f) n (λ x → x) (decisions δ) ks ≤ total g (open-keys n (shut δ) ks)
  by-new f g p n δ ks = subst (spent (if-new f) n (λ x → x) (decisions δ) ks ≤_) (trans (spent-new g n (λ x → x) (decisions δ) ks) (cong (total g) (open-from n δ ks)))
    (spent-≤ (if-new f) (if-new (λ i _ → g i)) (new-≤ f g p) n (λ x → x) (decisions δ) ks)

writing-≤ : (n : Nat) (δ : Decisions) (ks : Keys n) → writing n δ ks ≤ total (λ i → suc (long i) + long i) (open-keys n (shut δ) ks)
writing-≤ = by-new (λ i T → written T i) (λ i → suc (long i) + long i) (λ i T → written-≤ T i)

making-≤ : (n : Nat) (δ : Decisions) (ks : Keys n) → making n δ ks ≤ total (λ i → 2 + long i) (open-keys n (shut δ) ks)
making-≤ = by-new (λ i T → made i T) (λ i → 2 + long i) (λ i T → made-≤ i T)

------------------------------------------------------------------------
-- 3. What is kept, by any measure that a write raises by at most `g` of the key

names : Decisions → List ID
names []            = []
names ((i , _) ∷ δ) = i ∷ names δ

private
  module Kept (μ : {m : Nat} → Index m → Nat) (g : ID → Nat) (empty : {m : Nat} → μ {m} leaf ≡ 0)
              (raised : {m : Nat} (i : ID) (t : Term m) (T : Index m) → μ (put i t T) ≤ g i + μ T) where

    from-decisions : (δ : Decisions) → μ (decisions {m} δ) ≤ total g (names δ)
    from-decisions {m} []            = subst (_≤ 0) (sym (empty {m})) tt
    from-decisions {m} ((i , b) ∷ δ) = ≤-trans (μ (put i (bit {m} b) (decisions δ))) (g i + μ (decisions {m} δ)) (g i + total g (names δ))
      (raised i (bit b) (decisions δ)) (+-mono (g i) (g i) (μ (decisions {m} δ)) (total g (names δ)) (≤-refl (g i)) (from-decisions {m} δ))

    by-pass : (n : Nat) (to : Var n → Var m) (T : Index m) (ks : Keys n) → μ (snd (pass n to T ks)) ≤ spent (if-new (λ i _ → g i)) n to T ks + μ T
    by-pass zero    to T _        = ≤-refl (μ T)
    by-pass {m} (suc n) to T (i , is) = go (at T i)
      where
      S : Index m → Nat
      S T = spent (if-new (λ i _ → g i)) n (λ x → to (inr x)) T is
      go : (r : Maybe (Term m)) → μ (snd (passC r n to T i is)) ≤ if-new (λ i _ → g i) r i T + S (learn r i (to (inl tt)) T) + μ T
      go (just _) = by-pass n _ T is
      go nothing  = ≤-trans (μ (snd (pass n (λ x → to (inr x)) T′ is))) (S T′ + μ T′) (g i + S T′ + μ T) (by-pass n (λ x → to (inr x)) T′ is)
        (subst (S T′ + μ T′ ≤_) moved (+-mono (S T′) (S T′) (μ T′) (g i + μ T) (≤-refl (S T′)) (raised i _ T)))
        where
        T′ = learn nothing i (to (inl tt)) T
        moved : S T′ + (g i + μ T) ≡ g i + S T′ + μ T
        moved = trans (sym (+-assoc (S T′) (g i) (μ T))) (cong (_+ μ T) (+-comm (S T′) (g i)))

    kept : (n : Nat) (δ : Decisions) (ks : Keys n) → μ (index n δ ks) ≤ total g (open-keys n (shut δ) ks) + total g (names δ)
    kept n δ ks = ≤-trans (μ (index n δ ks)) (new + μ (decisions {n} δ)) (total g (open-keys n (shut δ) ks) + total g (names δ)) (by-pass n (λ x → x) (decisions δ) ks)
      (subst (λ k → new + μ (decisions {n} δ) ≤ k + total g (names δ)) (trans (spent-new g n (λ x → x) (decisions δ) ks) (cong (total g) (open-from n δ ks)))
        (+-mono new new (μ (decisions {n} δ)) (total g (names δ)) (≤-refl new) (from-decisions δ)))
      where new = spent (if-new (λ i _ → g i)) n (λ x → x) (decisions δ) ks

-- Two nodes for each different open key and each decision, however long the names are
nodes-≤ : (n : Nat) (δ : Decisions) (ks : Keys n) → nodes (index n δ ks) ≤ total (λ _ → 2) (open-keys n (shut δ) ks) + total (λ _ → 2) (names δ)
nodes-≤ = Kept.kept nodes (λ _ → 2) refl put-nodes

-- The labels together are no longer than these names.
bits-≤ : (n : Nat) (δ : Decisions) (ks : Keys n) → bits (index n δ ks) ≤ total long (open-keys n (shut δ) ks) + total long (names δ)
bits-≤ = Kept.kept bits long refl put-bits

------------------------------------------------------------------------
-- 4. In numbers of positions and of different names, if no name has more than L bits

Within : Nat → List ID → Set
Within L []       = ⊤
Within L (i ∷ is) = (long i ≤ L) × Within L is

total-≤ : (L : Nat) (is : List ID) → Within L is → total (λ i → suc (long i)) is ≤ length is * suc L
total-≤ L []       _       = tt
total-≤ L (i ∷ is) (p , q) = +-mono (suc (long i)) (suc L) (total (λ i → suc (long i)) is) (length is * suc L) p (total-≤ L is q)

private
  each-length : (n : Nat) (ks : Keys n) → length (each-key n ks) ≡ n
  each-length zero    _        = refl
  each-length (suc n) (_ , is) = cong suc (each-length n is)

asking-within : (L n : Nat) (δ : Decisions) (ks : Keys n) → Within L (each-key n ks) → asking n δ ks ≤ n * suc L
asking-within L n δ ks w = ≤-trans (asking n δ ks) _ (n * suc L) (asking-≤ n δ ks)
  (subst (λ k → total (λ i → suc (long i)) (each-key n ks) ≤ k * suc L) (each-length n ks) (total-≤ L (each-key n ks) w))

------------------------------------------------------------------------
-- 5. A position brings one condition or it is a write.

conditions : (n : Nat) (δ : Decisions) (ks : Keys n) → length (indexed n δ ks) + writes n δ ks ≡ n
conditions n δ ks = go n (λ x → x) (decisions δ) ks
  where
  go : {m : Nat} (n : Nat) (to : Var n → Var m) (T : Index m) (ks : Keys n) → length (fst (pass n to T ks)) + spent (if-new (λ _ _ → 1)) n to T ks ≡ n
  go zero    to T _        = refl
  go {m} (suc n) to T (i , is) = by (at T i)
    where
    by : (r : Maybe (Term m)) → length (fst (passC r n to T i is)) + (if-new (λ _ _ → 1) r i T + spent (if-new (λ _ _ → 1)) n (λ x → to (inr x)) (learn r i (to (inl tt)) T) is) ≡ suc n
    by (just _) = cong suc (go n _ T is)
    by nothing  = trans (+-suc (length (fst (pass n (λ x → to (inr x)) (learn nothing i (to (inl tt)) T) is))) _) (cong suc (go n _ _ is))
