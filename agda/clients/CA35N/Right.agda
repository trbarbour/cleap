{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35N, the theorems. Two places have one key just when CA34T's `same-place` finds them the same (1). The pass makes CA34T's
-- list of different places and its references, in the same order, for any list of places and misses (2). So the
-- text is CA34T's, symbol by symbol, and so is all that is read from it (3). A lookup takes at most as many
-- steps as the key has bits, and one, however many places were met, and the index stays as small as its keys (4).
module CA35N.Right where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Decisions ; sameID ; _≤_ ; ≤-refl)
open import CA10C.Polynomials using (+-zero ; +-suc ; +-assoc)
open import CA10D.Agreement using (newest)
open import CA10E.Budgets using (≤-trans)
open import CA11C.Agreement using (at-put)
open import CA11C.Compressed using (Trie ; leaf ; node ; at ; put ; meet ; Meet ; beyond)
open import CA11C.Size using (nodes ; bits ; length ; put-nodes ; put-bits ; +-mono)
open import CA14C.Program using (Keys ; map)
open import CA15E.Assignments using (same-key ; key-itself)
open import CA19D.Commute using (cong₂)
open import CA19B.Plan using (Plan ; Route)
open import CA31I.Place using (Place ; place)
open import CA32I.Saved using (Code ; meaning ; Here)
open import CA33I.Together using (present)
open import CA33T.Many using (Rule)
open import CA34T.Once using (Reference ; Refusal ; signs ; same-place ; without ; distinct ; position ; references-of ; as-shared ; encode ; write-once ; seen)
open import CA34T.Right using (same-place-only ; place-itself)
open import CA35N.Indexed

private
  clash : {X : Set} → true ≡ false → X
  clash ()

  -- Two tests that say yes in the same cases are one test.
  one-test : (a b : Bool) → (a ≡ true → b ≡ true) → (b ≡ true → a ≡ true) → a ≡ b
  one-test true  true  _ _ = refl
  one-test false false _ _ = refl
  one-test true  false f _ = sym (f refl)
  one-test false true  _ g = g refl

------------------------------------------------------------------------
-- 1. THE KEY

private
  tail-same : {b c : Bool} {i j : ID} → _≡_ {A = ID} (b ∷ i) (c ∷ j) → i ≡ j
  tail-same {i = i} e = cong (λ { [] → i ; (_ ∷ k) → k }) e

  head-same : {b c : Bool} {i j : ID} → _≡_ {A = ID} (b ∷ i) (c ∷ j) → b ≡ c
  head-same {b = b} e = cong (λ { [] → b ; (d ∷ _) → d }) e

-- A word and what is behind it can be told from the whole.
spell-same : (bs cs : List Bool) (k l : ID) → spell bs k ≡ spell cs l → (bs ≡ cs) × (k ≡ l)
spell-same []       []       k l e = refl , tail-same e
spell-same []       (c ∷ cs) k l e = clash (sym (head-same e))
spell-same (b ∷ bs) []       k l e = clash (head-same e)
spell-same (b ∷ bs) (c ∷ cs) k l e = cong₂ _∷_ (head-same (tail-same e)) (fst later) , snd later
  where
  later = spell-same bs cs k l (tail-same (tail-same e))

-- The signs say how many names there are.
route-same : (π ρ : Route) → signs π ≡ signs ρ → names π ≡ names ρ → π ≡ ρ
route-same []            []            _ _ = refl
route-same []            (_ ∷ _)       ()
route-same (_ ∷ _)       []            ()
route-same ((i , b) ∷ π) ((j , c) ∷ ρ) s n = cong₂ _∷_ (cong₂ _,_ (fst (spell-same i j (names π) (names ρ) n)) (head-same s))
                                                       (route-same π ρ (tail-same s) (snd (spell-same i j (names π) (names ρ) n)))

module _ {A : Set} {f : Nat} {δ : Decisions} {p : Plan A} where

  key-only : (x y : Place f δ p) → key x ≡ key y → x ≡ y
  key-only (place π bs) (place ρ cs) e = cong₂ place (route-same π ρ (fst S) (snd S)) (fst B)
    where
    B = spell-same bs cs (spell (signs π) (names π)) (spell (signs ρ) (names ρ)) e
    S = spell-same (signs π) (signs ρ) (names π) (names ρ) (snd B)

  key-tells : (x y : Place f δ p) → sameID (key x) (key y) ≡ same-place x y
  key-tells x y = one-test (sameID (key x) (key y)) (same-place x y)
    (λ e → itself (key-only x y (same-key (key x) (key y) e)))
    (λ e → trans (cong (λ z → sameID (key x) (key z)) (sym (same-place-only x y e))) (key-itself (key x)))
    where
    itself : x ≡ y → same-place x y ≡ true
    itself refl = place-itself x

------------------------------------------------------------------------
-- 2. THE PASS

count : {P : Set} → List P → Nat
count []       = 0
count (_ ∷ ds) = suc (count ds)

module _ {P : Set} (same : P → P → Bool) (only : (x y : P) → same x y ≡ true → x ≡ y) (self : (x : P) → same x x ≡ true) where

  -- `ds` are the places that were met. What is new is what is left without them.
  less : List P → List P → List P
  less []       zs = zs
  less (d ∷ ds) zs = less ds (without same d zs)

  private
    drops : (d z : P) (zs : List P) → same d z ≡ true → without same d (z ∷ zs) ≡ without same d zs
    drops d z zs e rewrite e = refl

    keeps : (d z : P) (zs : List P) → same d z ≡ false → without same d (z ∷ zs) ≡ z ∷ without same d zs
    keeps d z zs e rewrite e = refl

    cases : (b : Bool) → (b ≡ true) ⊎ (b ≡ false)
    cases true  = inl refl
    cases false = inr refl

    swap : (d x : P) (zs : List P) → without same d (without same x zs) ≡ without same x (without same d zs)
    swap d x []       = refl
    swap d x (z ∷ zs) = by (cases (same d z)) (cases (same x z))
      where
      go = swap d x zs
      by : (same d z ≡ true) ⊎ (same d z ≡ false) → (same x z ≡ true) ⊎ (same x z ≡ false)
         → without same d (without same x (z ∷ zs)) ≡ without same x (without same d (z ∷ zs))
      by (inl a) (inl b) = trans (cong (without same d) (drops x z zs b)) (trans go (sym (cong (without same x) (drops d z zs a))))
      by (inl a) (inr b) = trans (cong (without same d) (keeps x z zs b)) (trans (drops d z _ a) (trans go (sym (cong (without same x) (drops d z zs a)))))
      by (inr a) (inl b) = trans (cong (without same d) (drops x z zs b)) (trans go (sym (trans (cong (without same x) (keeps d z zs a)) (drops x z _ b))))
      by (inr a) (inr b) = trans (cong (without same d) (keeps x z zs b)) (trans (keeps d z _ a) (trans (cong (z ∷_) go)
        (sym (trans (cong (without same x) (keeps d z zs a)) (keeps x z _ b)))))

    twice : (x : P) (zs : List P) → without same x (without same x zs) ≡ without same x zs
    twice x []       = refl
    twice x (z ∷ zs) = by (cases (same x z))
      where
      by : (same x z ≡ true) ⊎ (same x z ≡ false) → without same x (without same x (z ∷ zs)) ≡ without same x (z ∷ zs)
      by (inl a) = trans (cong (without same x) (drops x z zs a)) (trans (twice x zs) (sym (drops x z zs a)))
      by (inr a) = trans (cong (without same x) (keeps x z zs a)) (trans (keeps x z _ a) (trans (cong (z ∷_) (twice x zs)) (sym (keeps x z zs a))))

    less-swap : (ds : List P) (x : P) (zs : List P) → less ds (without same x zs) ≡ without same x (less ds zs)
    less-swap []       x zs = refl
    less-swap (d ∷ ds) x zs = trans (cong (less ds) (swap d x zs)) (less-swap ds x (without same d zs))

    less-more : (ds : List P) (x : P) (zs : List P) → less (ds ++ (x ∷ [])) zs ≡ without same x (less ds zs)
    less-more []       x zs = refl
    less-more (d ∷ ds) x zs = less-more ds x (without same d zs)

    ------------------------------------------------------------------
    -- Where a place stands, by its number

    turned : (d x : P) → same d x ≡ true → same x d ≡ true
    turned d x e = trans (cong (same x) (only d x e)) (self x)

    first-is : (n : Nat) (d : P) (ds : List P) (x : P) → same x d ≡ true → position same n (d ∷ ds) x ≡ just n
    first-is n d ds x e rewrite e = refl

    first-not : (n : Nat) (d : P) (ds : List P) (x : P) → same x d ≡ false → position same n (d ∷ ds) x ≡ position same (suc n) ds x
    first-not n d ds x e rewrite e = refl

    -- More places behind change nothing for one that was met.
    stays : (n : Nat) (ds es : List P) (x : P) (i : Nat) → position same n ds x ≡ just i → position same n (ds ++ es) x ≡ just i
    stays n (d ∷ ds) es x i e = by (cases (same x d))
      where
      by : (same x d ≡ true) ⊎ (same x d ≡ false) → position same n (d ∷ (ds ++ es)) x ≡ just i
      by (inl a) = trans (first-is n d (ds ++ es) x a) (trans (sym (first-is n d ds x a)) e)
      by (inr a) = trans (first-not n d (ds ++ es) x a) (stays (suc n) ds es x i (trans (sym (first-not n d ds x a)) e))

    -- One that wasn't is looked for behind.
    behind : (n : Nat) (ds es : List P) (x : P) → position same n ds x ≡ nothing → position same n (ds ++ es) x ≡ position same (count ds + n) es x
    behind n []       es x e = refl
    behind n (d ∷ ds) es x e = by (cases (same x d))
      where
      no : {i : Nat} {X : Set} → _≡_ {A = Maybe Nat} (just i) nothing → X
      no ()
      by : (same x d ≡ true) ⊎ (same x d ≡ false) → position same n (d ∷ (ds ++ es)) x ≡ position same (suc (count ds) + n) es x
      by (inl a) = no (trans (sym (first-is n d ds x a)) e)
      by (inr a) = trans (first-not n d (ds ++ es) x a) (trans (behind (suc n) ds es x (trans (sym (first-not n d ds x a)) e))
        (cong (λ k → position same k es x) (+-suc (count ds) n)))

    -- What was met is left out, and a new one isn't.
    left-out : (n : Nat) (ds : List P) (x : P) (i : Nat) (zs : List P) → position same n ds x ≡ just i → less ds (without same x zs) ≡ less ds zs
    left-out n (d ∷ ds) x i zs e = by (cases (same x d))
      where
      by : (same x d ≡ true) ⊎ (same x d ≡ false) → less ds (without same d (without same x zs)) ≡ less ds (without same d zs)
      by (inl a) = cong (less ds) (trans (cong (λ y → without same d (without same y zs)) (only x d a)) (twice d zs))
      by (inr a) = trans (cong (less ds) (swap d x zs)) (left-out (suc n) ds x i (without same d zs) (trans (sym (first-not n d ds x a)) e))

    drops-met : (n : Nat) (ds : List P) (x : P) (i : Nat) (zs : List P) → position same n ds x ≡ just i → less ds (x ∷ zs) ≡ less ds zs
    drops-met n (d ∷ ds) x i zs e = by (cases (same d x))
      where
      by : (same d x ≡ true) ⊎ (same d x ≡ false) → less ds (without same d (x ∷ zs)) ≡ less ds (without same d zs)
      by (inl a) = cong (less ds) (drops d x zs a)
      by (inr a) = trans (cong (less ds) (keeps d x zs a)) (drops-met (suc n) ds x i (without same d zs) (trans (sym (first-not n d ds x (other (cases (same x d))))) e))
        where
        other : (same x d ≡ true) ⊎ (same x d ≡ false) → same x d ≡ false
        other (inl b) = clash (trans (sym (turned x d b)) a)
        other (inr b) = b

    keeps-new : (n : Nat) (ds : List P) (x : P) (zs : List P) → position same n ds x ≡ nothing → less ds (x ∷ zs) ≡ x ∷ less ds zs
    keeps-new n []       x zs e = refl
    keeps-new n (d ∷ ds) x zs e = by (cases (same x d))
      where
      no : {i : Nat} {X : Set} → _≡_ {A = Maybe Nat} (just i) nothing → X
      no ()
      by : (same x d ≡ true) ⊎ (same x d ≡ false) → less ds (without same d (x ∷ zs)) ≡ x ∷ less ds (without same d zs)
      by (inl a) = no (trans (sym (first-is n d ds x a)) e)
      by (inr a) = trans (cong (less ds) (keeps d x zs (other (cases (same d x))))) (keeps-new (suc n) ds x (without same d zs) (trans (sym (first-not n d ds x a)) e))
        where
        other : (same d x ≡ true) ⊎ (same d x ≡ false) → same d x ≡ false
        other (inl b) = clash (trans (sym (turned d x b)) a)
        other (inr b) = b

    in-front : (ds : List P) (x : P) (es : List P) → (ds ++ (x ∷ [])) ++ es ≡ ds ++ (x ∷ es)
    in-front []       x es = refl
    in-front (d ∷ ds) x es = cong (d ∷_) (in-front ds x es)

    one-more : (ds : List P) (x : P) → count (ds ++ (x ∷ [])) ≡ suc (count ds)
    one-more []       x = refl
    one-more (d ∷ ds) x = cong suc (one-more ds x)

  module _ (key : P → ID) (tells : (x y : P) → sameID (key x) (key y) ≡ same x y) where

    -- The index says of every place what a scan of those that were met would say.
    Knows : Trie Nat → List P → Set
    Knows T ds = (x : P) → at T (key x) ≡ position same 0 ds x

    private
      learnt : (T : Trie Nat) (ds : List P) (x : P) → Knows T ds → position same 0 ds x ≡ nothing → Knows (put (key x) (count ds) T) (ds ++ (x ∷ []))
      learnt T ds x K e y = trans (at-put (key x) (count ds) T (key y)) (trans (cong (λ b → newest b (count ds) (at T (key y))) (tells y x)) (by (cases (same y x))))
        where
        alone : (b : Bool) → same y x ≡ b → position same (count ds + 0) (x ∷ []) y ≡ newest b (count ds) nothing
        alone true  a = trans (first-is (count ds + 0) x [] y a) (cong just (+-zero (count ds)))
        alone false a = first-not (count ds + 0) x [] y a
        by : (same y x ≡ true) ⊎ (same y x ≡ false) → newest (same y x) (count ds) (at T (key y)) ≡ position same 0 (ds ++ (x ∷ [])) y
        by (inl a) = trans (cong (λ b → newest b (count ds) (at T (key y))) a)
          (sym (trans (behind 0 ds (x ∷ []) y (trans (cong (position same 0 ds) (only y x a)) e)) (alone true a)))
        by (inr a) = trans (cong (λ b → newest b (count ds) (at T (key y))) a) (trans (K y) (old (position same 0 ds y) refl))
          where
          old : (m : Maybe Nat) → position same 0 ds y ≡ m → position same 0 ds y ≡ position same 0 (ds ++ (x ∷ [])) y
          old nothing  q = trans q (sym (trans (behind 0 ds (x ∷ []) y q) (alone false a)))
          old (just i) q = trans q (sym (stays 0 ds (x ∷ []) y i q))

    -- With the places that were met in front, the new ones are all different places. The references point into that list.
    Right-from : List P → List (Maybe P) → List P × List Reference → Set
    Right-from ds xs r = (fst r ≡ less ds (distinct same (present xs))) × (snd r ≡ references-of same (ds ++ fst r) xs)

    pass-right : (T : Trie Nat) (ds : List P) (xs : List (Maybe P)) → Knows T ds → Right-from ds xs (pass key (count ds) T xs)
    pass-right T ds []             K = nothing-new ds , refl
      where
      nothing-new : (ds : List P) → [] ≡ less ds []
      nothing-new []       = refl
      nothing-new (_ ∷ ds) = nothing-new ds
    pass-right T ds (nothing ∷ xs) K = fst R , cong (nothing ∷_) (snd R)
      where
      R = pass-right T ds xs K
    pass-right T ds (just x ∷ xs)  K = by (at T (key x)) (sym (K x))
      where
      later = distinct same (present xs)
      by : (m : Maybe Nat) → position same 0 ds x ≡ m → Right-from ds (just x ∷ xs) (passF key m (count ds) T x (key x) xs)
      by (just i) e = trans (fst R) (sym (trans (drops-met 0 ds x i (without same x later) e) (left-out 0 ds x i later e)))
                    , cong₂ _∷_ (sym (stays 0 ds (fst (pass key (count ds) T xs)) x i e)) (snd R)
        where
        R = pass-right T ds xs K
      by nothing  e = trans (cong (x ∷_) (trans (fst R) (trans (less-more ds x later) (sym (less-swap ds x later))))) (sym (keeps-new 0 ds x (without same x later) e))
                    , cong₂ _∷_ (sym (trans (behind 0 ds (x ∷ zs) x e) (trans (first-is (count ds + 0) x zs x (self x)) (cong just (+-zero (count ds))))))
                                (trans (snd R) (cong (λ ds → references-of same ds xs) (in-front ds x zs)))
        where
        T′ = put (key x) (count ds) T
        more : (n : Nat) → count (ds ++ (x ∷ [])) ≡ n → Right-from (ds ++ (x ∷ [])) xs (pass key n T′ xs)
        more _ refl = pass-right T′ (ds ++ (x ∷ [])) xs (learnt T ds x K e)
        R = more (suc (count ds)) (one-more ds x)
        zs = fst (pass key (suc (count ds)) T′ xs)

    -- From the empty index: CA34T's two lists
    as-scanned : (xs : List (Maybe P)) → pass key 0 leaf xs ≡ (distinct same (present xs) , references-of same (distinct same (present xs)) xs)
    as-scanned xs = both (pass key 0 leaf xs) (pass-right leaf [] xs λ _ → refl)
      where
      both : (r : List P × List Reference) → Right-from [] xs r → r ≡ (distinct same (present xs) , references-of same (distinct same (present xs)) xs)
      both (_ , _) (refl , refl) = refl

------------------------------------------------------------------------
-- 3. THE TEXT

module _ (c : Code) (f : Nat) (δ : Decisions) where

  -- For any places and misses, whatever they come from
  as-before : (xs : List (Maybe (Place f δ (meaning c)))) → as-indexed c f δ xs ≡ as-shared c f δ xs
  as-before xs = cong (shared-from c f δ) (as-scanned same-place same-place-only place-itself key key-tells xs)

  same-text : (m : Nat) (ws : Keys m) (r : Rule) (ks : List Nat) → write-indexed c f δ m ws r ks ≡ write-once c f δ m ws r ks
  same-text m ws r ks = cong encode (as-before _)

  -- So every reader gets the same, and all of CA34T's theorems about its text hold for this one.
  read-the-same : {B : Set} (g : Maybe (Here c f δ) → B) (m : Nat) (ws : Keys m) (r : Rule) (ks : List Nat)
                → seen c f δ g (write-indexed c f δ m ws r ks) ≡ seen c f δ g (write-once c f δ m ws r ks)
  read-the-same g m ws r ks = cong (seen c f δ g) (same-text m ws r ks)

------------------------------------------------------------------------
-- 4. WORK AND SIZE, counted on the definitions. What a compiled program does is measured.

-- Steps of `at`: calls of `meet`, the last one of each label included. As in CA11C.Count, which is executable support and so not imported here
meets : ID → ID → Nat
meets (false ∷ w) (false ∷ i) = suc (meets w i)
meets (true ∷ w)  (true ∷ i)  = suc (meets w i)
meets _           _           = 1

looking  : {V : Set} → Trie V → ID → Nat
lookingM : {V : Set} → Meet → Trie V → Trie V → Nat
looking leaf           i = 0
looking (node w _ l r) i = meets w i + lookingM (meet w i) l r
lookingM (beyond false i) l r = looking l i
lookingM (beyond true i)  l r = looking r i
lookingM _                l r = 0

-- Whatever the index has: the number of places isn't in the bound.
lookup-bound : {V : Set} (T : Trie V) (k : ID) → looking T k ≤ suc (length k)
label-bound  : {V : Set} (w k : ID) (l r : Trie V) → meets w k + lookingM (meet w k) l r ≤ suc (length k)
lookup-bound leaf           k = tt
lookup-bound (node w _ l r) k = label-bound w k l r
label-bound []          []          l r = tt
label-bound []          (false ∷ k) l r = lookup-bound l k
label-bound []          (true ∷ k)  l r = lookup-bound r k
label-bound (false ∷ w) []          l r = tt
label-bound (true ∷ w)  []          l r = tt
label-bound (false ∷ w) (false ∷ k) l r = label-bound w k l r
label-bound (true ∷ w)  (true ∷ k)  l r = label-bound w k l r
label-bound (false ∷ w) (true ∷ k)  l r = tt
label-bound (true ∷ w)  (false ∷ k) l r = tt

double : Nat → Nat
double zero    = 0
double (suc n) = suc (suc (double n))

-- A word takes two bits for each of its own, and one.
spell-length : (bs : List Bool) (k : ID) → length (spell bs k) ≡ suc (double (length bs) + length k)
spell-length []       k = refl
spell-length (b ∷ bs) k = cong (λ n → suc (suc n)) (spell-length bs k)

module _ {P : Set} (key : P → ID) where

  -- The index behind the pass, made as the pass makes it
  index  : Nat → Trie Nat → List (Maybe P) → Trie Nat
  indexF : Maybe Nat → Nat → Trie Nat → P → List (Maybe P) → Trie Nat
  index n T []             = T
  index n T (nothing ∷ xs) = index n T xs
  index n T (just x ∷ xs)  = indexF (at T (key x)) n T x xs
  indexF (just _) n T x xs = index n T xs
  indexF nothing  n T x xs = index (suc n) (put (key x) n T) xs

  key-bits : List P → Nat
  key-bits []       = 0
  key-bits (x ∷ xs) = length (key x) + key-bits xs

  private
    swapped : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
    swapped zero    b c = refl
    swapped (suc a) b c = trans (cong suc (swapped a b c)) (sym (+-suc b (a + c)))

  Small : List P → Trie Nat → Trie Nat → Set
  Small ps T U = (nodes U ≤ double (count ps) + nodes T) × (bits U ≤ key-bits ps + bits T)

  -- At most two nodes for each different place, and no more bits than the keys of these have
  index-small : (n : Nat) (T : Trie Nat) (xs : List (Maybe P)) → Small (fst (pass key n T xs)) T (index n T xs)
  index-small n T []             = ≤-refl (nodes T) , ≤-refl (bits T)
  index-small n T (nothing ∷ xs) = index-small n T xs
  index-small n T (just x ∷ xs)  = by (at T (key x))
    where
    by : (m : Maybe Nat) → Small (fst (passF key m n T x (key x) xs)) T (indexF m n T x xs)
    by (just _) = index-small n T xs
    by nothing  = ≤-trans (nodes U) (double (count ps) + nodes T′) (suc (suc (double (count ps) + nodes T))) (fst R)
                    (subst (λ z → double (count ps) + nodes T′ ≤ z) (swapped (double (count ps)) 2 (nodes T))
                      (+-mono (double (count ps)) (double (count ps)) (nodes T′) (2 + nodes T) (≤-refl (double (count ps))) (put-nodes (key x) n T)))
                , ≤-trans (bits U) (key-bits ps + bits T′) ((length (key x) + key-bits ps) + bits T) (snd R)
                    (subst (λ z → key-bits ps + bits T′ ≤ z) (trans (swapped (key-bits ps) (length (key x)) (bits T)) (sym (+-assoc (length (key x)) (key-bits ps) (bits T))))
                      (+-mono (key-bits ps) (key-bits ps) (bits T′) (length (key x) + bits T) (≤-refl (key-bits ps)) (put-bits (key x) n T)))
      where
      T′ = put (key x) n T
      U  = index (suc n) T′ xs
      ps = fst (pass key (suc n) T′ xs)
      R  = index-small (suc n) T′ xs
