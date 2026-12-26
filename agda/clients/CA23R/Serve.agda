{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23R, one way to serve all successes of a first tree, with a client that goes on at
-- every pair. The second tree is searched for the first success as usual, so nothing is prepared
-- before the first pair. From the second success on, a record of the second tree is used
-- wherever `allow` says so, and the ordinary search elsewhere. Where the permission comes from
-- is not this module's business: it asks for a proof that a permitted success left the keys of
-- the second tree as the caller had them.
module CA23R.Serve where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime
open import CA13A.Agreement using (encode ; encoded)
open import CA13A.Stream using (Stream ; done)
open import CA13I.Keys using (keys ; Agree)
open import CA13I.Replay using (Trace ; trace ; made)
open import CA20L.Priced using (Worker ; walk ; walkC ; traces ; joined ; Priced ; gather ; select ; select-right)
open import CA20L.Product using (pair)
open import CA22J.Continue using (Client ; with-way)
open import CA22J.Flow using (Next ; placed)
open import CA22K.Condition using (walk-ret)
open import CA23R.Streams

private variable
  A B C : Set

-- The client gets the fuel that this pair has left, all decisions of its place, and both values.
Going : Set → Set → Set → Set
Going A B C = Nat → Decisions → A → B → Status → Next C → Stream C

-- It gives this outcome, which may depend on all four.
Gives : Going A B C → Client A B C → Set
Gives go W = (m : Nat) (ε : Decisions) (a : _) (b : _) → Means (go m ε a b) (W m ε a b)

-- What the search of the whole pair gives to the same client
whole : Client A B C → Nat → Decisions → Tree A → Tree B → Outcome C
whole W n δ t u = walk (λ m o x → W m (o ++ δ) (fst x) (snd x)) n [] δ (pair t u)

module Engine {A B C : Set} (go : Going A B C) where

  -- One first success by the ordinary search, from its own decisions and fuel
  afresh : Decisions → Tree B → Trace A → Status → Next C → Stream C
  afresh δ u (trace a own m) = through (λ l ε b → go l ε a b) m (own ++ δ) u

  -- One first success from the record
  listed : Decisions → Priced (Decisions × B) → Trace A → Status → Next C → Stream C
  listed δ r (trace a own m) p next = shareᴸ (own ++ δ) λ ε → shareᴸ (select (λ l x → trace (snd x) (fst x) l) m r) λ o →
    along (λ y → go (Trace.spare y) (Trace.made y ++ ε) a (Trace.value y)) (answers o) (status o) p next

  either : Bool → Decisions → Tree B → Priced (Decisions × B) → Trace A → Status → Next C → Stream C
  either true  δ u r x = listed δ r x
  either false δ u r x = afresh δ u x

  -- `v` is the second tree, or the part of it that the fuel can reach.
  later : (Decisions → Bool) → Nat → Decisions → Tree B → Tree B → Stream (Trace A) → Status → Stream C
  later allow n δ u v s p = shareᴸ (gather with-way n 0 [] δ v) λ r → each (λ x → either (allow (made x)) δ u r x) s p

  serving : (Decisions → Bool) → Nat → Decisions → Tree A → Tree B → Tree B → Stream C
  serving allow n δ t u v = shareᴸ (gather with-way n 0 [] δ v) λ r →
    but-first (afresh δ u) (λ x → either (allow (made x)) δ u r x) (successes n [] δ t exhausted done) exhausted

  -- The same, but the first success waits for the permission as the others do
  at-once : (Decisions → Bool) → Nat → Decisions → Tree A → Tree B → Tree B → Stream C
  at-once allow n δ t u v = later allow n δ u v (successes n [] δ t exhausted done) exhausted

  ----------------------------------------------------------------------

  module _ (W : Client A B C) (gives : Gives go W) where

    private
      ++-assoc : {X : Set} (xs ys zs : List X) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
      ++-assoc []       ys zs = refl
      ++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

      ++-[] : {X : Set} (xs : List X) → xs ++ [] ≡ xs
      ++-[] []       = refl
      ++-[] (x ∷ xs) = cong (x ∷_) (++-[] xs)

      walk-same  : {X : Set} {h h′ : Worker X C} → ((m : Nat) (own : Decisions) (a : X) → h m own a ≡ h′ m own a) → (n : Nat) (own δ : Decisions) (t : Tree X) → walk h n own δ t ≡ walk h′ n own δ t
      walk-sameC : {X : Set} (d : Maybe Bool) {h h′ : Worker X C} → ((m : Nat) (own : Decisions) (a : X) → h m own a ≡ h′ m own a) → (n : Nat) (own δ : Decisions) (i : ID) (l r : Tree X) → walkC h d n own δ i l r ≡ walkC h′ d n own δ i l r
      walk-same e n own δ (ret a)        = e n own a
      walk-same e n own δ (choice i l r) = walk-sameC (decided i δ) e n own δ i l r
      walk-same e n own δ fail           = refl
      walk-sameC (just false) e n       own δ i l r = walk-same e n own δ l
      walk-sameC (just true)  e n       own δ i l r = walk-same e n own δ r
      walk-sameC nothing      e zero    own δ i l r = refl
      walk-sameC nothing      e (suc n) own δ i l r = joined (walk-same e n _ _ l) (walk-same e n _ _ r)

      -- A walk that starts with decisions of its own is one that puts them in at each answer.
      walk-from  : {X : Set} (h : Worker X C) (n : Nat) (own base δ : Decisions) (t : Tree X) → walk (λ m o a → h m (o ++ base) a) n own δ t ≡ walk h n (own ++ base) δ t
      walk-fromC : {X : Set} (d : Maybe Bool) (h : Worker X C) (n : Nat) (own base δ : Decisions) (i : ID) (l r : Tree X) → walkC (λ m o a → h m (o ++ base) a) d n own δ i l r ≡ walkC h d n (own ++ base) δ i l r
      walk-from h n own base δ (ret a)        = refl
      walk-from h n own base δ (choice i l r) = walk-fromC (decided i δ) h n own base δ i l r
      walk-from h n own base δ fail           = refl
      walk-fromC (just false) h n       own base δ i l r = walk-from h n own base δ l
      walk-fromC (just true)  h n       own base δ i l r = walk-from h n own base δ r
      walk-fromC nothing      h zero    own base δ i l r = refl
      walk-fromC nothing      h (suc n) own base δ i l r = joined (walk-from h n ((i , false) ∷ own) base _ l) (walk-from h n ((i , true) ∷ own) base _ r)

      -- What a second tree gives below one first success
      R : Decisions → Tree B → Trace A → Outcome C
      R δ u (trace a own m) = walk (λ l o b → W l (o ++ (own ++ δ)) a b) m [] (own ++ δ) u

      afresh-means : (δ : Decisions) (u : Tree B) (x : Trace A) → Means (afresh δ u x) (R δ u x)
      afresh-means δ u (trace a own m) = through-means (own ++ δ) (λ l ε b → go l ε a b) (λ l o b → W l (o ++ (own ++ δ)) a b) (λ l o b → gives l (o ++ (own ++ δ)) a b) m [] u

      listed-means : (n : Nat) (δ : Decisions) (u v : Tree B) (x : Trace A)
                   → ((h : Worker B C) (own ε : Decisions) → Agree (keys v) δ ε → walk h (Trace.spare x) own ε v ≡ walk h (Trace.spare x) own ε u)
                   → Trace.spare x ≤ n → Agree (keys v) δ (made x ++ δ) → Means (listed δ (gather with-way n 0 [] δ v) x) (R δ u x)
      listed-means n δ u v (trace a own m) same p kept q next = trans (along-means _ K (λ y → gives (Trace.spare y) (Trace.made y ++ ε) a (Trace.value y)) (answers o) (status o) q next) (cong (λ o → placed o q next) is)
        where
        ε = own ++ δ
        o = select (λ l x → trace (snd x) (fst x) l) m (gather with-way n 0 [] δ v)
        K : Trace B → Outcome C
        K y = W (Trace.spare y) (Trace.made y ++ ε) a (Trace.value y)
        found : o ≡ walk traces m [] ε v
        found = select-right with-way (λ l x → trace (snd x) (fst x) l) traces [] (λ l o b → cong (λ d → outcome (trace b d l ∷ []) exhausted) (++-[] o)) v m n δ ε p kept
        is : goes K (answers o) (status o) ≡ R δ u (trace a own m)
        is = trans (cong (λ o → goes K (answers o) (status o)) found) (trans (goes-walk K m [] ε v) (same _ [] ε kept))

      lower : (n m : Nat) → suc n ≤ m → n ≤ m
      lower zero    m       p = tt
      lower (suc n) (suc m) p = lower n m p

      -- The pair is gone through as its second tree at every success of the first.
      nested  : (δ : Decisions) (u : Tree B) (n : Nat) (own : Decisions) (t : Tree A) → walk (λ m o a → R δ u (trace a o m)) n own (own ++ δ) t ≡ walk (λ m o x → W m (o ++ δ) (fst x) (snd x)) n own (own ++ δ) (pair t u)
      nestedC : (d : Maybe Bool) (δ : Decisions) (u : Tree B) (n : Nat) (own : Decisions) (i : ID) (t t′ : Tree A)
              → walkC (λ m o a → R δ u (trace a o m)) d n own (own ++ δ) i t t′ ≡ walkC (λ m o x → W m (o ++ δ) (fst x) (snd x)) d n own (own ++ δ) i (pair t u) (pair t′ u)
      nested δ u n own (ret a)         = trans (walk-same (λ m o b → cong (λ d → W m d a b) (sym (++-assoc o own δ))) n [] (own ++ δ) u)
        (trans (walk-from (λ m o b → W m (o ++ δ) a b) n [] own (own ++ δ) u) (walk-ret (a ,_) (λ m o x → W m (o ++ δ) (fst x) (snd x)) n own (own ++ δ) u))
      nested δ u n own (choice i t t′) = nestedC (decided i (own ++ δ)) δ u n own i t t′
      nested δ u n own fail            = refl
      nestedC (just false) δ u n       own i t t′ = nested δ u n own t
      nestedC (just true)  δ u n       own i t t′ = nested δ u n own t′
      nestedC nothing      δ u zero    own i t t′ = refl
      nestedC nothing      δ u (suc n) own i t t′ = joined (nested δ u n ((i , false) ∷ own) t) (nested δ u n ((i , true) ∷ own) t′)

    -- What a permission promises, at every success of the first tree
    Kept : (Decisions → Bool) → Decisions → Tree B → Trace A → Set
    Kept allow δ v x = allow (made x) ≡ true → Agree (keys v) δ (made x ++ δ)

    -- `v` stands for `u`, for a caller with no more fuel who has left its keys alone.
    Stands : Nat → Decisions → Tree B → Tree B → Set
    Stands n δ u v = (h : Worker B C) (m : Nat) (own ε : Decisions) → m ≤ n → Agree (keys v) δ ε → walk h m own ε v ≡ walk h m own ε u

    private
      within  : (n : Nat) (own ε : Decisions) (t : Tree A) (n₀ : Nat) → n ≤ n₀ → All (λ x → Trace.spare x ≤ n₀) (answers (walk traces n own ε t))
      withinC : (d : Maybe Bool) (n : Nat) (own ε : Decisions) (i : ID) (l r : Tree A) (n₀ : Nat) → n ≤ n₀ → All (λ x → Trace.spare x ≤ n₀) (answers (walkC traces d n own ε i l r))
      within n own ε (ret a)        n₀ p = p , tt
      within n own ε (choice i l r) n₀ p = withinC (decided i ε) n own ε i l r n₀ p
      within n own ε fail           n₀ p = tt
      withinC (just false) n       own ε i l r n₀ p = within n own ε l n₀ p
      withinC (just true)  n       own ε i l r n₀ p = within n own ε r n₀ p
      withinC nothing      zero    own ε i l r n₀ p = tt
      withinC nothing      (suc n) own ε i l r n₀ p = all-both (answers (walk traces n _ _ l)) (within n _ _ l n₀ (lower n n₀ p)) (within n _ _ r n₀ (lower n n₀ p))
        where
        all-both : (xs : List (Trace A)) {ys : List (Trace A)} → All (λ x → Trace.spare x ≤ n₀) xs → All (λ x → Trace.spare x ≤ n₀) ys → All (λ x → Trace.spare x ≤ n₀) (xs ++ ys)
        all-both []       a       b = b
        all-both (x ∷ xs) (e , a) b = e , all-both xs a b

    module _ (allow : Decisions → Bool) (n : Nat) (δ : Decisions) (t : Tree A) (u v : Tree B)
      (stands : Stands n δ u v) (kept : All (Kept allow δ v) (answers (walk traces n [] δ t))) where

      private
        O = walk traces n [] δ t
        r = gather with-way n 0 [] δ v

        one-means : (x : Trace A) → Trace.spare x ≤ n → Kept allow δ v x → Means (either (allow (made x)) δ u r x) (R δ u x)
        one-means x p e = by (allow (made x)) refl
          where
          by : (c : Bool) → allow (made x) ≡ c → Means (either c δ u r x) (R δ u x)
          by true  a = listed-means n δ u v x (λ h own ε → stands h (Trace.spare x) own ε p) p (e a)
          by false a = afresh-means δ u x

        all-mean : (xs : List (Trace A)) → All (λ x → Trace.spare x ≤ n) xs → All (Kept allow δ v) xs → All (λ x → Means (either (allow (made x)) δ u r x) (R δ u x)) xs
        all-mean []       a       b       = tt
        all-mean (x ∷ xs) (p , a) (e , b) = one-means x p e , all-mean xs a b

        known-stream : successes n [] δ t exhausted done ≡ encode (answers O) (status O)
        known-stream = trans (successes-mean n [] δ t exhausted done) (placed-alone O)

        meant = all-mean (answers O) (within n [] δ t n (≤-refl n)) kept
        final = trans (goes-walk (R δ u) n [] δ t) (nested δ u n [] t)

      -- The stream has the answers and the end that the search of the whole pair has.
      serving-right : serving allow n δ t u v ≡ encode (answers (whole W n δ t u)) (status (whole W n δ t u))
      serving-right = trans (cong (λ s → but-first (afresh δ u) (λ x → either (allow (made x)) δ u r x) s exhausted) known-stream)
        (trans (but-first-means (afresh δ u) _ (R δ u) (answers O) (status O) (afresh-means δ u) meant exhausted)
        (trans (cong (λ o → placed o exhausted done) final) (placed-alone (whole W n δ t u))))

      at-once-right : at-once allow n δ t u v ≡ encode (answers (whole W n δ t u)) (status (whole W n δ t u))
      at-once-right = trans (cong (λ s → later allow n δ u v s exhausted) known-stream)
        (trans (each-means _ (R δ u) (answers O) (status O) meant exhausted)
        (trans (cong (λ o → placed o exhausted done) final) (placed-alone (whole W n δ t u))))
