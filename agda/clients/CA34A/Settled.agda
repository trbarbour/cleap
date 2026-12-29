{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34A: lifted numbers whose questions are all answered. `Settles δ a v` says that with
-- the decisions δ the number a is v. A draw whose upper bound is another draw is such a number
-- once both are decided. Then the search sees v, in any place that asks for the number.
module CA34A.Settled where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import Kics.Types using (Natᴸ; zeroᴸ; sucᴸ; choiceᴺ; failᴺ; observeNat)
open import Kics.Supplies using (Below; own; below-left; below-right; own-right)
open import Kics.Examples using (_+ᴸ_; upToᴸ)
open import Link.States using (decided-here; decided-other)
open import Search.Programs using (numᴸ)
open import CA10F.Closed using (next; Keeps; Asks)
open import CA33B.Draws using (Draw; fixed; ask; rest; restC; walk-rest; rest-kept)

Settles : Decisions → Natᴸ → Nat → Set
Settles δ zeroᴸ           v = v ≡ 0
Settles δ (sucᴸ a)        v = Σ Nat λ w → (v ≡ suc w) × Settles δ a w
Settles δ (choiceᴺ i l r) v = ((decided i δ ≡ just false) × Settles δ l v) ⊎ ((decided i δ ≡ just true) × Settles δ r v)
Settles δ failᴺ           v = ⊥

-- More decisions, and none of them changed
Extends : Decisions → Decisions → Set
Extends δ ε = (i : ID) (c : Bool) → decided i δ ≡ just c → decided i ε ≡ just c

still : (δ ε : Decisions) → Extends δ ε → (a : Natᴸ) (v : Nat) → Settles δ a v → Settles ε a v
still δ ε k zeroᴸ           v e             = e
still δ ε k (sucᴸ a)        v (w , e , h)   = w , e , still δ ε k a w h
still δ ε k (choiceᴺ i l r) v (inl (d , h)) = inl (k i false d , still δ ε k l v h)
still δ ε k (choiceᴺ i l r) v (inr (d , h)) = inr (k i true d , still δ ε k r v h)

settled-num : (δ : Decisions) (v : Nat) → Settles δ (numᴸ v) v
settled-num δ zero    = refl
settled-num δ (suc v) = v , refl , settled-num δ v

settled-sum : (δ : Decisions) (s : Supply) (a b : Natᴸ) (m n : Nat) → Settles δ a m → Settles δ b n → Settles δ ((s +ᴸ a) b) (m + n)
settled-sum δ s zeroᴸ           b m n e             k = subst (λ m → Settles δ b (m + n)) (sym e) k
settled-sum δ s (sucᴸ a)        b m n (w , e , h)   k = w + n , cong (_+ n) e , settled-sum δ (left (left s)) a b w n h k
settled-sum δ s (choiceᴺ i l r) b m n (inl (d , h)) k = inl (d , settled-sum δ s l b m n h k)
settled-sum δ s (choiceᴺ i l r) b m n (inr (d , h)) k = inr (d , settled-sum δ s r b m n h k)

------------------------------------------------------------------------
-- A place that asks for its number, also below successors

sucs : Nat → Natᴸ → Natᴸ
sucs zero    a = a
sucs (suc k) a = sucᴸ (sucs k a)

Strict : {A : Set} → (Natᴸ → Tree A) → Set
Strict T = (k : Nat) → Asks (λ a → T (sucs k a))

settled-sucs : (δ : Decisions) (k : Nat) (a : Natᴸ) (v : Nat) → Settles δ a v → Settles δ (sucs k a) (k + v)
settled-sucs δ zero    a v h = h
settled-sucs δ (suc k) a v h = k + v , refl , settled-sucs δ k a v h

plus : (k : Nat) (s : Supply) (a : Natᴸ) → (s +ᴸ numᴸ k) a ≡ sucs k a
plus zero    s a = refl
plus (suc k) s a = cong sucᴸ (plus k (left (left s)) a)

private
  sides≡ : {A : Set} (T : Natᴸ → Tree A) (i : ID) {a b c d : Natᴸ} → a ≡ b → c ≡ d → choice i (T a) (T c) ≡ choice i (T b) (T d)
  sides≡ T i refl refl = refl

  sucs-sucs : (j k : Nat) (a : Natᴸ) → sucs j (sucs k a) ≡ sucs (j + k) a
  sucs-sucs zero    k a = refl
  sucs-sucs (suc j) k a = cong sucᴸ (sucs-sucs j k a)

module _ {A : Set} (T : Natᴸ → Tree A) (asks : Strict T) where

  after : (k : Nat) → Strict (λ a → T (sucs k a))
  after k j i l r = trans (cong T (sucs-sucs k j _)) (trans (asks (k + j) i l r)
    (sides≡ T i (sym (sucs-sucs k j l)) (sym (sucs-sucs k j r))))

  -- The supply of `+` goes down with the successors.
  in-sum : (s : Supply) (n : Natᴸ) → Strict (λ a → T ((s +ᴸ a) n))
  in-sum s n k i l r = go k s
    where
    down : Nat → Supply → Supply
    down zero    s = s
    down (suc k) s = down k (left (left s))
    out : (k : Nat) (s : Supply) (a : Natᴸ) → (s +ᴸ sucs k a) n ≡ sucs k ((down k s +ᴸ a) n)
    out zero    s a = refl
    out (suc k) s a = cong sucᴸ (out k (left (left s)) a)
    go : (k : Nat) (s : Supply) → T ((s +ᴸ sucs k (choiceᴺ i l r)) n) ≡ choice i (T ((s +ᴸ sucs k l) n)) (T ((s +ᴸ sucs k r) n))
    go k s = trans (cong T (out k s (choiceᴺ i l r))) (trans (asks k i _ _) (sides≡ T i (sym (out k s l)) (sym (out k s r))))

private
  sucs-suc : (k : Nat) (a : Natᴸ) → sucs k (sucᴸ a) ≡ sucᴸ (sucs k a)
  sucs-suc zero    a = refl
  sucs-suc (suc k) a = cong sucᴸ (sucs-suc k a)

  sucs-num : (k v : Nat) → sucs k (numᴸ v) ≡ numᴸ (k + v)
  sucs-num zero    v = refl
  sucs-num (suc k) v = cong sucᴸ (sucs-num k v)

module _ {A : Set} (T : Natᴸ → Tree A) (asks : Strict T) (f : Nat) (δ : Decisions) where

  seen : (k : Nat) (a : Natᴸ) (v : Nat) → Settles δ a v → search f δ (T (sucs k a)) ≡ search f δ (T (sucs k (numᴸ v)))
  seen k zeroᴸ           v e             = cong (λ v → search f δ (T (sucs k (numᴸ v)))) (sym e)
  seen k (sucᴸ a)        v (w , e , h)   =
    trans (cong (λ a → search f δ (T a)) (sucs-suc k a))
    (trans (seen (suc k) a w h)
    (trans (cong (λ a → search f δ (T a)) (sym (sucs-suc k (numᴸ w))))
    (cong (λ v → search f δ (T (sucs k (numᴸ v)))) (sym e))))
  seen k (choiceᴺ i l r) v (inl (d , h)) =
    trans (cong (search f δ) (asks k i l r)) (trans (cong (λ c → searchC c f δ i (T (sucs k l)) (T (sucs k r))) d) (seen k l v h))
  seen k (choiceᴺ i l r) v (inr (d , h)) =
    trans (cong (search f δ) (asks k i l r)) (trans (cong (λ c → searchC c f δ i (T (sucs k l)) (T (sucs k r))) d) (seen k r v h))

------------------------------------------------------------------------
-- A draw up to a lifted number that is settled. CA33B's `drawn-after` is the case of a numeral.
-- The names are those of a draw up to x, wherever x comes from.

private
  below-next : (s : Supply) {i : ID} → Below (next s) i → Below s i
  below-next s b = below-right s (below-left (right s) b)

  not-next : (s : Supply) → Below (next s) s → ⊥
  not-next s b = own-right s (below-left (right s) b)

  keeps-one : (s : Supply) (c : Bool) (δ : Decisions) → Keeps s δ ((s , c) ∷ δ)
  keeps-one s c δ i n = decided-other i s c δ λ { refl → n (own s) }

  adds-one : (s : Supply) (c : Bool) (δ : Decisions) → decided s δ ≡ nothing → Extends δ ((s , c) ∷ δ)
  adds-one s c δ o i b e = trans (decided-other i s c δ λ { refl → absurd (trans (sym o) e) }) e
    where
    absurd : nothing ≡ just b → ⊥
    absurd ()

  join≡ : {A : Set} {o o′ u u′ : Outcome A} → o ≡ o′ → u ≡ u′ → join o u ≡ join o′ u′
  join≡ refl refl = refl

module _ {A : Set} (T : Natᴸ → Tree A) (asks : Asks T) where

  -- Once a number v is drawn, this use sees a lifted number that is v, and so does every other
  -- use of the same draw.
  Goes-on : (s : Supply) (m : Natᴸ) (δ : Decisions) → (Nat → Nat → Outcome A) → Set
  Goes-on s m δ K = (v g : Nat) (ε : Decisions) (a : Natᴸ) → Settles ε a v → Settles ε (upToᴸ s m) v → Keeps s δ ε → Extends δ ε → search g ε (T a) ≡ K v g

  drawn-below : (K : Nat → Nat → Outcome A) (m : Natᴸ) (x : Nat) (s : Supply) (f : Nat) (δ : Decisions) → Settles δ m x → Goes-on s m δ K
              → search f δ (T (upToᴸ s m)) ≡ walk-rest f (rest δ s x) K
  drawn-below K zeroᴸ x s f δ e h = trans (h 0 f δ zeroᴸ refl refl (λ _ _ → refl) (λ _ _ e → e)) (cong (λ x → walk-rest f (rest δ s x) K) (sym e))
  drawn-below K (choiceᴺ i l r) x s f δ (inl (d , m)) h =
    trans (cong (search f δ) (asks i _ _)) (trans (cong (λ c → searchC c f δ i (T (upToᴸ s l)) (T (upToᴸ s r))) d)
      (drawn-below K l x s f δ m λ v g ε a z w k x → h v g ε a z (inl (x i false d , w)) k x))
  drawn-below K (choiceᴺ i l r) x s f δ (inr (d , m)) h =
    trans (cong (search f δ) (asks i _ _)) (trans (cong (λ c → searchC c f δ i (T (upToᴸ s l)) (T (upToᴸ s r))) d)
      (drawn-below K r x s f δ m λ v g ε a z w k x → h v g ε a z (inr (x i true d , w)) k x))
  drawn-below K (sucᴸ m) x s f δ (w , e , n) h =
    trans (cong (search f δ) (asks s _ _)) (trans (split (decided s δ) refl f) (cong (λ x → walk-rest f (rest δ s x) K) (sym e)))
    where
    split : (d : Maybe Bool) → decided s δ ≡ d → (f : Nat) → searchC d f δ s (T (sucᴸ m)) (T (upToᴸ (next s) m)) ≡ walk-rest f (restC d δ s w) K
    split (just false) o f       = h (suc w) f δ (sucᴸ m) (w , refl , n) (inl (o , w , refl , n)) (λ _ _ → refl) (λ _ _ e → e)
    split (just true)  o f       = drawn-below K m w (next s) f δ n λ v g ε a z u k x → h v g ε a z (inr (x s true o , u)) (λ i q → k i λ b → q (below-next s b)) x
    split nothing      o zero    = refl
    split nothing      o (suc f) = join≡
      (h (suc w) f _ (sucᴸ m) (w , refl , first) (inl (decided-here s false δ , w , refl , first)) (keeps-one s false δ) (adds-one s false δ o))
      (trans (drawn-below K m w (next s) f _ (still δ _ (adds-one s true δ o) m w n) λ v g ε a z u k x →
          h v g ε a z (inr (x s true (decided-here s true δ) , u)) (λ i q → trans (k i λ b → q (below-next s b)) (keeps-one s true δ i q)) (λ i c e → x i c (adds-one s true δ o i c e)))
        (cong (λ d → walk-rest f d K) (rest-kept w (next s) δ ((s , true) ∷ δ) λ i b → decided-other i s true δ λ { refl → not-next s b })))
      where
      first : Settles ((s , false) ∷ δ) m w
      first = still δ _ (adds-one s false δ o) m w n
