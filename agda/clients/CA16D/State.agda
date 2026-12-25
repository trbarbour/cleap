{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA16D, part 1. Reading one list a second time, from the state in which the
-- first reading ended. What was read is passed over without a new decision, and so
-- the two readings together make the decisions of ONE reading of the joined part, in
-- the same order. That needs a first reading without gaps (`Front`).
module CA16D.State where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Types
open import Meaning.Demand using (Natᵖ; ⊥ᵖ; zeroᵖ; sucᵖ; wholeᴺ)
open import Link.Follow
open import Link.Read using (demandᴺ)
open import CA9C.Partial using (into-refl)
open import CA13G.Source
open import CA13G.Same
open import CA13G.Observe using (Listᴸ; nilᴸ; consᴸ; choiceᴸ; failᴸ; demandᴸ)
open import CA13G.Twice using (servesⁿ; servesˡ; Serves; Succeeds)

private variable
  A B C : Set

------------------------------------------------------------------------
-- Trees in sequence, as trees

then-assoc : (t : Tree A) (k : A → Tree B) (m : B → Tree C) → ((t >>=ᵀ k) >>=ᵀ m) ≡ (t >>=ᵀ λ a → k a >>=ᵀ m)
then-assoc (ret _)        k m = refl
then-assoc fail           k m = refl
then-assoc (choice i l r) k m = sides (then-assoc l k m) (then-assoc r k m)
  where
  sides : {l l′ r r′ : Tree C} → l ≡ l′ → r ≡ r′ → choice i l r ≡ choice i l′ r′
  sides refl refl = refl

then-cong : (t : Tree A) {k m : A → Tree B} → ((a : A) → k a ≡ m a) → (t >>=ᵀ k) ≡ (t >>=ᵀ m)
then-cong (ret a)        e = e a
then-cong fail           e = refl
then-cong (choice i l r) e = sides (then-cong l e) (then-cong r e)
  where
  sides : {l l′ r r′ : Tree _} → l ≡ l′ → r ≡ r′ → choice i l r ≡ choice i l′ r′
  sides refl refl = refl

then-ret : (t : Tree A) → (t >>=ᵀ ret) ≡ t
then-ret (ret _)        = refl
then-ret fail           = refl
then-ret (choice i l r) = sides (then-ret l) (then-ret r)
  where
  sides : {l l′ r r′ : Tree _} → l ≡ l′ → r ≡ r′ → choice i l r ≡ choice i l′ r′
  sides refl refl = refl

------------------------------------------------------------------------
-- Comparisons from ONE state, where `CA13G.Same` has them from all

-- Both ask the same choice, and each side may use how it was decided.
same-turn : {i : ID} {l r : Tree A} {l′ r′ : Tree B} {v : A} {w : B}
          → ((δ : Decisions) → decided i δ ≡ just false → δ ⊢ (l , v) ≋ (l′ , w)) → ((δ : Decisions) → decided i δ ≡ just true → δ ⊢ (r , v) ≋ (r′ , w))
          → (δ : Decisions) → δ ⊢ (choice i l r , v) ≋ (choice i l′ r′ , w)
same-turn {i = i} {l} {r} {l′} {r′} {v} {w} f g δ = same (turn (decided i δ) refl) (kept (decided i δ) refl)
  where
  fˡ = f ((i , false) ∷ δ) (decided-here i false δ)
  gʳ = g ((i , true) ∷ δ) (decided-here i true δ)
  turn : (m : Maybe Bool) → decided i δ ≡ m → DerivationC m δ i l r v ≅ DerivationC m δ i l′ r′ w
  turn (just false) e = ways (f δ e)
  turn (just true)  e = ways (g δ e)
  turn nothing      e = ways fˡ ⊎≅ ways gʳ
  kept : (m : Maybe Bool) (e : decided i δ ≡ m) (d : DerivationC m δ i l r v) → finalC m δ i l r d ≡ finalC m δ i l′ r′ (to (turn m e) d)
  kept (just false) e d       = ends (f δ e) d
  kept (just true)  e d       = ends (g δ e) d
  kept nothing      e (inl d) = ends fˡ d
  kept nothing      e (inr d) = ends gʳ d

-- A decided choice is the side that it took.
taken : (θ : Decisions) (i : ID) (l r : Tree A) (v : A) (b : Bool) → decided i θ ≡ just b → θ ⊢ (choice i l r , v) ≋ (pick (just b) fail l r , v)
taken θ i l r v b e = same (fst (at (decided i θ) b e)) (snd (at (decided i θ) b e))
  where
  at : (m : Maybe Bool) (b : Bool) → m ≡ just b
     → Σ (DerivationC m θ i l r v ≅ Derivation θ (pick (just b) fail l r) v) λ c → (d : DerivationC m θ i l r v) → finalC m θ i l r d ≡ final θ (pick (just b) fail l r) (to c d)
  at m false refl = id≅ , λ _ → refl
  at m true  refl = id≅ , λ _ → refl

-- After one and the same demand, it is enough to compare from where that ended.
same-after : {v : A} {w : B} (u : Tree ⊤) {a : Tree A} {b : Tree B} (δ : Decisions) → ((d : Derivation δ u tt) → final δ u d ⊢ (a , v) ≋ (b , w))
           → δ ⊢ ((u >>=ᵀ λ _ → a) , v) ≋ ((u >>=ᵀ λ _ → b) , w)
same-after (ret tt) δ f = f refl
same-after fail     δ f = same-none (λ ()) (λ ())
same-after {v = v} {w} (choice i l r) {a} {b} δ f = same (fst (at (decided i δ) f)) (snd (at (decided i δ) f))
  where
  k = λ (_ : ⊤) → a
  m′ = λ (_ : ⊤) → b
  at : (m : Maybe Bool) → ((d : DerivationC m δ i l r tt) → finalC m δ i l r d ⊢ (a , v) ≋ (b , w))
     → Σ (DerivationC m δ i (l >>=ᵀ k) (r >>=ᵀ k) v ≅ DerivationC m δ i (l >>=ᵀ m′) (r >>=ᵀ m′) w) λ c
       → (d : DerivationC m δ i (l >>=ᵀ k) (r >>=ᵀ k) v) → finalC m δ i (l >>=ᵀ k) (r >>=ᵀ k) d ≡ finalC m δ i (l >>=ᵀ m′) (r >>=ᵀ m′) (to c d)
  at (just false) f = let same c e = same-after l δ f in c , e
  at (just true)  f = let same c e = same-after r δ f in c , e
  at nothing      f = let same c e = same-after l _ (λ d → f (inl d)) ; same c′ e′ = same-after r _ (λ d → f (inr d)) in
    (c ⊎≅ c′) , λ { (inl d) → e d ; (inr d) → e′ d }

-- A demand that the state already meets asks nothing new, and is met in one way.
passed-over : {v : A} (u : Tree ⊤) {a : Tree A} (θ : Decisions) → Succeeds θ u → θ ⊢ ((u >>=ᵀ λ _ → a) , v) ≋ (a , v)
passed-over (ret _) θ e = same-refl
passed-over fail    θ e = ⊥-elim (nothing≢just e)
passed-over {v = v} (choice i l r) {a} θ e = same (fst (at (decided i θ) e)) (snd (at (decided i θ) e))
  where
  k = λ (_ : ⊤) → a
  at : (m : Maybe Bool) → pick m nothing (follow θ l) (follow θ r) ≡ just tt
     → Σ (DerivationC m θ i (l >>=ᵀ k) (r >>=ᵀ k) v ≅ Derivation θ a v) λ c → (d : DerivationC m θ i (l >>=ᵀ k) (r >>=ᵀ k) v) → finalC m θ i (l >>=ᵀ k) (r >>=ᵀ k) d ≡ final θ a (to c d)
  at nothing      e = ⊥-elim (nothing≢just e)
  at (just false) e = let same c f = passed-over l θ e in c , f
  at (just true)  e = let same c f = passed-over r θ e in c , f

------------------------------------------------------------------------
-- Parts without a gap: each cell's head is read to its end, up to where reading stops

Front : Listᵖ → Set
Front hole        = ⊤
Front nilᵖ        = ⊤
Front (consᵖ a p) = (Σ Nat λ x → a ≡ wholeᴺ x) × Front p

private
  both-just : {A B C : Set} (f : A → B → C) (a : Maybe A) (b : Maybe B) {c : C} → both-parts f a b ≡ just c
            → Σ A λ x → Σ B λ y → (a ≡ just x) × (b ≡ just y) × (f x y ≡ c)
  both-just f (just x) (just y) e = x , y , refl , refl , inside e
    where
    inside : {A : Set} {x y : A} → just x ≡ just y → x ≡ y
    inside {x = x} = cong λ { nothing → x ; (just z) → z }
  both-just f (just x) nothing  e = ⊥-elim (nothing≢just e)
  both-just f nothing  b        e = ⊥-elim (nothing≢just e)

-- What joins with a whole number is that number.
whole-join : (x : Nat) (b m : Natᵖ) → wholeᴺ x ⊔ⁿ b ≡ just m → m ≡ wholeᴺ x
whole-join zero    ⊥ᵖ       m e = sym (just-one e)
  where
  just-one : {a b : Natᵖ} → just a ≡ just b → a ≡ b
  just-one {a} = cong λ { nothing → a ; (just z) → z }
whole-join zero    zeroᵖ    m e = sym (cong (λ { nothing → zeroᵖ ; (just z) → z }) e)
whole-join zero    (sucᵖ b) m e = ⊥-elim (nothing≢just e)
whole-join (suc x) ⊥ᵖ       m e = sym (cong (λ { nothing → wholeᴺ (suc x) ; (just z) → z }) e)
whole-join (suc x) zeroᵖ    m e = ⊥-elim (nothing≢just e)
whole-join (suc x) (sucᵖ b) m e = let c , _ , f , _ , g = both-just (λ r _ → sucᵖ r) (wholeᴺ x ⊔ⁿ b) (just tt) e in
  trans (sym g) (cong sucᵖ (whole-join x b c f))

------------------------------------------------------------------------
-- The two readings are one

-- A state that has read `a` in `h`, where `b` adds nothing to `a`, has read `b`.
private
  has-read : (h : Natᴸ) (a b : Natᵖ) (θ : Decisions) → a ⊔ⁿ b ≡ just a → Succeeds θ (demandᴺ h a) → Succeeds θ (demandᴺ h b)
  has-read h a b θ e x = snd (snd (subst (Serves (λ p → Succeeds θ (demandᴺ h p)) a b) e (servesⁿ θ h a b)) x)

  -- One side of a choice: the second reading meets the choice again, decided.
  one-side : (i : ID) (l r s : Listᴸ) (p q m : Listᵖ) (δ : Decisions) → ((θ : Decisions) → Into δ θ → θ ⊢ (demandᴸ (choiceᴸ i l r) q , tt) ≋ (demandᴸ s q , tt))
           → δ ⊢ ((demandᴸ s p >>=ᵀ λ _ → demandᴸ s q) , tt) ≋ (demandᴸ s m , tt) → δ ⊢ ((demandᴸ s p >>=ᵀ λ _ → demandᴸ (choiceᴸ i l r) q) , tt) ≋ (demandᴸ s m , tt)
  one-side i l r s p q m δ f g = same-trans (same-after (demandᴸ s p) δ λ d → f _ (final-keeps δ (demandᴸ s p) d)) g

  again : (i : ID) (l r : Listᴸ) (q : Listᵖ) (b : Bool) (θ : Decisions) → decided i θ ≡ just b → θ ⊢ (demandᴸ (choiceᴸ i l r) q , tt) ≋ (demandᴸ (pick (just b) failᴸ l r) q , tt)
  again i l r hole        b     θ e = same-refl
  again i l r nilᵖ        false θ e = taken θ i _ _ tt false e
  again i l r nilᵖ        true  θ e = taken θ i _ _ tt true e
  again i l r (consᵖ _ _) false θ e = taken θ i _ _ tt false e
  again i l r (consᵖ _ _) true  θ e = taken θ i _ _ tt true e

  Two : Listᴸ → Listᵖ → Listᵖ → Listᵖ → Set
  Two t p q m = (δ : Decisions) → δ ⊢ ((demandᴸ t p >>=ᵀ λ _ → demandᴸ t q) , tt) ≋ (demandᴸ t m , tt)

  at-choice : (i : ID) (l r : Listᴸ) (p q m : Listᵖ) → Two l p q m → Two r p q m → (δ : Decisions)
            → δ ⊢ (choice i (demandᴸ l p >>=ᵀ λ _ → demandᴸ (choiceᴸ i l r) q) (demandᴸ r p >>=ᵀ λ _ → demandᴸ (choiceᴸ i l r) q) , tt)
                ≋ (choice i (demandᴸ l m) (demandᴸ r m) , tt)
  at-choice i l r p q m f g = same-turn
    (λ δ e → one-side i l r l p q m δ (λ θ k → again i l r q false θ (k i false e)) (f δ))
    (λ δ e → one-side i l r r p q m δ (λ θ k → again i l r q true θ (k i true e)) (g δ))

  at-cell : (h : Natᴸ) (t : Listᴸ) (a b : Natᵖ) (p q m : Listᵖ) → a ⊔ⁿ b ≡ just a → Two t p q m → Two (consᴸ h t) (consᵖ a p) (consᵖ b q) (consᵖ a m)
  at-cell h t a b p q m e f δ = subst (λ u → δ ⊢ (u , tt) ≋ (demandᴸ (consᴸ h t) (consᵖ a m) , tt)) (sym (then-assoc H (λ _ → demandᴸ t p) _))
    (same-after H δ λ d → same-trans
      (same-after (demandᴸ t p) (final δ H d) λ c → passed-over (demandᴺ h b) _
        (has-read h a b _ e (followed δ _ H d (final-keeps (final δ H d) (demandᴸ t p) c))))
      (f (final δ H d)))
    where
    H = demandᴺ h a

read-twice : (t : Listᴸ) (p q m : Listᵖ) → Front p → p ⊔ˡ q ≡ just m → Two t p q m
read-twice-cell : (t : Listᴸ) (x : Nat) (b : Natᵖ) (p q m : Listᵖ) → Front p → wholeᴺ x ⊔ⁿ b ≡ just (wholeᴺ x) → p ⊔ˡ q ≡ just m
                → Two t (consᵖ (wholeᴺ x) p) (consᵖ b q) (consᵖ (wholeᴺ x) m)
read-twice t hole q m f e δ = subst (λ m → δ ⊢ (demandᴸ t q , tt) ≋ (demandᴸ t m , tt)) (cong (λ { nothing → q ; (just z) → z }) e) same-refl
read-twice t nilᵖ hole m f e δ = subst (λ m → δ ⊢ (_ , tt) ≋ (demandᴸ t m , tt)) (cong (λ { nothing → nilᵖ ; (just z) → z }) e) (dropped (demandᴸ t nilᵖ) δ)
read-twice t (consᵖ a p) hole m f e δ = subst (λ m → δ ⊢ (_ , tt) ≋ (demandᴸ t m , tt)) (cong (λ { nothing → consᵖ a p ; (just z) → z }) e) (dropped (demandᴸ t (consᵖ a p)) δ)
read-twice t nilᵖ (consᵖ _ _) m f e = ⊥-elim (nothing≢just e)
read-twice t (consᵖ _ _) nilᵖ m f e = ⊥-elim (nothing≢just e)
read-twice t nilᵖ nilᵖ m f e = subst (Two t nilᵖ nilᵖ) (cong (λ { nothing → nilᵖ ; (just z) → z }) e) (nil-twice t)
  where
  nil-twice : (t : Listᴸ) → Two t nilᵖ nilᵖ nilᵖ
  nil-twice nilᴸ            δ = same-refl
  nil-twice (consᴸ _ _)     δ = same-none (λ ()) (λ ())
  nil-twice (choiceᴸ i l r) δ = at-choice i l r nilᵖ nilᵖ nilᵖ (nil-twice l) (nil-twice r) δ
  nil-twice failᴸ           δ = same-none (λ ()) (λ ())
read-twice t (consᵖ a p) (consᵖ b q) m ((x , whole) , f) e = go (both-just consᵖ (a ⊔ⁿ b) (p ⊔ˡ q) e)
  where
  go : (Σ Natᵖ λ c → Σ Listᵖ λ s → (a ⊔ⁿ b ≡ just c) × (p ⊔ˡ q ≡ just s) × (consᵖ c s ≡ m)) → Two t (consᵖ a p) (consᵖ b q) m
  go (c , s , g , h , k) = subst (Two t (consᵖ a p) (consᵖ b q)) k (subst₂ (sym whole) (sym c≡) (read-twice-cell t x b p q s f joined h))
    where
    g′ : wholeᴺ x ⊔ⁿ b ≡ just c
    g′ = subst (λ a → a ⊔ⁿ b ≡ just c) whole g
    c≡ : c ≡ wholeᴺ x
    c≡ = whole-join x b c g′
    joined : wholeᴺ x ⊔ⁿ b ≡ just (wholeᴺ x)
    joined = trans g′ (cong just c≡)
    subst₂ : {a a′ c c′ : Natᵖ} → a′ ≡ a → c′ ≡ c → Two t (consᵖ a′ p) (consᵖ b q) (consᵖ c′ s) → Two t (consᵖ a p) (consᵖ b q) (consᵖ c s)
    subst₂ refl refl z = z
read-twice-cell nilᴸ            x b p q m f j e δ = same-none (λ ()) (λ ())
read-twice-cell (consᴸ h t)     x b p q m f j e   = at-cell h t (wholeᴺ x) b p q m j (read-twice t p q m f e)
read-twice-cell (choiceᴸ i l r) x b p q m f j e δ = at-choice i l r (consᵖ (wholeᴺ x) p) (consᵖ b q) (consᵖ (wholeᴺ x) m)
  (read-twice-cell l x b p q m f j e) (read-twice-cell r x b p q m f j e) δ
read-twice-cell failᴸ           x b p q m f j e δ = same-none (λ ()) (λ ())

------------------------------------------------------------------------
-- For any two parts, also a first one with gaps: what the join says, by lookups

module _ (t : Listᴸ) (p q : Listᵖ) where

  private
    two : Tree ⊤
    two = demandᴸ t p >>=ᵀ λ _ → demandᴸ t q
    law : {j : Maybe Listᵖ} → p ⊔ˡ q ≡ j → (ω : Decisions) → Serves (λ p → Succeeds ω (demandᴸ t p)) p q j
    law e ω = subst (Serves (λ p → Succeeds ω (demandᴸ t p)) p q) e (servesˡ ω t p q)

  read-twice-≈ : (m : Listᵖ) → p ⊔ˡ q ≡ just m → (δ : Decisions) → Corresponds δ two tt (demandᴸ t m) tt
  read-twice-≈ m e = same-reading (unique tts) (unique tts) two (demandᴸ t m)
    (λ ω z → let _ , x , y = follow-first ω (demandᴸ t p) _ z in fst (law e ω) x y)
    (λ ω z → let x , y = snd (law e ω) z in trans (follow-then ω (demandᴸ t p) _ x) y)

  never-both : p ⊔ˡ q ≡ nothing → (δ : Decisions) → Derivation δ two tt → ⊥
  never-both e δ d = let ω = final δ two d ; _ , x , y = follow-first ω (demandᴸ t p) _ (followed δ ω two d (into-refl ω)) in law e ω x y
