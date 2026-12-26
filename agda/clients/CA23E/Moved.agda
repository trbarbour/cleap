{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23E, the theorems. `carry` takes the position of a row at fuel `f` to the position
-- of the same row at `f + g`, and `carry-back` is its inverse. Each position stays in the
-- block of its old end, and only halted ends have rows that move. The request covers the tree.
module CA23E.Moved where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Bag using (from ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; decided)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA14C.Project using (size)
open import CA18D.Word using (Consistent ; need)
open import CA18D.Paths using (consistent≅)
open import CA19B.Table using (follow ; completions ; how-many)
open import CA20C.Ends using (End ; won ; ends ; endsC ; step ; Goes-on)
open import CA20C.Assign using (Named ; more ; drawn-bit ; assigned ; assigned-named ; fate)
open import CA20C.Partition using (Covers ; CoversC)
open import CA21G.Position
open import CA21G.Exact
open import CA23E.Numbers
open import CA23E.Carry

private variable
  A B : Set

------------------------------------------------------------------------
-- A result that is there

private
  the : A → Maybe A → A
  the _ (just x) = x
  the x nothing  = x

  given : {X : Set} (b : Bool) (x : X) {y : X} → only-if b x ≡ just y → (b ≡ true) × (x ≡ y)
  given true x {y} e = refl , cong (the y) e

------------------------------------------------------------------------
-- 1. Sizes at an open key

-- The rows after both bits of an open requested key are all the rows. CA21G's count of the
-- ends' rows says so for a tree with this one draw.
parts : (m : Nat) (ws : Keys m) (δ : Decisions) (i : ID) → decided i δ ≡ nothing → Named m ws i → block m δ ws ≡ block m ((i , false) ∷ δ) ws + block m ((i , true) ∷ δ) ws
parts m ws δ i u n = trans (sym (at nothing u (n , tt , tt))) (trans (size-++ (rows false) _) (plus (one false) (trans (size-++ (rows true) []) (trans (+-zero _) (one true)))))
  where
  e : Bool → End Nat
  e b = step i b ([] , won 0)
  rows : Bool → List (Place m Nat)
  rows b = map (_, e b) (completions m ws δ (fst (e b)))
  at : (c : Maybe Bool) → decided i δ ≡ c → (h : CoversC {A = Nat} c m ws δ i (ret 0) (ret 0)) → size (all-places m ws δ (endsC c 1 δ i (ret 0) (ret 0))) ≡ block m δ ws
  at c refl h = places-size m ws 1 δ (choice i (ret 0) (ret 0)) h
  one : (b : Bool) → size (rows b) ≡ block m ((i , b) ∷ δ) ws
  one b = trans (size-map _ (completions m ws δ (fst (e b)))) (trans (how-many m ws δ (fst (e b))) (sym (two^-power (need m ((i , b) ∷ δ) ws))))

-- A position on the true side, counted from the start of that side
rest-below : (m : Nat) (ws : Keys m) (δ : Decisions) (i : ID) → decided i δ ≡ nothing → Named m ws i → (k : Nat)
           → (k < block m ((i , false) ∷ δ) ws) ≡ false → (k < block m δ ws) ≡ true → ((k - block m ((i , false) ∷ δ) ws) < block m ((i , true) ∷ δ) ws) ≡ true
rest-below m ws δ i u n k q h = trans (sym (below-add s _ (k - s))) (trans (cong (_< (s + block m ((i , true) ∷ δ) ws)) (over s k q)) (trans (cong (k <_) (sym (parts m ws δ i u n))) h))
  where s = block m ((i , false) ∷ δ) ws

------------------------------------------------------------------------
-- 2. The rows that `place-at` gives

module _ (m : Nat) (ws : Keys m) where

  private
    row : (f : Nat) (δ : Decisions) (t : Tree A) → Nat → Bits m
    row f δ t k = fst (place-at m ws f δ t k)

    is-selected : (f : Nat) (δ : Decisions) (t : Tree A) (k : Nat) → (k < block m δ ws) ≡ true → selected m ws f δ t k ≡ just (place-at m ws f δ t k)
    is-selected f δ t k e = cong (λ b → only-if b (place-at m ws f δ t k)) e

  row-consistent : (f : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → (k : Nat) → (k < block m δ ws) ≡ true → Consistent m δ ws (row f δ t k)
  row-consistent f δ t h k e = selected-consistent m ws f δ t h k _ _ (is-selected f δ t k e)

  -- `rank-of` follows a function of the keys. Where that function takes the keys outside the
  -- request from makes no difference.
  rank-any : (f : Nat) (δ₀ δ : Decisions) (t : Tree A) → Covers m ws δ t → (ρ : Bits m) → Consistent m δ ws ρ
           → rank-of (assigned m ws δ₀ ρ) m ws f δ t ρ ≡ rank-of (assigned m ws δ ρ) m ws f δ t ρ
  rank-any f δ₀ δ t h ρ c = cong (the 0) (trans (sym (select-rank m ws f δ t h k ρ _ (trans (select-list m ws f δ t h k) (place-back δ₀ m ws f δ t h ρ c)))) (has-rank m ws f δ t h ρ c))
    where k = rank-of (assigned m ws δ₀ ρ) m ws f δ t ρ

  rank-anyC : (d : Maybe Bool) (f : Nat) (δ₀ δ : Decisions) (i : ID) (l r : Tree A) → decided i δ ≡ d → CoversC d m ws δ i l r → (ρ : Bits m) → Consistent m δ ws ρ
            → rank-ofC (assigned m ws δ₀ ρ) d m ws f δ i l r ρ ≡ rank-ofC (assigned m ws δ ρ) d m ws f δ i l r ρ
  rank-anyC d f δ₀ δ i l r refl h ρ c = rank-any f δ₀ δ (choice i l r) h ρ c

  -- The rank of the row at `k` is `k`.
  again-rank : (f : Nat) (δ₀ δ : Decisions) (t : Tree A) → Covers m ws δ t → (k : Nat) → (k < block m δ ws) ≡ true
             → rank-of (assigned m ws δ₀ (row f δ t k)) m ws f δ t (row f δ t k) ≡ k
  again-rank f δ₀ δ t h k e = trans (rank-any f δ₀ δ t h _ c) (cong (the 0) (trans (sym (has-rank m ws f δ t h _ c)) (select-rank m ws f δ t h k _ _ (is-selected f δ t k e))))
    where c = row-consistent f δ t h k e

  -- The row has the bit of the side that it is on.
  bit-of : (δ₀ δ : Decisions) (ρ : Bits m) (i : ID) (b : Bool) → Named m ws i → Consistent m ((i , b) ∷ δ) ws ρ → assigned m ws δ₀ ρ i ≡ b
  bit-of δ₀ δ ρ i b n c = let n′ , q = assigned-named m ws δ₀ ρ i n in trans q (drawn-bit m δ ws ρ i b c n′)

------------------------------------------------------------------------
-- 3. `carry` gives the row's rank at the larger fuel.

  carry-rank : (f g : Nat) (δ₀ δ : Decisions) (t : Tree A) → Covers m ws δ t → (k : Nat) → (k < block m δ ws) ≡ true
             → carry m ws f g δ t k ≡ rank-of (assigned m ws δ₀ (row f δ t k)) m ws (f + g) δ t (row f δ t k)
  carry-rank f g δ₀ δ t@(ret _) h k e = sym (again-rank f δ₀ δ t h k e)
  carry-rank f g δ₀ δ t@fail    h k e = sym (again-rank f δ₀ δ t h k e)
  carry-rank {A = A} f g δ₀ δ (choice i l r) h k e = go (decided i δ) refl f h
    where
    go : (c : Maybe Bool) → decided i δ ≡ c → (f : Nat) → CoversC c m ws δ i l r
       → carryC c m ws f g δ i l r k ≡ rank-ofC (assigned m ws δ₀ (fst (place-atC c m ws f δ i l r k))) c m ws (f + g) δ i l r (fst (place-atC c m ws f δ i l r k))
    go (just false) u f       h           = carry-rank f g δ₀ δ l h k e
    go (just true)  u f       h           = carry-rank f g δ₀ δ r h k e
    go nothing      u zero    h           = sym (rank-anyC nothing g δ₀ δ i l r u h (row-at m δ ws k) (row-consistent {A = Nat} 0 δ fail tt k e))
    go nothing      u (suc f) (n , p , q) = by (k < s) refl
      where
      s = block m ((i , false) ∷ δ) ws
      by : (b : Bool) → (k < s) ≡ b → carry-in b m ws f g δ i l r s k
         ≡ rank-ofC (assigned m ws δ₀ (fst (place-in b m ws f δ i l r s k))) nothing m ws (suc (f + g)) δ i l r (fst (place-in b m ws f δ i l r s k))
      by true  w = trans (carry-rank f g δ₀ ((i , false) ∷ δ) l p k w)
        (cong (λ b → rank-in (assigned m ws δ₀ (row f _ l k)) b m ws (f + g) δ i l r (row f _ l k)) (sym (bit-of δ₀ δ _ i false n (row-consistent f _ l p k w))))
      by false w = let w′ = rest-below m ws δ i u n k w e in trans (cong (s +_) (carry-rank f g δ₀ ((i , true) ∷ δ) r q (k - s) w′))
        (cong (λ b → rank-in (assigned m ws δ₀ (row f _ r (k - s))) b m ws (f + g) δ i l r (row f _ r (k - s))) (sym (bit-of δ₀ δ _ i true n (row-consistent f _ r q (k - s) w′))))

  back-rank : (f g : Nat) (δ₀ δ : Decisions) (t : Tree A) → Covers m ws δ t → (k : Nat) → (k < block m δ ws) ≡ true
            → carry-back m ws f g δ t k ≡ rank-of (assigned m ws δ₀ (row (f + g) δ t k)) m ws f δ t (row (f + g) δ t k)
  back-rank f g δ₀ δ t@(ret _) h k e = sym (again-rank f δ₀ δ t h k e)
  back-rank f g δ₀ δ t@fail    h k e = sym (again-rank f δ₀ δ t h k e)
  back-rank f g δ₀ δ (choice i l r) h k e = go (decided i δ) refl f h
    where
    go : (c : Maybe Bool) → decided i δ ≡ c → (f : Nat) → CoversC c m ws δ i l r
       → backC c m ws f g δ i l r k ≡ rank-ofC (assigned m ws δ₀ (fst (place-atC c m ws (f + g) δ i l r k))) c m ws f δ i l r (fst (place-atC c m ws (f + g) δ i l r k))
    go (just false) u f       h           = back-rank f g δ₀ δ l h k e
    go (just true)  u f       h           = back-rank f g δ₀ δ r h k e
    go nothing      u zero    h           = refl
    go nothing      u (suc f) (n , p , q) = by (k < s) refl
      where
      s = block m ((i , false) ∷ δ) ws
      by : (b : Bool) → (k < s) ≡ b → back-in b m ws f g δ i l r s k
         ≡ rank-ofC (assigned m ws δ₀ (fst (place-in b m ws (f + g) δ i l r s k))) nothing m ws (suc f) δ i l r (fst (place-in b m ws (f + g) δ i l r s k))
      by true  w = trans (back-rank f g δ₀ ((i , false) ∷ δ) l p k w)
        (cong (λ b → rank-in (assigned m ws δ₀ (row (f + g) _ l k)) b m ws f δ i l r (row (f + g) _ l k)) (sym (bit-of δ₀ δ _ i false n (row-consistent (f + g) _ l p k w))))
      by false w = let w′ = rest-below m ws δ i u n k w e in trans (cong (s +_) (back-rank f g δ₀ ((i , true) ∷ δ) r q (k - s) w′))
        (cong (λ b → rank-in (assigned m ws δ₀ (row (f + g) _ r (k - s))) b m ws f δ i l r (row (f + g) _ r (k - s))) (sym (bit-of δ₀ δ _ i true n (row-consistent (f + g) _ r q (k - s) w′))))

------------------------------------------------------------------------
-- 4. What a caller has

module _ (m : Nat) (ws : Keys m) (f g : Nat) (δ : Decisions) (t : Tree A) (h : Covers m ws δ t) where

  private
    Fate : Nat → Bits m → End A
    Fate f ρ = fate (assigned m ws δ ρ) f δ t

    in-range : (f : Nat) (k : Nat) {p : Place m A} → selected m ws f δ t k ≡ just p → ((k < block m δ ws) ≡ true) × (place-at m ws f δ t k ≡ p)
    in-range f k e = given (k < block m δ ws) (place-at m ws f δ t k) e

    ranked-at : (f : Nat) (ρ : Bits m) (k : Nat) → Consistent m δ ws ρ → k ≡ rank-of (assigned m ws δ ρ) m ws f δ t ρ → ranked m ws f δ t ρ ≡ just k
    ranked-at f ρ k c e = trans (has-rank m ws f δ t h ρ c) (cong just (sym e))

  -- The row at `k` with fuel `f` is at `carry k` with `f + g`, with its new route and fate.
  forward : (k : Nat) (ρ : Bits m) (e : End A) → selected m ws f δ t k ≡ just (ρ , e) → selected m ws (f + g) δ t (carry m ws f g δ t k) ≡ just (ρ , Fate (f + g) ρ)
  forward k ρ e s = rank-select m ws (f + g) δ t h ρ _ (ranked-at (f + g) ρ _ (selected-consistent m ws f δ t h k ρ e s)
    (trans (carry-rank m ws f g δ δ t h k (fst (in-range f k s))) (cong (λ ρ → rank-of (assigned m ws δ ρ) m ws (f + g) δ t ρ) (cong fst (snd (in-range f k s))))))

  -- The row at `k` with fuel `f + g` was at `carry-back k`.
  backward : (k : Nat) (ρ : Bits m) (e : End A) → selected m ws (f + g) δ t k ≡ just (ρ , e) → selected m ws f δ t (carry-back m ws f g δ t k) ≡ just (ρ , Fate f ρ)
  backward k ρ e s = rank-select m ws f δ t h ρ _ (ranked-at f ρ _ (selected-consistent m ws (f + g) δ t h k ρ e s)
    (trans (back-rank m ws f g δ δ t h k (fst (in-range (f + g) k s))) (cong (λ ρ → rank-of (assigned m ws δ ρ) m ws f δ t ρ) (cong fst (snd (in-range (f + g) k s))))))

  private
    here : (f : Nat) (k : Nat) → (k < block m δ ws) ≡ true → selected m ws f δ t k ≡ just (place-at m ws f δ t k)
    here f k e = cong (λ b → only-if b (place-at m ws f δ t k)) e

  carry-below : (k : Nat) → (k < block m δ ws) ≡ true → (carry m ws f g δ t k < block m δ ws) ≡ true
  carry-below k e = fst (in-range (f + g) _ (forward k _ _ (here f k e)))

  back-below : (k : Nat) → (k < block m δ ws) ≡ true → (carry-back m ws f g δ t k < block m δ ws) ≡ true
  back-below k e = fst (in-range f _ (backward k _ _ (here (f + g) k e)))

  -- One position for one row, at each fuel
  there-and-back : (k : Nat) → (k < block m δ ws) ≡ true → carry-back m ws f g δ t (carry m ws f g δ t k) ≡ k
  there-and-back k e = cong (the 0) (trans (sym (select-rank m ws f δ t h _ _ _ (backward _ _ _ (forward k _ _ (here f k e))))) (select-rank m ws f δ t h k _ _ (here f k e)))

  back-and-there : (k : Nat) → (k < block m δ ws) ≡ true → carry m ws f g δ t (carry-back m ws f g δ t k) ≡ k
  back-and-there k e = cong (the 0) (trans (sym (select-rank m ws (f + g) δ t h _ _ _ (forward _ _ _ (backward k _ _ (here (f + g) k e))))) (select-rank m ws (f + g) δ t h k _ _ (here (f + g) k e)))

-- Two increases are one, and none is none.
module _ (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) (h : Covers m ws δ t) where

  private
    here : (k : Nat) → (k < block m δ ws) ≡ true → selected m ws f δ t k ≡ just (place-at m ws f δ t k)
    here k e = cong (λ b → only-if b (place-at m ws f δ t k)) e

    ranked-same : {f f′ : Nat} → f ≡ f′ → {ρ : Bits m} {x : Maybe Nat} → ranked m ws f δ t ρ ≡ x → ranked m ws f′ δ t ρ ≡ x
    ranked-same refl p = p

  carry-twice : (g g′ k : Nat) → (k < block m δ ws) ≡ true → carry m ws (f + g) g′ δ t (carry m ws f g δ t k) ≡ carry m ws f (g + g′) δ t k
  carry-twice g g′ k e = cong (the 0) (trans
    (sym (ranked-same (+-assoc f g g′) (select-rank m ws ((f + g) + g′) δ t h _ _ _ (forward m ws (f + g) g′ δ t h _ _ _ (forward m ws f g δ t h k _ _ (here k e))))))
    (select-rank m ws (f + (g + g′)) δ t h _ _ _ (forward m ws f (g + g′) δ t h k _ _ (here k e))))

  carry-none : (k : Nat) → (k < block m δ ws) ≡ true → carry m ws f 0 δ t k ≡ k
  carry-none k e = cong (the 0) (trans
    (sym (ranked-same (+-zero f) (select-rank m ws (f + 0) δ t h _ _ _ (forward m ws f 0 δ t h k _ _ (here k e)))))
    (select-rank m ws f δ t h k _ _ (here k e)))
