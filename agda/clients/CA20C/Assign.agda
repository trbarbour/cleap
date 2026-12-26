{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20C, total assignments. A caller names a word of keys. An assignment is a row of
-- bits for it that is consistent with the decisions made before. `result` says what a plan
-- gives under an assignment, without a tree, a search or fuel.
module CA20C.Assign where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst ; _≅_ ; iso)
open import Kics.Runtime
open import CA14C.Program
open import CA18D.Word
open import CA18D.Paths using (Consistent-unique ; added-out ; added-in)
open import CA19B.Plan
open import CA20C.Ends

private variable
  A : Set

------------------------------------------------------------------------
-- The specification

draws : (n : Nat) → (ID → Bool) → Keys n → Bits n
draws zero    α _        = tt
draws (suc n) α (i , is) = α i , draws n α is

if-holds : Bool → A → Maybe A
if-holds true  v = just v
if-holds false v = nothing

side : Bool → A → A → A
side false x y = x
side true  x y = y

result-under : (ID → Bool) → Plan A → Maybe A
result-under α (block n ks gs g) = if-holds (satisfies n gs (draws n α ks)) (g (draws n α ks))
result-under α (split i p q)     = side (α i) (result-under α p) (result-under α q)

-- The assignment that a row stands for: its own keys first, then what was decided. Any
-- other key is `false`, and a plan that is covered never asks for one.
row-decisions : (m : Nat) → Keys m → Bits m → Decisions
row-decisions zero    _        _       = []
row-decisions (suc m) (i , is) (b , ρ) = (i , b) ∷ row-decisions m is ρ

or-false : Maybe Bool → Bool
or-false (just b) = b
or-false nothing  = false

assigned : (m : Nat) → Keys m → Decisions → Bits m → ID → Bool
assigned m ws δ ρ i = or-false (decided i (row-decisions m ws ρ ++ δ))

------------------------------------------------------------------------
-- The same on trees

runs : (ID → Bool) → Tree A → Maybe A
runs α (ret v)        = just v
runs α fail           = nothing
runs α (choice i l r) = side (α i) (runs α l) (runs α r)

private
  runs-test : (α : ID → Bool) (n : Nat) (gs : Guards n) (ρ : Bits n) (v : A) → runs α (test n gs ρ (ret v)) ≡ if-holds (satisfies n gs ρ) v
  runs-test α n []       ρ v = refl
  runs-test α n (g ∷ gs) ρ v = go (check n ρ g)
    where
    go : (b : Bool) → runs α (when b (test n gs ρ (ret v))) ≡ if-holds (b && satisfies n gs ρ) v
    go true  = runs-test α n gs ρ v
    go false = refl

  runs-draw : (α : ID → Bool) (n : Nat) (ks : Keys n) (k : Bits n → Tree A) → runs α (draw n ks k) ≡ runs α (k (draws n α ks))
  runs-draw α zero    _        k = refl
  runs-draw α (suc n) (i , is) k = go (α i)
    where
    go : (b : Bool) → side b (runs α (draw n is λ ρ → k (false , ρ))) (runs α (draw n is λ ρ → k (true , ρ))) ≡ runs α (k (b , draws n α is))
    go false = runs-draw α n is _
    go true  = runs-draw α n is _

runs-tree : (α : ID → Bool) (p : Plan A) → runs α (tree p) ≡ result-under α p
runs-tree α (block n ks gs g) = trans (runs-draw α n ks _) (runs-test α n gs (draws n α ks) (g (draws n α ks)))
runs-tree α (split i p q)     = go (α i)
  where
  go : (b : Bool) → side b (runs α (tree p)) (runs α (tree q)) ≡ side b (result-under α p) (result-under α q)
  go false = runs-tree α p
  go true  = runs-tree α q

------------------------------------------------------------------------
-- Following one assignment with fuel: a draw of an open key costs one unit.

fate  : (ID → Bool) → Nat → Decisions → Tree A → End A
fateC : (ID → Bool) → Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → End A
fate α f δ (ret v)        = [] , won v
fate α f δ fail           = [] , lost
fate α f δ (choice i l r) = fateC α (decided i δ) f δ i l r
fateC α (just false) f       δ i l r = fate α f δ l
fateC α (just true)  f       δ i l r = fate α f δ r
fateC α nothing      zero    δ i l r = [] , halted
fateC α nothing      (suc f) δ i l r = step i (α i) (side (α i) (fate α f ((i , false) ∷ δ) l) (fate α f ((i , true) ∷ δ) r))

Respects : (ID → Bool) → Decisions → Set
Respects α δ = (i : ID) (c : Bool) → decided i δ ≡ just c → α i ≡ c

respects-more : (α : ID → Bool) (δ : Decisions) (i : ID) (b : Bool) → α i ≡ b → Respects α δ → Respects α ((i , b) ∷ δ)
respects-more α δ i b e h j c u with sameID j i in q
... | true  = trans (cong α (sameID-sound j i q)) (trans e (cong or-false u))
... | false = h j c u

-- Where it doesn't halt, the fate has the result of the specification.
fate-result : (α : ID → Bool) (f : Nat) (δ : Decisions) (t : Tree A) → Respects α δ → Goes-on (snd (fate α f δ t)) → runs α t ≡ outcome-of (snd (fate α f δ t))
fate-result α f δ (ret v)        h g = refl
fate-result α f δ fail           h g = refl
fate-result {A} α f δ (choice i l r) h g = go (decided i δ) refl f g
  where
  go : (m : Maybe Bool) → decided i δ ≡ m → (f : Nat) → Goes-on (snd (fateC α m f δ i l r)) → side (α i) (runs α l) (runs α r) ≡ outcome-of (snd (fateC α m f δ i l r))
  go (just false) u f       g = trans (cong (λ b → side b (runs α l) (runs α r)) (h i false u)) (fate-result α f δ l h g)
  go (just true)  u f       g = trans (cong (λ b → side b (runs α l) (runs α r)) (h i true u)) (fate-result α f δ r h g)
  go nothing      u (suc f) g = by (α i) refl g
    where
    by : (b : Bool) → α i ≡ b → Goes-on (snd (side b (fate α f ((i , false) ∷ δ) l) (fate α f ((i , true) ∷ δ) r)))
       → side b (runs α l) (runs α r) ≡ outcome-of (snd (side b (fate α f ((i , false) ∷ δ) l) (fate α f ((i , true) ∷ δ) r)))
    by false e g = fate-result α f _ l (respects-more α δ i false e h) g
    by true  e g = fate-result α f _ r (respects-more α δ i true e h) g

------------------------------------------------------------------------
-- What a consistent row says at a key of the word

Named : (m : Nat) → Keys m → ID → Set
Named m ws i = Σ (Var m) λ x → key-at m ws x ≡ i

private
  at-position : (m : Nat) (δ : Decisions) (ws : Keys m) (ρ : Bits m) (x : Var m) → Presets m δ ws ρ → Preset (decided (key-at m ws x) δ) (look m ρ x)
  at-position (suc m) δ (i , is) (b , ρ) (inl _) (p , _) = p
  at-position (suc m) δ (i , is) (b , ρ) (inr x) (_ , q) = at-position m δ is ρ x q

  alias-at : (m : Nat) (i : ID) (b : Bool) (ws : Keys m) (ρ : Bits m) → Alias m i b ws ρ → (x : Var m) → key-at m ws x ≡ i → look m ρ x ≡ b
  alias-at (suc m) i b (j , js) (c , ρ) (s , _) (inl _) refl = sym (subst (λ t → Same t b c) (sameID-self j) s)
  alias-at (suc m) i b (j , js) (c , ρ) (_ , h) (inr x) e    = alias-at m i b js ρ h x e

  alias-from : (m : Nat) (i : ID) (b : Bool) (ws : Keys m) (ρ : Bits m) → ((x : Var m) → key-at m ws x ≡ i → look m ρ x ≡ b) → Alias m i b ws ρ
  alias-from zero    i b _        _       h = tt
  alias-from (suc m) i b (j , js) (c , ρ) h = here (sameID j i) refl , alias-from m i b js ρ λ x → h (inr x)
    where
    here : (t : Bool) → sameID j i ≡ t → Same t b c
    here true  e = sym (h (inl tt) (sameID-sound j i e))
    here false e = tt

  one-key : (m : Nat) (ws : Keys m) (ρ : Bits m) → Aliases m ws ρ → (x y : Var m) → key-at m ws x ≡ key-at m ws y → look m ρ x ≡ look m ρ y
  one-key (suc m) (i , is) (b , ρ) a       (inl _) (inl _) e = refl
  one-key (suc m) (i , is) (b , ρ) (a , _) (inl _) (inr y) e = sym (alias-at m i b is ρ a y (sym e))
  one-key (suc m) (i , is) (b , ρ) (a , _) (inr x) (inl _) e = alias-at m i b is ρ a x e
  one-key (suc m) (i , is) (b , ρ) (_ , q) (inr x) (inr y) e = one-key m is ρ q x y e

  newest : (i : ID) (b : Bool) (δ : Decisions) → decided i ((i , b) ∷ δ) ≡ just b
  newest i b δ with sameID i i | sameID-self i
  ... | true | _ = refl

bit-there : (m : Nat) (δ : Decisions) (ws : Keys m) (ρ : Bits m) (i : ID) (b : Bool) → decided i δ ≡ just b → Consistent m δ ws ρ
          → (x : Var m) → key-at m ws x ≡ i → look m ρ x ≡ b
bit-there m δ ws ρ i b u (p , _) x refl = sym (subst (λ n → Preset n (look m ρ x)) u (at-position m δ ws ρ x p))

-- One more decision, on an open key of the word: the row agrees with exactly one bit.
less : (m : Nat) (δ : Decisions) (ws : Keys m) (ρ : Bits m) (i : ID) (b : Bool) → decided i δ ≡ nothing → Consistent m ((i , b) ∷ δ) ws ρ → Consistent m δ ws ρ
less m δ ws ρ i b u (p , a) = snd (added-out m i b δ ws ρ u p) , a

more : (m : Nat) (δ : Decisions) (ws : Keys m) (ρ : Bits m) (i : ID) (b : Bool) (n : Named m ws i) → look m ρ (fst n) ≡ b → Consistent m δ ws ρ → Consistent m ((i , b) ∷ δ) ws ρ
more m δ ws ρ i b (y , k) e (p , a) = added-in m i b δ ws ρ (alias-from m i b ws ρ λ x h → trans (one-key m ws ρ a x y (trans h (sym k))) e) p , a

drawn-bit : (m : Nat) (δ : Decisions) (ws : Keys m) (ρ : Bits m) (i : ID) (b : Bool) → Consistent m ((i , b) ∷ δ) ws ρ → (n : Named m ws i) → look m ρ (fst n) ≡ b
drawn-bit m δ ws ρ i b c (y , k) = bit-there m ((i , b) ∷ δ) ws ρ i b (newest i b δ) c y k

divided : (m : Nat) (δ : Decisions) (ws : Keys m) (ρ : Bits m) (i : ID) → decided i δ ≡ nothing → Named m ws i
        → Consistent m δ ws ρ ≅ Consistent m ((i , false) ∷ δ) ws ρ ⊎ Consistent m ((i , true) ∷ δ) ws ρ
divided m δ ws ρ i u n = iso (λ c → go c (look m ρ (fst n)) refl) back (λ c → Consistent-unique m δ ws ρ _ c) λ s → there (back s) s (look m ρ (fst n)) refl
  where
  Both : Set
  Both = Consistent m ((i , false) ∷ δ) ws ρ ⊎ Consistent m ((i , true) ∷ δ) ws ρ
  go : Consistent m δ ws ρ → (b : Bool) → look m ρ (fst n) ≡ b → Both
  go c false e = inl (more m δ ws ρ i false n e c)
  go c true  e = inr (more m δ ws ρ i true n e c)
  back : Both → Consistent m δ ws ρ
  back (inl c) = less m δ ws ρ i false u c
  back (inr c) = less m δ ws ρ i true u c
  off : {P : Set} → false ≡ true → P
  off ()
  there : (c : Consistent m δ ws ρ) (s : Both) (b : Bool) (e : look m ρ (fst n) ≡ b) → go c b e ≡ s
  there c (inl d) false e = cong inl (Consistent-unique m _ ws ρ _ d)
  there c (inl d) true  e = off (trans (sym (drawn-bit m δ ws ρ i false d n)) e)
  there c (inr d) false e = off (trans (sym e) (drawn-bit m δ ws ρ i true d n))
  there c (inr d) true  e = cong inr (Consistent-unique m _ ws ρ _ d)

------------------------------------------------------------------------
-- The function `assigned` has the bits of the row, and the decisions made before

private
  from-row : (m : Nat) (ws : Keys m) (δ : Decisions) (ρ : Bits m) (i : ID)
           → (Σ (Named m ws i) λ n → decided i (row-decisions m ws ρ ++ δ) ≡ just (look m ρ (fst n))) ⊎ ((Named m ws i → ⊥) × (decided i (row-decisions m ws ρ ++ δ) ≡ decided i δ))
  from-row zero    _        δ _       i = inr ((λ ()) , refl)
  from-row (suc m) (j , js) δ (b , ρ) i with sameID i j in q
  ... | true  = inl ((inl tt , sym (sameID-sound i j q)) , refl)
  ... | false with from-row m js δ ρ i
  ...   | inl ((x , k) , e) = inl ((inr x , k) , e)
  ...   | inr (no-key , e)  = inr ((λ { (inl _ , k) → other k ; (inr x , k) → no-key (x , k) }) , e)
    where
    other : j ≡ i → ⊥
    other refl with trans (sym (sameID-self i)) q
    ... | ()

assigned-named : (m : Nat) (ws : Keys m) (δ : Decisions) (ρ : Bits m) (i : ID) → Named m ws i → Σ (Named m ws i) λ n → assigned m ws δ ρ i ≡ look m ρ (fst n)
assigned-named m ws δ ρ i n with from-row m ws δ ρ i
... | inl (k , e) = k , cong or-false e
... | inr (h , _) = ⊥-elim (h n)

assigned-respects : (m : Nat) (ws : Keys m) (δ : Decisions) (ρ : Bits m) → Consistent m δ ws ρ → Respects (assigned m ws δ ρ) δ
assigned-respects m ws δ ρ c i b u with from-row m ws δ ρ i
... | inl ((x , k) , e) = trans (cong or-false e) (bit-there m δ ws ρ i b u c x k)
... | inr (_ , e)       = cong or-false (trans e u)
