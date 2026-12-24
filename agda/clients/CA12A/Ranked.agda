{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12A, the results for one tree: `ranked f` returns the occurrences whose
-- price is at most f, each once, by price and from the left. Its status is the one of
-- the depth-first search. A larger budget only adds at the end.
module CA12A.Ranked where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA10E.Budgets
open import CA10E.Fuel using (searched; need; enough; needed; persists)
open import CA11E.Price
open import CA12A.Layers
open import CA12A.Account
open import CA12A.Order

private variable
  A : Set
  v w : A

------------------------------------------------------------------------
-- The status is compared with that of the reference. Prices don't enter.

private
  both-assoc : (p q r : Status) → both (both p q) r ≡ both p (both q r)
  both-assoc exhausted q r = refl
  both-assoc cut       q r = refl

  -- The reference, run on every subtree of a layer
  overall : Nat → Layer A → Status
  overall f []             = exhausted
  overall f (item δ t ∷ F) = both (status (search f δ t)) (overall f F)

  stage-status : Nat → Stage A → Status
  stage-status f       (answer _)       = exhausted
  stage-status f       dead             = exhausted
  stage-status zero    (opened _ _ _ _) = cut
  stage-status (suc f) (opened δ i l r) = both (status (search f ((i , false) ∷ δ) l)) (status (search f ((i , true) ∷ δ) r))

  settled-status  : (f : Nat) (δ : Decisions) (t : Tree A) → status (search f δ t) ≡ stage-status f (settle δ t)
  settled-statusC : (d : Maybe Bool) (f : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → status (searchC d f δ i l r) ≡ stage-status f (settleC d δ i l r)
  settled-status f δ (ret _)        = refl
  settled-status f δ (choice i l r) = settled-statusC (decided i δ) f δ i l r
  settled-status f δ fail           = refl
  settled-statusC (just false) f       δ i l r = settled-status f δ l
  settled-statusC (just true)  f       δ i l r = settled-status f δ r
  settled-statusC nothing      zero    δ i l r = refl
  settled-statusC nothing      (suc f) δ i l r = refl

  none-left : (F : Layer A) → overall zero F ≡ finished (waiting (sweep F))
  none-left []             = refl
  none-left (item δ t ∷ F) = trans (cong (λ s → both s (overall zero F)) (settled-status zero δ t)) (go (settle δ t))
    where
    go : (s : Stage _) → both (stage-status zero s) (overall zero F) ≡ finished (waiting (staged s ⟫ sweep F))
    go (answer _)       = none-left F
    go dead             = none-left F
    go (opened _ _ _ _) = refl

  next-layer : (f : Nat) (F : Layer A) → overall (suc f) F ≡ overall f (waiting (sweep F))
  next-layer f []             = refl
  next-layer f (item δ t ∷ F) = trans (cong (λ s → both s (overall (suc f) F)) (settled-status (suc f) δ t)) (go (settle δ t))
    where
    go : (s : Stage _) → both (stage-status (suc f) s) (overall (suc f) F) ≡ overall f (waiting (staged s ⟫ sweep F))
    go (answer _)       = next-layer f F
    go dead             = next-layer f F
    go (opened ε i l r) = trans (both-assoc (status (search f _ l)) _ _) (cong (λ s → both (status (search f _ l)) (both (status (search f _ r)) s)) (next-layer f F))

  all-layers : (f : Nat) (F : Layer A) → finished (waiting (layers f F)) ≡ overall f F
  all-layers f       []        = refl
  all-layers zero    G@(_ ∷ _) = sym (none-left G)
  all-layers (suc f) G@(_ ∷ _) = trans (all-layers f (waiting (sweep G))) (sym (next-layer f G))

same-status : (f : Nat) (δ : Decisions) (t : Tree A) → status (ranked f δ t) ≡ status (search f δ t)
same-status f δ t = trans (all-layers f (start δ t)) (unit (status (search f δ t)))
  where
  unit : (s : Status) → both s exhausted ≡ s
  unit exhausted = refl
  unit cut       = refl

------------------------------------------------------------------------
-- The reader of the positions, and its laws

alone : (δ : Decisions) (t : Tree A) → Behind (start δ t) v ≅ Derivation δ t v
alone δ t = ⊎-unitʳ

-- Every derivation is behind one returned position, or behind one waiting subtree.
divided : (f : Nat) (δ : Decisions) (t : Tree A) → Split (layers f (start δ t)) v ≅ Derivation δ t v
divided f δ t = accounted f (start δ t) ∘≅ alone δ t

readˡ : (f : Nat) (δ : Decisions) (t : Tree A) → v ∈ answers (ranked f δ t) → Derivation δ t v
readˡ f δ t x = to (divided f δ t) (inl x)

private
  its-price : (δ : Decisions) (t : Tree A) (b : Behind (start δ t) v) → price δ t (to (alone δ t) b) ≡ cost (start δ t) b
  its-price δ t (inl _) = refl

  too-much : (f k : Nat) → suc f + k ≤ f → ⊥
  too-much (suc f) k p = too-much f k p

paidˡ : (f : Nat) (δ : Decisions) (t : Tree A) (x : v ∈ answers (ranked f δ t)) → price δ t (readˡ f δ t x) ≤ f
paidˡ f δ t x = subst (_≤ f) (sym (its-price δ t (to (accounted f (start δ t)) (inl x)))) (within f (start δ t) x)

-- What a waiting subtree holds costs the budget, 1, and what it costs there.
waiting-price : (f : Nat) (δ : Decisions) (t : Tree A) (b : Behind (waiting (layers f (start δ t))) v)
              → price δ t (to (divided f δ t) (inr b)) ≡ suc f + cost (waiting (layers f (start δ t))) b
waiting-price f δ t b = trans (its-price δ t (to (accounted f (start δ t)) (inr b))) (beyond f (start δ t) b)

boughtˡ : (f : Nat) (δ : Decisions) (t : Tree A) (d : Derivation δ t v) → price δ t d ≤ f → Σ (v ∈ answers (ranked f δ t)) λ x → readˡ f δ t x ≡ d
boughtˡ {v = v} f δ t d p = side (from (divided f δ t) d) (to-from (divided f δ t) d)
  where
  side : (x : Split (layers f (start δ t)) v) → to (divided f δ t) x ≡ d → Σ (v ∈ answers (ranked f δ t)) λ x → readˡ f δ t x ≡ d
  side (inl x) e = x , e
  side (inr b) e = ⊥-elim (too-much f _ (subst (_≤ f) (trans (cong (price δ t) (sym e)) (waiting-price f δ t b)) p))

read-onceˡ : (f : Nat) (δ : Decisions) (t : Tree A) (x y : v ∈ answers (ranked f δ t)) → readˡ f δ t x ≡ readˡ f δ t y → x ≡ y
read-onceˡ f δ t x y e = cong (λ { (inl z) → z ; (inr _) → x })
  (trans (sym (from-to (divided f δ t) (inl x))) (trans (cong (from (divided f δ t)) e) (from-to (divided f δ t) (inl y))))

searchedˡ : (δ : Decisions) (t : Tree A) → Provider (Derivation δ t)
searchedˡ δ t = record
  { at       = λ f → ranked f δ t
  ; read     = λ f → readˡ f δ t
  ; distinct = λ f → read-onceˡ f δ t
  ; complete = λ f e d → boughtˡ f δ t d (≤-trans (price δ t d) (need δ t) f (price≤need δ t d)
      (needed f δ t (subst Exhausted (same-status f δ t) e)))
  }

searchedˡ-priced : (δ : Decisions) (t : Tree A) → Priced (searchedˡ δ t) (λ _ → price δ t)
searchedˡ-priced δ t = record { pays = λ f → paidˡ f δ t ; buys = λ f → boughtˡ f δ t }

-- The occurrences are those of the depth-first search at the same fuel, with the same derivations.
as-depth-first : (f : Nat) (δ : Decisions) (t : Tree A) → v ∈ answers (ranked f δ t) ≅ v ∈ answers (search f δ t)
as-depth-first f δ t = same-occurrences (searchedˡ-priced δ t) (searched-priced δ t) f

as-depth-first-read : (f : Nat) (δ : Decisions) (t : Tree A) (x : v ∈ answers (ranked f δ t)) → sound f δ t (to (as-depth-first f δ t) x) ≡ readˡ f δ t x
as-depth-first-read f δ t = same-occurrences-read (searchedˡ-priced δ t) (searched-priced δ t) f

------------------------------------------------------------------------
-- The order

by-price : (f : Nat) (δ : Decisions) (t : Tree A) (x : v ∈ answers (ranked f δ t)) (y : w ∈ answers (ranked f δ t)) → x earlier y
         → (suc (price δ t (readˡ f δ t x)) ≤ price δ t (readˡ f δ t y))
         ⊎ ((price δ t (readˡ f δ t x) ≡ price δ t (readˡ f δ t y)) × Before δ t (readˡ f δ t x) (readˡ f δ t y))
by-price {v = v} {w} f δ t x y p = go (to (accounted f (start δ t)) (inl x)) (to (accounted f (start δ t)) (inl y)) (layered-order f (start δ t) x y p)
  where
  go : (b : Behind (start δ t) v) (c : Behind (start δ t) w) → Precedes (start δ t) b c
     → (suc (price δ t (to (alone δ t) b)) ≤ price δ t (to (alone δ t) c)) ⊎ ((price δ t (to (alone δ t) b) ≡ price δ t (to (alone δ t) c)) × Before δ t (to (alone δ t) b) (to (alone δ t) c))
  go (inl _) (inl _) q = q

nondecreasing : (f : Nat) (δ : Decisions) (t : Tree A) (x : v ∈ answers (ranked f δ t)) (y : w ∈ answers (ranked f δ t)) → x earlier y
              → price δ t (readˡ f δ t x) ≤ price δ t (readˡ f δ t y)
nondecreasing f δ t x y p with by-price f δ t x y p
... | inl q       = less (price δ t (readˡ f δ t x)) (price δ t (readˡ f δ t y)) q
  where
  less : (m n : Nat) → suc m ≤ n → m ≤ n
  less zero    n       q = tt
  less (suc m) (suc n) q = less m n q
... | inr (e , _) = subst (price δ t (readˡ f δ t x) ≤_) e (≤-refl (price δ t (readˡ f δ t x)))

------------------------------------------------------------------------
-- Going on from what waits is the same as a larger budget from the start

private
  ++-assoc : (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-assoc []       ys zs = refl
  ++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

  ++-[] : (xs : List A) → xs ++ [] ≡ xs
  ++-[] []       = refl
  ++-[] (x ∷ xs) = cong (x ∷_) (++-[] xs)

resumed : (f g : Nat) (F : Layer A) → resume g (layers f F) ≡ layers (suc (f + g)) F
resumed f       g []        = refl
resumed zero    g G@(_ ∷ _) = refl
resumed (suc f) g G@(_ ∷ _) = trans
  (cong (λ xs → state xs (waiting (layers g (waiting (layers f N))))) (++-assoc (found (sweep G)) (found (layers f N)) (found (layers g (waiting (layers f N))))))
  (cong (λ s → state (found (sweep G) ++ found s) (waiting s)) (resumed f g N))
  where N = waiting (sweep G)

-- So the old answers are the beginning of the new ones.
extended : (f m : Nat) (δ : Decisions) (t : Tree A) → f ≤ m → Σ (List A) λ more → answers (ranked m δ t) ≡ answers (ranked f δ t) ++ more
extended {A} f m δ t p = go (split f m p)
  where
  split : (f m : Nat) → f ≤ m → (f ≡ m) ⊎ Σ Nat λ g → suc (f + g) ≡ m
  split zero    zero    p = inl refl
  split zero    (suc m) p = inr (m , refl)
  split (suc f) (suc m) p with split f m p
  ... | inl e       = inl (cong suc e)
  ... | inr (g , e) = inr (g , cong suc e)
  go : (f ≡ m) ⊎ Σ Nat (λ g → suc (f + g) ≡ m) → Σ (List A) λ more → answers (ranked m δ t) ≡ answers (ranked f δ t) ++ more
  go (inl refl)       = [] , sym (++-[] _)
  go (inr (g , refl)) = found (layers g (waiting (layers f (start δ t)))) , cong found (sym (resumed f g (start δ t)))

persistsˡ : (δ : Decisions) (t : Tree A) → Persistent (searchedˡ δ t)
persistsˡ δ t n m p e = subst Exhausted (sym (same-status m δ t)) (persists δ t n m p (subst Exhausted (same-status n δ t) e))
