{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25H, the theorems. A page in the order of the request shows the same assignments at
-- every fuel, each at its place, for every request. With more fuel a finished row is
-- unchanged, and a halted one has a longer route. The saved page goes over exactly.
module CA25H.Exact where

open import Kics.Base
open import Kics.Bag using (_≅_ ; each ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; decided)
open import CA14C.Order using (each-map)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA18D.Word using (need)
open import CA19B.Plan using (Route)
open import CA20C.Assign using (assigned ; fate ; fateC ; side)
open import CA20C.Ends using (End ; won ; lost ; halted ; Goes-on ; ends)
open import CA20C.Order using (assignments)
open import CA20C.Partition using (Covers)
open import CA21G.Exact using (all-places)
open import CA21G.Position using (Place)
open import CA22G.Exact using (_!_ ; mapped)
open import CA22G.Success using (ladder)
open import CA24L.Exact using (permuted)
open import CA24L.Slice
open import CA25H.Follow

private variable
  A B C : Set

private
  map-map : (g : B → C) (h : A → B) (xs : List A) → map g (map h xs) ≡ map (λ x → g (h x)) xs
  map-map g h []       = refl
  map-map g h (x ∷ xs) = cong (g (h x) ∷_) (map-map g h xs)

  map-same : (g h : A → B) → ((x : A) → g x ≡ h x) → (xs : List A) → map g xs ≡ map h xs
  map-same g h e []       = refl
  map-same g h e (x ∷ xs) = trans (cong (_∷ map g xs) (e x)) (cong (h x ∷_) (map-same g h e xs))

  !-map : (g : A → B) (xs : List A) (k : Nat) → map g xs ! k ≡ mapped g (xs ! k)
  !-map g []       k       = refl
  !-map g (x ∷ xs) zero    = refl
  !-map g (x ∷ xs) (suc k) = !-map g xs k

  ++-assoc : (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-assoc []       ys zs = refl
  ++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

  ++-nil : (xs : List A) → xs ++ [] ≡ xs
  ++-nil []       = refl
  ++-nil (x ∷ xs) = cong (x ∷_) (++-nil xs)

------------------------------------------------------------------------
-- 1. One path

as-end : Path A → End A
as-end (r , s) = r , ending s

walked-fate : (α : ID → Bool) (f : Nat) (δ : Decisions) (t : Tree A) → as-end (walked α f δ t) ≡ fate α f δ t
walked-fate α f δ (ret _) = refl
walked-fate α f δ fail    = refl
walked-fate α f δ (choice i l r) = go (decided i δ) f
  where
  go : (c : Maybe Bool) (f : Nat) → as-end (walkedC α c f δ i l r) ≡ fateC α c f δ i l r
  go (just false) f       = walked-fate α f δ l
  go (just true)  f       = walked-fate α f δ r
  go nothing      zero    = refl
  go nothing      (suc f) = by (α i)
    where
    longer : Bool → End _ → End _
    longer b (r , k) = (i , b) ∷ r , k
    by : (b : Bool) → as-end (drew i b (side b (walked α f ((i , false) ∷ δ) l) (walked α f ((i , true) ∷ δ) r)))
       ≡ longer b (side b (fate α f ((i , false) ∷ δ) l) (fate α f ((i , true) ∷ δ) r))
    by false = cong (longer false) (walked-fate α f _ l)
    by true  = cong (longer true) (walked-fate α f _ r)

private
  further-drew : (α : ID → Bool) (g : Nat) (i : ID) (b : Bool) (p : Path A) → further α g (drew i b p) ≡ drew i b (further α g p)
  further-drew α g i b (r , gave _)        = refl
  further-drew α g i b (r , failed)        = refl
  further-drew α g i b (r , waits _ _ _ _) = refl

-- To go on is the same as to have had all the fuel from the start, also in what is saved.
further-walked : (α : ID → Bool) (f g : Nat) (δ : Decisions) (t : Tree A) → further α g (walked α f δ t) ≡ walked α (f + g) δ t
further-walked α f g δ (ret _) = refl
further-walked α f g δ fail    = refl
further-walked α f g δ (choice i l r) = go (decided i δ) f
  where
  go : (c : Maybe Bool) (f : Nat) → further α g (walkedC α c f δ i l r) ≡ walkedC α c (f + g) δ i l r
  go (just false) f       = further-walked α f g δ l
  go (just true)  f       = further-walked α f g δ r
  go nothing      zero    = refl
  go nothing      (suc f) = trans (further-drew α g i (α i) (side (α i) L R)) (cong (drew i (α i)) (by (α i)))
    where
    L = walked α f ((i , false) ∷ δ) l
    R = walked α f ((i , true) ∷ δ) r
    by : (b : Bool) → further α g (side b L R) ≡ side b (walked α (f + g) ((i , false) ∷ δ) l) (walked α (f + g) ((i , true) ∷ δ) r)
    by false = further-walked α f g _ l
    by true  = further-walked α f g _ r

------------------------------------------------------------------------
-- 2. What more fuel changes at one row

-- A finished end is the same. A halted one keeps its route as the beginning of the new one.
Changes : End A → End A → Set
Changes e e′ = (Goes-on (snd e) → e′ ≡ e) × Σ Route λ s → fst e′ ≡ fst e ++ s

further-changes : (α : ID → Bool) (g : Nat) (p : Path A) → Changes (as-end p) (as-end (further α g p))
further-changes α g (r , gave _)        = (λ _ → refl) , [] , sym (++-nil r)
further-changes α g (r , failed)        = (λ _ → refl) , [] , sym (++-nil r)
further-changes α g (r , waits δ i x y) = (λ ()) , fst (walkedC α nothing g δ i x y) , refl

fate-changes : (α : ID → Bool) (f g : Nat) (δ : Decisions) (t : Tree A) → Changes (fate α f δ t) (fate α (f + g) δ t)
fate-changes α f g δ t = subst (λ e → Changes e (fate α (f + g) δ t)) (walked-fate α f δ t) (subst (Changes (as-end (walked α f δ t)))
  (trans (cong as-end (further-walked α f g δ t)) (walked-fate α (f + g) δ t)) (further-changes α g (walked α f δ t)))

-- One unit is enough for a halted path to draw the key that it waits for, so its route does
-- get longer. It had spent all its fuel.
halted-grows : (α : ID → Bool) (f g : Nat) (δ : Decisions) (t : Tree A) → snd (fate α f δ t) ≡ halted
             → Σ (ID × Bool) λ d → Σ Route λ s → fst (fate α (f + suc g) δ t) ≡ fst (fate α f δ t) ++ (d ∷ s)
halted-grows α f g δ t e = subst (λ x → Σ (ID × Bool) λ d → Σ Route λ s → fst x ≡ fst (fate α f δ t) ++ (d ∷ s)) (trans (cong as-end (further-walked α f (suc g) δ t)) (walked-fate α (f + suc g) δ t))
  (subst (λ x → Σ (ID × Bool) λ d → Σ Route λ s → fst (as-end (further α (suc g) (walked α f δ t))) ≡ fst x ++ (d ∷ s)) (walked-fate α f δ t)
    (go (walked α f δ t) (trans (cong snd (walked-fate α f δ t)) e)))
  where
  go : (p : Path _) → snd (as-end p) ≡ halted → Σ (ID × Bool) λ d → Σ Route λ s → fst (as-end (further α (suc g) p)) ≡ fst (as-end p) ++ (d ∷ s)
  go (r , gave _)        ()
  go (r , failed)        ()
  go (r , waits δ i x y) _ = _ , _ , refl

length : List A → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

halted-spent : (α : ID → Bool) (f : Nat) (δ : Decisions) (t : Tree A) → snd (fate α f δ t) ≡ halted → length (fst (fate α f δ t)) ≡ f
halted-spent α f δ (ret _) ()
halted-spent α f δ fail    ()
halted-spent α f δ (choice i l r) = go (decided i δ) f
  where
  go : (c : Maybe Bool) (f : Nat) → snd (fateC α c f δ i l r) ≡ halted → length (fst (fateC α c f δ i l r)) ≡ f
  go (just false) f       e = halted-spent α f δ l e
  go (just true)  f       e = halted-spent α f δ r e
  go nothing      zero    e = refl
  go nothing      (suc f) e = cong suc (by (α i) e)
    where
    by : (b : Bool) → snd (side b (fate α f ((i , false) ∷ δ) l) (fate α f ((i , true) ∷ δ) r)) ≡ halted
       → length (fst (side b (fate α f ((i , false) ∷ δ) l) (fate α f ((i , true) ∷ δ) r))) ≡ f
    by false e = halted-spent α f _ l e
    by true  e = halted-spent α f _ r e

------------------------------------------------------------------------
-- 3. The page. No coverage is needed here.

module _ (m : Nat) (ws : Keys m) (δ : Decisions) (k n : Nat) where

  private
    ρs = take n (rows-from m δ ws (ladder (need m δ ws)) k)

  -- The rows depend on the request, the earlier decisions, the offset and the length alone:
  -- not on the fuel, and not on the tree.
  the-rows : (f : Nat) (t : Tree A) → map fst (slice m ws f δ t k n) ≡ ρs
  the-rows f t = trans (map-map fst (own-place m ws f δ t) ρs) (map-id ρs)
    where
    map-id : (xs : List A) → map (λ x → x) xs ≡ xs
    map-id []       = refl
    map-id (x ∷ xs) = cong (x ∷_) (map-id xs)

  same-rows : (f f′ : Nat) (t : Tree A) (t′ : Tree B) → map fst (slice m ws f δ t k n) ≡ map fst (slice m ws f′ δ t′ k n)
  same-rows f f′ t t′ = trans (the-rows f t) (sym (the-rows f′ t′))

  -- The saved page shows CA24L's slice, and brought up to date it is the page that a new
  -- start with all the fuel would have saved.
  opened-slice : (f : Nat) (t : Tree A) → seen (opened m ws f δ t k n) ≡ slice m ws f δ t k n
  opened-slice f t = trans (map-map _ _ ρs) (map-same _ _ (λ ρ → cong (ρ ,_) (walked-fate (assigned m ws δ ρ) f δ t)) ρs)

  refreshed-opened : (f g : Nat) (t : Tree A) → refreshed m ws δ g (opened m ws f δ t k n) ≡ opened m ws (f + g) δ t k n
  refreshed-opened f g t = trans (map-map _ _ ρs) (map-same _ _ (λ ρ → cong (ρ ,_) (further-walked (assigned m ws δ ρ) f g δ t)) ρs)

  refreshed-slice : (f g : Nat) (t : Tree A) → seen (refreshed m ws δ g (opened m ws f δ t k n)) ≡ slice m ws (f + g) δ t k n
  refreshed-slice f g t = trans (cong seen (refreshed-opened f g t)) (opened-slice (f + g) t)

  -- Place by place: the row at `j` is the same, and its end changes as `Changes` says.
  at-place : (f g : Nat) (t : Tree A) (j : Nat) (ρ : Bits m) (e : End A) → slice m ws f δ t k n ! j ≡ just (ρ , e)
           → Σ (End A) λ e′ → (slice m ws (f + g) δ t k n ! j ≡ just (ρ , e′)) × Changes e e′
  at-place {A} f g t j ρ e h = go (ρs ! j) refl
    where
    given : {x y : Place m A} → just x ≡ just y → x ≡ y
    given {x} q = cong (the x) q
      where
      the : Place m A → Maybe (Place m A) → Place m A
      the _ (just x) = x
      the x nothing  = x
    go : (o : Maybe (Bits m)) → ρs ! j ≡ o → Σ (End A) λ e′ → (slice m ws (f + g) δ t k n ! j ≡ just (ρ , e′)) × Changes e e′
    go nothing  q = ⊥-elim (no (trans (sym (trans (!-map _ ρs j) (cong (mapped (own-place m ws f δ t)) q))) h))
      where
      no : nothing ≡ just (ρ , e) → ⊥
      no ()
    go (just σ) q = let p = given (trans (sym (trans (!-map _ ρs j) (cong (mapped (own-place m ws f δ t)) q))) h) in
      fate (assigned m ws δ σ) (f + g) δ t
      , trans (trans (!-map _ ρs j) (cong (mapped (own-place m ws (f + g) δ t)) q)) (cong (λ σ → just (σ , fate (assigned m ws δ _) (f + g) δ t)) (cong fst p))
      , subst (λ e → Changes e (fate (assigned m ws δ σ) (f + g) δ t)) (cong snd p) (fate-changes (assigned m ws δ σ) f g δ t)

  -- A page without a halted row is final.
  final : (f g : Nat) (t : Tree A) → ((p : Place m A) → p ∈ slice m ws f δ t k n → Goes-on (snd (snd p))) → slice m ws (f + g) δ t k n ≡ slice m ws f δ t k n
  final {A} f g t = go ρs
    where
    go : (xs : List (Bits m)) → ((p : Place m A) → p ∈ map (own-place m ws f δ t) xs → Goes-on (snd (snd p))) → map (own-place m ws (f + g) δ t) xs ≡ map (own-place m ws f δ t) xs
    go []       h = refl
    go (ρ ∷ xs) h = trans (cong (_∷ _) (cong (ρ ,_) (fst (fate-changes (assigned m ws δ ρ) f g δ t) (h _ (inl refl))))) (cong (_ ∷_) (go xs λ p i → h p (inr i)))

------------------------------------------------------------------------
-- 4. Where coverage comes in: only then is the table, at each fuel, a list of all completions
-- of the tree's paths, each exactly once.

completions-at : (m : Nat) (ws : Keys m) (δ : Decisions) (t : Tree A) → Covers m ws δ t → (f : Nat) (p : Place m A) → p ∈ table m ws f δ t ≅ p ∈ all-places m ws δ (ends f δ t)
completions-at m ws δ t h f = permuted m ws f δ t h

------------------------------------------------------------------------
-- 5. The rows that won. The old ones stay, in the same order, but others come between them.

won-row : {m : Nat} → Place m A → List (Bits m × (Route × A))
won-row (ρ , r , won v)  = (ρ , r , v) ∷ []
won-row (ρ , r , lost)   = []
won-row (ρ , r , halted) = []

successes : (m : Nat) → Keys m → Nat → Decisions → Tree A → List (Bits m × (Route × A))
successes m ws f δ t = each (table m ws f δ t) won-row

-- `xs` is `ys` with some of its members left out.
data Within {A : Set} : List A → List A → Set where
  none : Within [] []
  both : {x : A} {xs ys : List A} → Within xs ys → Within (x ∷ xs) (x ∷ ys)
  new  : {y : A} {xs ys : List A} → Within xs ys → Within xs (y ∷ ys)

private
  beside : {xs xs′ ys ys′ : List A} → Within xs xs′ → Within ys ys′ → Within (xs ++ ys) (xs′ ++ ys′)
  beside none     w = w
  beside (both v) w = both (beside v w)
  beside (new v)  w = new (beside v w)

  every : (xs : List A) → Within xs xs
  every []       = none
  every (x ∷ xs) = both (every xs)

  nothing-yet : (xs : List A) → Within [] xs
  nothing-yet []       = none
  nothing-yet (x ∷ xs) = new (nothing-yet xs)

  one-row : {m : Nat} (ρ : Bits m) (e e′ : End A) → Changes e e′ → Within (won-row (ρ , e)) (won-row (ρ , e′))
  one-row ρ (r , won v)  e′ (h , _) = subst (λ x → Within (won-row (ρ , r , won v)) (won-row (ρ , x))) (sym (h tt)) (every _)
  one-row ρ (r , lost)   e′ _       = nothing-yet _
  one-row ρ (r , halted) e′ _       = nothing-yet _

winners-stay : (m : Nat) (ws : Keys m) (f g : Nat) (δ : Decisions) (t : Tree A) → Within (successes m ws f δ t) (successes m ws (f + g) δ t)
winners-stay {A} m ws f g δ t = subst (λ xs → Within xs (successes m ws (f + g) δ t)) (sym (each-map (own-place m ws f δ t) won-row (assignments m ws δ)))
  (subst (Within (each (assignments m ws δ) λ ρ → won-row (own-place m ws f δ t ρ))) (sym (each-map (own-place m ws (f + g) δ t) won-row (assignments m ws δ))) (go (assignments m ws δ)))
  where
  go : (xs : List (Bits m)) → Within (each xs λ ρ → won-row (own-place m ws f δ t ρ)) (each xs λ ρ → won-row (own-place m ws (f + g) δ t ρ))
  go []       = none
  go (ρ ∷ xs) = beside (one-row ρ _ _ (fate-changes (assigned m ws δ ρ) f g δ t)) (go xs)
