{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12A, the order of the answers: by price, and at one price from left to
-- right in the tree. The second is also the order of the depth-first search.
module CA12A.Order where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA10E.Budgets using (index)
open import CA11E.Price using (price)
open import CA12A.Layers
open import CA12A.Account

private variable
  A : Set
  v w : A

------------------------------------------------------------------------
-- The left-to-right order of the derivations of a tree

Before  : (δ : Decisions) (t : Tree A) → Derivation δ t v → Derivation δ t w → Set
BeforeC : (d : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) → DerivationC d δ i l r v → DerivationC d δ i l r w → Set
Before δ (ret _)        d e = ⊥
Before δ (choice i l r) d e = BeforeC (decided i δ) δ i l r d e
BeforeC (just false) δ i l r d       e       = Before δ l d e
BeforeC (just true)  δ i l r d       e       = Before δ r d e
BeforeC nothing      δ i l r (inl a) (inl b) = Before ((i , false) ∷ δ) l a b
BeforeC nothing      δ i l r (inl a) (inr b) = ⊤
BeforeC nothing      δ i l r (inr a) (inl b) = ⊥
BeforeC nothing      δ i l r (inr a) (inr b) = Before ((i , true) ∷ δ) r a b

not-before-itself  : (δ : Decisions) (t : Tree A) (d : Derivation δ t v) → Before δ t d d → ⊥
not-before-itselfC : (c : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) (d : DerivationC c δ i l r v) → BeforeC c δ i l r d d → ⊥
not-before-itself δ (ret _)        d ()
not-before-itself δ fail           () b
not-before-itself δ (choice i l r) d b = not-before-itselfC (decided i δ) δ i l r d b
not-before-itselfC (just false) δ i l r d       b = not-before-itself δ l d b
not-before-itselfC (just true)  δ i l r d       b = not-before-itself δ r d b
not-before-itselfC nothing      δ i l r (inl a) b = not-before-itself _ l a b
not-before-itselfC nothing      δ i l r (inr a) b = not-before-itself _ r a b

BeforeF : (F : Layer A) → Behind F v → Behind F w → Set
BeforeF (item δ t ∷ F) (inl a) (inl b) = Before δ t a b
BeforeF (item δ t ∷ F) (inl a) (inr b) = ⊤
BeforeF (item δ t ∷ F) (inr a) (inl b) = ⊥
BeforeF (item δ t ∷ F) (inr a) (inr b) = BeforeF F a b

------------------------------------------------------------------------
-- Places in appended lists

infix 4 _earlier_
_earlier_ : {xs : List A} → v ∈ xs → w ∈ xs → Set
_earlier_ {xs = xs} x y = suc (index xs x) ≤ index xs y

Parts : {xs ys : List A} → (v ∈ xs) ⊎ (v ∈ ys) → (w ∈ xs) ⊎ (w ∈ ys) → Set
Parts {xs = xs} (inl a) (inl b) = suc (index xs a) ≤ index xs b
Parts           (inl a) (inr b) = ⊤
Parts           (inr a) (inl b) = ⊥
Parts {ys = ys} (inr a) (inr b) = suc (index ys a) ≤ index ys b

parts : (xs {ys} : List A) (x : v ∈ (xs ++ ys)) (y : w ∈ (xs ++ ys)) → suc (index (xs ++ ys) x) ≤ index (xs ++ ys) y
      → Parts {xs = xs} {ys} (∈-++⁻ xs x) (∈-++⁻ xs y)
parts []       x       y       p = p
parts (_ ∷ xs) (inl _) (inl _) ()
parts (_ ∷ xs) (inr x) (inl _) ()
parts (_ ∷ xs) (inl _) (inr y) p with ∈-++⁻ xs y
... | inl _ = tt
... | inr _ = tt
parts (_ ∷ xs) (inr x) (inr y) p with ∈-++⁻ xs x | ∈-++⁻ xs y | parts xs x y p
... | inl _ | inl _ | q = q
... | inl _ | inr _ | q = tt
... | inr _ | inr _ | q = q

-- The depth-first search returns its answers in this order.
depth-first  : (f : Nat) (δ : Decisions) (t : Tree A) (x : v ∈ answers (search f δ t)) (y : w ∈ answers (search f δ t))
             → suc (index (answers (search f δ t)) x) ≤ index (answers (search f δ t)) y → Before δ t (sound f δ t x) (sound f δ t y)
depth-firstC : (d : Maybe Bool) (f : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (x : v ∈ answers (searchC d f δ i l r)) (y : w ∈ answers (searchC d f δ i l r))
             → suc (index (answers (searchC d f δ i l r)) x) ≤ index (answers (searchC d f δ i l r)) y → BeforeC d δ i l r (soundC d f δ i l r x) (soundC d f δ i l r y)
depth-first f δ (ret _)        (inl _) (inl _) ()
depth-first f δ (ret _)        (inl _) (inr ()) p
depth-first f δ (ret _)        (inr ()) y p
depth-first f δ fail           () y p
depth-first f δ (choice i l r) x y p = depth-firstC (decided i δ) f δ i l r x y p
depth-firstC (just false) f       δ i l r x y p = depth-first f δ l x y p
depth-firstC (just true)  f       δ i l r x y p = depth-first f δ r x y p
depth-firstC nothing      zero    δ i l r () y p
depth-firstC nothing      (suc f) δ i l r x y p
  with ∈-++⁻ (answers (search f ((i , false) ∷ δ) l)) x | ∈-++⁻ (answers (search f ((i , false) ∷ δ) l)) y | parts (answers (search f ((i , false) ∷ δ) l)) x y p
... | inl a | inl b | q = depth-first f _ l a b q
... | inl a | inr b | q = tt
... | inr a | inr b | q = depth-first f _ r a b q

------------------------------------------------------------------------
-- One layer keeps the order of the tree, in what it returns and in what it sends on

StageB : (s : Stage A) → StageD s v → StageD s w → Set
StageB (answer _)       d e = ⊥
StageB (opened δ i l r) d e = BeforeC nothing δ i l r d e

settled-order  : (δ : Decisions) (t : Tree A) (d : StageD (settle δ t) v) (e : StageD (settle δ t) w)
               → StageB (settle δ t) d e → Before δ t (to (settled δ t) d) (to (settled δ t) e)
settled-orderC : (c : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) (d : StageD (settleC c δ i l r) v) (e : StageD (settleC c δ i l r) w)
               → StageB (settleC c δ i l r) d e → BeforeC c δ i l r (to (settledC c δ i l r) d) (to (settledC c δ i l r) e)
settled-order δ (ret _)        d e b = b
settled-order δ (choice i l r) d e b = settled-orderC (decided i δ) δ i l r d e b
settled-orderC (just false) δ i l r d e b = settled-order δ l d e b
settled-orderC (just true)  δ i l r d e b = settled-order δ r d e b
settled-orderC nothing      δ i l r d e b = b

swept-found-order : (F : Layer A) (x : v ∈ found (sweep F)) (y : w ∈ found (sweep F)) → suc (index (found (sweep F)) x) ≤ index (found (sweep F)) y
                  → BeforeF F (to (swept F) (inl x)) (to (swept F) (inl y))
swept-found-order [] () y p
swept-found-order {v = v} {w} (item δ t ∷ F) x y p = go (settle δ t) (settled δ t) (settled δ t) x y p
  where
  go : (s : Stage _) (h : StageD s v ≅ Derivation δ t v) (k : StageD s w ≅ Derivation δ t w) (x : v ∈ found (staged s ⟫ sweep F)) (y : w ∈ found (staged s ⟫ sweep F))
     → suc (index (found (staged s ⟫ sweep F)) x) ≤ index (found (staged s ⟫ sweep F)) y
     → BeforeF (item δ t ∷ F) (to (joined s (sweep F) ∘≅ (h ⊎≅ swept F)) (inl x)) (to (joined s (sweep F) ∘≅ (k ⊎≅ swept F)) (inl y))
  go (answer _)       h k (inl _) (inl _) ()
  go (answer _)       h k (inr _) (inl _) ()
  go (answer _)       h k (inl _) (inr y) p = tt
  go (answer _)       h k (inr x) (inr y) p = swept-found-order F x y p
  go dead             h k x       y       p = swept-found-order F x y p
  go (opened _ _ _ _) h k x       y       p = swept-found-order F x y p

swept-waiting-order : (F : Layer A) (b : Behind (waiting (sweep F)) v) (c : Behind (waiting (sweep F)) w)
                    → BeforeF (waiting (sweep F)) b c → BeforeF F (to (swept F) (inr b)) (to (swept F) (inr c))
swept-waiting-order [] () c p
swept-waiting-order {v = v} {w} (item δ t ∷ F) b c p = go (settle δ t) (settled δ t) (settled δ t) (settled-order δ t) b c p
  where
  go : (s : Stage _) (h : StageD s v ≅ Derivation δ t v) (k : StageD s w ≅ Derivation δ t w)
     → ((d : StageD s v) (e : StageD s w) → StageB s d e → Before δ t (to h d) (to k e))
     → (b : Behind (waiting (staged s ⟫ sweep F)) v) (c : Behind (waiting (staged s ⟫ sweep F)) w) → BeforeF (waiting (staged s ⟫ sweep F)) b c
     → BeforeF (item δ t ∷ F) (to (joined s (sweep F) ∘≅ (h ⊎≅ swept F)) (inr b)) (to (joined s (sweep F) ∘≅ (k ⊎≅ swept F)) (inr c))
  go (answer _)       h k o b             c             p = swept-waiting-order F b c p
  go dead             h k o b             c             p = swept-waiting-order F b c p
  go (opened _ _ _ _) h k o (inl a)       (inl b)       p = o (inl a) (inl b) p
  go (opened _ _ _ _) h k o (inl a)       (inr (inl b)) p = o (inl a) (inr b) tt
  go (opened _ _ _ _) h k o (inl a)       (inr (inr b)) p = tt
  go (opened _ _ _ _) h k o (inr (inl a)) (inr (inl b)) p = o (inr a) (inr b) p
  go (opened _ _ _ _) h k o (inr (inl a)) (inr (inr b)) p = tt
  go (opened _ _ _ _) h k o (inr (inr a)) (inr (inr b)) p = swept-waiting-order F a b p

------------------------------------------------------------------------
-- By price, and at one price from the left

Precedes : (F : Layer A) → Behind F v → Behind F w → Set
Precedes F b c = (suc (cost F b) ≤ cost F c) ⊎ ((cost F b ≡ cost F c) × BeforeF F b c)

layered-order : (f : Nat) (F : Layer A) (x : v ∈ found (layers f F)) (y : w ∈ found (layers f F)) → suc (index (found (layers f F)) x) ≤ index (found (layers f F)) y
         → Precedes F (to (accounted f F) (inl x)) (to (accounted f F) (inl y))
layered-order f       []        () y p
layered-order zero    G@(_ ∷ _) x y p = inr (trans (swept-found G x) (sym (swept-found G y)) , swept-found-order G x y p)
layered-order (suc f) G@(_ ∷ _) x y p with ∈-++⁻ (found (sweep G)) x | ∈-++⁻ (found (sweep G)) y | parts (found (sweep G)) x y p
... | inl a | inl b | q = inr (trans (swept-found G a) (sym (swept-found G b)) , swept-found-order G a b q)
... | inl a | inr b | q = inl (free (swept-found G a) (swept-waiting G (to (accounted f (waiting (sweep G))) (inl b))))
  where
  free : {m n k : Nat} → m ≡ zero → n ≡ suc k → suc m ≤ n
  free refl refl = tt
... | inr a | inr b | q = later (layered-order f (waiting (sweep G)) a b q)
  where
  N = waiting (sweep G)
  a′ = to (accounted f N) (inl a)
  b′ = to (accounted f N) (inl b)
  later : Precedes N a′ b′ → Precedes G (to (swept G) (inr a′)) (to (swept G) (inr b′))
  later (inl s)       = inl (subst (λ m → suc m ≤ cost G (to (swept G) (inr b′))) (sym (swept-waiting G a′))
                              (subst (suc (suc (cost N a′)) ≤_) (sym (swept-waiting G b′)) s))
  later (inr (e , s)) = inr (trans (swept-waiting G a′) (trans (cong suc e) (sym (swept-waiting G b′))) , swept-waiting-order G a′ b′ s)
