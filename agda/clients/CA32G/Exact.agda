{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32G, the theorems, for every block, number of positions and table of weights, also with weights 0. The
-- computed mass is CA31G's, the sum over the block's different tuples (1). So it is right for pairs, for any
-- list of what both show, and in CA31G's limits (2). As a product over free classes it is CA29F's formula
-- for a whole store, where a hidden class weighs 1 and not 2 (3).
module CA32G.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_ ; _-_)
open import Kics.Bag using (_≟_ ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA10C.Polynomials using (+-zero ; +-assoc ; *-assoc ; *-comm ; *-distribˡ ; *-distribʳ)
open import CA13H.Language using (Val ; All ; _⇔_)
open import CA13H.Store using (Form ; Store ; top ; lower ; val ; not ; xor ; solve ; Exact ; solve-exact)
open import CA15C.Finite using (val-discrete)
open import CA15D.Rows using (Row ; read ; map)
open import CA18H.Lists using (total ; total-same)
open import CA28P.Lists using (as-long)
open import CA24K.Classes using (as-row ; older ; mentions ; speaks)
open import CA24K.Image using (nought ; image ; image-exact ; image-once ; turned ; both-halves ; as-row-read)
open import CA27F.Exact using (Shows ; Lists ; shown ; shown-lists ; joint-exact)
open import CA27F.Union using (Block ; block ; names ; selected ; says ; joint)
open import CA29D.Forest using (Family ; Forest ; module Sums)
open import CA29F.Weights using (Pair ; chosen ; both ; Table ; Weights ; whole)
open import CA30D.Triples using (prefixes ; module Corrected)
open import CA31G.Exact using (Every ; pair-discrete ; copies ; size-copies ; copies-list ; module Same)
open import CA31G.OfBlocks using (mass ; limits ; module Tuples)
open import CA32G.Product

private variable
  j n : Nat

private
  one-times : (a : Nat) → a * 1 ≡ a
  one-times a = trans (*-comm a 1) (add-zero a)
    where
    add-zero : (a : Nat) → a + 0 ≡ a
    add-zero zero    = refl
    add-zero (suc a) = cong suc (add-zero a)

  times : {a b c d : Nat} → a ≡ b → c ≡ d → a * c ≡ b * d
  times refl refl = refl

  xor-false : (p : Bool) → xor p false ≡ p
  xor-false true  = refl
  xor-false false = refl

------------------------------------------------------------------------
-- 1. Name by name

private
  even : (b : Bool) → chosen (1 , 1) b ≡ 1
  even true  = refl
  even false = refl

  -- One position more. `m` and `m′` are the masses of the others with their old and their new weights.
  seen-too : {m : Nat} (m′ x c c′ : Nat) (b : Bool) → m ≡ m′ * x → c ≡ c′ → m * c ≡ (m′ * chosen (1 , 1) b) * (x * c′)
  seen-too m′ x c c′ b e f = trans (times e f) (trans (*-assoc m′ x c′) (cong (_* (x * c′)) (trans (sym (one-times m′)) (cong (m′ *_) (sym (even b))))))

  not-seen : {m : Nat} (m′ x c : Nat) → m ≡ m′ * x → m * c ≡ (m′ * c) * x
  not-seen m′ x c e = trans (cong (_* c) e) (trans (*-assoc m′ x c) (trans (cong (m′ *_) (*-comm x c)) (sym (*-assoc m′ c x))))

-- A tuple with the newest name `false`, and the same one with `true`: the positions that show the name have
-- their weights together, and the others weigh the same in both.
module _ (w : Nat) (ω : Val w) where

  first-half : (j : Nat) → Row (suc w) j → Val j
  first-half j r = read w j (older w j nought r) ω

  with-false : (j : Nat) (r : Row (suc w) j) (P : Table j) → weigh j P (first-half j r) ≡ weigh j (others w j r P) (first-half j r) * fst (seen-pair w j r P)
  with-false zero    r       P       = refl
  with-false (suc j) (r , f) (P , p) = by (top w f)
    where
    by : (t : Bool ⊎ Form w) → weigh j P (first-half j r) * chosen p (val w ω (lower w nought t))
       ≡ (weigh j (others w j r P) (first-half j r) * chosen (if-left t p) (val w ω (lower w nought t))) * fst (at-once t p (seen-pair w j r P))
    by (inl s) = seen-too (weigh j (others w j r P) (first-half j r)) (fst (seen-pair w j r P)) _ _ (xor s false) (with-false j r P) (cong (chosen p) (xor-false s))
    by (inr g) = not-seen (weigh j (others w j r P) (first-half j r)) (fst (seen-pair w j r P)) _ (with-false j r P)

  with-true : (j : Nat) (r : Row (suc w) j) (P : Table j) → weigh j P (turned w j r (first-half j r)) ≡ weigh j (others w j r P) (first-half j r) * snd (seen-pair w j r P)
  with-true zero    r       P       = refl
  with-true (suc j) (r , f) (P , p) = by (top w f)
    where
    by : (t : Bool ⊎ Form w) → weigh j P (turned w j r (first-half j r)) * chosen p (xor (speaks w t) (val w ω (lower w nought t)))
       ≡ (weigh j (others w j r P) (first-half j r) * chosen (if-left t p) (val w ω (lower w nought t))) * snd (at-once t p (seen-pair w j r P))
    by (inl s) = seen-too (weigh j (others w j r P) (first-half j r)) (snd (seen-pair w j r P)) _ _ (xor s false) (with-true j r P) (cong (λ s → chosen p (not s)) (xor-false s))
    by (inr g) = not-seen (weigh j (others w j r P) (first-half j r)) (snd (seen-pair w j r P)) _ (with-true j r P)

private
  total-times : {A : Set} (f : A → Nat) (k : Nat) (xs : List A) → total (λ x → f x * k) xs ≡ total f xs * k
  total-times f k []       = refl
  total-times f k (x ∷ xs) = trans (cong (f x * k +_) (total-times f k xs)) (sym (*-distribʳ (f x) (total f xs) k))

  total-map : {A : Set} (f : A → Nat) (g : A → A) (xs : List A) → total f (map g xs) ≡ total (λ x → f (g x)) xs
  total-map f g []       = refl
  total-map f g (x ∷ xs) = cong (f (g x) +_) (total-map f g xs)

  total-++ : {A : Set} (f : A → Nat) (xs ys : List A) → total f (xs ++ ys) ≡ total f xs + total f ys
  total-++ f []       ys = refl
  total-++ f (x ∷ xs) ys = trans (cong (f x +_) (total-++ f xs ys)) (sym (+-assoc (f x) (total f xs) (total f ys)))

  sums : {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
  sums refl refl = refl

-- CA24K's list of the tuples of a store has the computed mass.
image-mass : (w j : Nat) (σ : Store w) (r : Row w j) (P : Table j) → total (weigh j P) (image w j σ r) ≡ product w j σ r P
image-mass zero j σ r P = trans (+-zero _) (bits j r P)
  where
  bits : (j : Nat) (r : Row zero j) (P : Table j) → weigh j P (read zero j r tt) ≡ fixed-bits j r P
  bits zero    r                   P       = refl
  bits (suc j) (r , (b , nothing)) (P , p) = cong (_* chosen p b) (bits j r P)
image-mass (suc w) j (σ , just h)  r P = image-mass w j σ (older w j h r) P
image-mass (suc w) j (σ , nothing) r P = by (mentions w j r)
  where
  im = image w j σ (older w j nought r)
  Q  = others w j r P
  xy = seen-pair w j r P
  -- Each tuple of the first half is read off some row.
  read-off : (f g : Val j → Nat) → ((ω : Val w) → f (first-half w ω j r) ≡ g (first-half w ω j r)) → total f im ≡ total g im
  read-off f g h = total-same f g im λ v m → let ω , _ , e = fst (image-exact w j σ (older w j nought r) v) m in subst (λ v → f v ≡ g v) e (h ω)
  half : (f : Val j → Nat) (k : Nat) → ((ω : Val w) → f (first-half w ω j r) ≡ weigh j Q (first-half w ω j r) * k) → total f im ≡ product w j σ (older w j nought r) Q * k
  half f k h = trans (read-off f (λ v → weigh j Q v * k) h) (trans (total-times (weigh j Q) k im) (cong (_* k) (image-mass w j σ (older w j nought r) Q)))
  by : (m : Bool) → total (weigh j P) (both-halves m (turned w j r) im) ≡ product′ m w j σ r P
  by false = image-mass w j σ (older w j nought r) P
  by true  = trans (total-++ (weigh j P) im _) (trans (sums (half (weigh j P) (fst xy) λ ω → with-false w ω j r P)
      (trans (total-map (weigh j P) (turned w j r) im) (half (λ v → weigh j P (turned w j r v)) (snd xy) λ ω → with-true w ω j r P)))
    (sym (*-distribˡ (product w j σ (older w j nought r) Q) (fst xy) (snd xy))))

------------------------------------------------------------------------
-- 2. Blocks, pairs, limits

-- Two lists of the same things, each once, have the same mass.
same-total : (f : Val j → Nat) {S : Val j → Set} (xs ys : List (Val j)) → Lists S xs → Lists S ys → total f xs ≡ total f ys
same-total {j} f xs ys X Y = trans (sym (size-copies d f xs)) (trans (as-long (pair-discrete d _≟_) (copies d f xs) (copies d f ys)
  (copies-list d f xs X) (copies-list d f ys Y) λ _ → (λ p → p) , λ p → p) (size-copies d f ys))
  where d = val-discrete j

-- THE COMPUTED MASS IS THE ENUMERATED ONE.
PRODUCT : (P : Table j) (b : Block j) → product-mass P b ≡ mass (weigh j P) b
PRODUCT {j} P b@(block w s ds) = by (solve w ds) (solve-exact w ds)
  where
  empty : (xs : List (Val j)) → ((v : Val j) → v ∈ xs → ⊥) → 0 ≡ total (weigh j P) xs
  empty []       h = refl
  empty (x ∷ xs) h = ⊥-elim (h x (inl refl))
  by : (m : Maybe (Store w)) → Exact w m (λ θ → All w θ ds) → in-store b P m ≡ mass (weigh j P) b
  by nothing  no-row = empty (shown b) λ v m → let θ , a , _ = fst (snd (shown-lists b) v) m in no-row θ a
  by (just σ) rows   = trans (sym (image-mass w j σ (as-row w j s) P)) (same-total (weigh j P) (image w j σ (as-row w j s)) (shown b)
    (image-once w j σ (as-row w j s) , λ v → (λ m → let θ , i , e = fst (image-exact w j σ (as-row w j s) v) m in θ , (fst (rows θ) i , trans (sym (as-row-read w j s θ)) e))
                                           , λ { (θ , a , e) → snd (image-exact w j σ (as-row w j s) v) (θ , snd (rows θ) a , trans (as-row-read w j s θ) e) })
    (shown-lists b))

-- For a pair: the sum over any list of the tuples that both show, each once
pair-right : (P : Table j) (a b : Block j) (xs : List (Val j)) → Lists (λ v → Shows a v × Shows b v) xs → pair-mass P a b ≡ total (weigh j P) xs
pair-right {j} P a b xs (o , h) = trans (PRODUCT P (joint a b)) (same-total (weigh j P) (shown (joint a b)) xs (shown-lists (joint a b))
  (o , λ v → (λ m → snd (joint-exact a b v) (fst (h v) m)) , λ s → snd (h v) (fst (joint-exact a b v) s)))

-- The same names and conditions don't matter, only what is shown.
same-shown : (P : Table j) (a b : Block j) → ((v : Val j) → Shows a v ⇔ Shows b v) → product-mass P a ≡ product-mass P b
same-shown {j} P a b h = trans (PRODUCT P a) (trans (same-total (weigh j P) (shown a) (shown b) (shown-lists a)
  (fst (shown-lists b) , λ v → (λ m → snd (h v) (fst (snd (shown-lists b) v) m)) , λ s → snd (snd (shown-lists b) v) (fst (h v) s))) (sym (PRODUCT P b)))

module _ (P : Table j) (as : Family (Block j) n) where
  private
    module One = Same joint (product-mass P) (mass (weigh j P)) (λ _ → ⊤) (λ _ _ _ → tt) (λ b _ → PRODUCT P b)

    all : {n : Nat} (as : Family (Block j) n) → Every (λ _ → ⊤) as
    all {zero}  _        = tt
    all {suc n} (as , _) = all as , tt

    less : {a b c d : Nat} → a ≡ b → c ≡ d → a - c ≡ b - d
    less refl refl = refl

  -- CA31G's limits, number for number, and so limits for the mass of the union. Nothing is listed to compute them.
  same-limits : (F : Forest n) → (lower-limit P F as ≡ Corrected.corrected joint (mass (weigh j P)) (prefixes F) as) × (upper-limit P F as ≡ Sums.at-most joint (mass (weigh j P)) F as)
  same-limits F = less (sums (One.singles-same as (all as)) (One.triples-same (prefixes F) as (all as))) (One.pairs-same as (all as)) , less (One.singles-same as (all as)) (One.edges-same F as (all as))

  limits-hold : (F : Forest n) (us : List (Val j)) → Lists (Tuples.Some (weigh j P) as) us → (lower-limit P F as ≤ total (weigh j P) us) × (total (weigh j P) us ≤ upper-limit P F as)
  limits-hold F us U = subst (_≤ total (weigh j P) us) (sym (fst (same-limits F))) (fst (snd L)) , subst (total (weigh j P) us ≤_) (sym (snd (same-limits F))) (snd (snd L))
    where L = limits (weigh j P) as us U F (prefixes F)

------------------------------------------------------------------------
-- 3. CA29F's formula. Each class that is seen has the weights of its positions, and a hidden one 1 and 0. The bits that are fixed are a factor.

classes-of  : (w j : Nat) (σ : Store w) → Row w j → Table j → Weights w σ × Nat
classes-of′ : Bool → (w j : Nat) (σ : Store w) → Row (suc w) j → Table j → (Weights w σ × Pair) × Nat
classes-of zero    j σ             r P = tt , fixed-bits j r P
classes-of (suc w) j (σ , just h)  r P = classes-of w j σ (older w j h r) P
classes-of (suc w) j (σ , nothing) r P = classes-of′ (mentions w j r) w j σ r P
classes-of′ true  w j σ r P = let W , k = classes-of w j σ (older w j nought r) (others w j r P) in (W , seen-pair w j r P) , k
classes-of′ false w j σ r P = let W , k = classes-of w j σ (older w j nought r) P in (W , (1 , 0)) , k

as-classes : (w j : Nat) (σ : Store w) (r : Row w j) (P : Table j) → product w j σ r P ≡ whole w σ (fst (classes-of w j σ r P)) * snd (classes-of w j σ r P)
as-classes zero    j σ             r P = sym (+-zero _)
as-classes (suc w) j (σ , just h)  r P = as-classes w j σ (older w j h r) P
as-classes (suc w) j (σ , nothing) r P = by (mentions w j r)
  where
  by : (m : Bool) → product′ m w j σ r P ≡ whole (suc w) (σ , nothing) (fst (classes-of′ m w j σ r P)) * snd (classes-of′ m w j σ r P)
  by true  = trans (cong (_* both (seen-pair w j r P)) (as-classes w j σ (older w j nought r) (others w j r P))) (sym (not-seen (whole w σ (fst (classes-of w j σ (older w j nought r) (others w j r P)))) (both (seen-pair w j r P)) (snd (classes-of w j σ (older w j nought r) (others w j r P))) refl))
  by false = trans (as-classes w j σ (older w j nought r) P) (cong (_* snd (classes-of w j σ (older w j nought r) P)) (sym (one-times (whole w σ (fst (classes-of w j σ (older w j nought r) P))))))
