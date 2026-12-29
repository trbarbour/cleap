{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33G, the theorems, for every block, number of positions and finite list of tables, also the empty one. The computed
-- mass is the sum of CA32G's masses, term by term, and so the sum over the block's different tuples (1). Names that
-- aren't shown don't count (2). The limits hold for the union; the upper one is the same whether terms or limits are
-- added first, and the lower one is at least as large if limits are added (3). Two equal bits are two terms, and every
-- weight is a finite sum (4).
module CA33G.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_ ; _-_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA10C.Polynomials using (*-zero ; *-comm)
open import CA13D.Arithmetic using (arrange ; # ; _⊕_)
open import CA13H.Language using (Val ; Var ; look ; _⇔_)
open import CA13H.Store using (Store ; solve)
open import CA15D.Rows using (Row)
open import CA18H.Lists using (total ; total-same)
open import CA23F.Numbers using (≤-refl ; ≤-trans ; ≤-plus ; ≤-same ; ≤-more ; +-zero ; +-comm ; +-assoc)
open import CA24K.Classes using (as-row ; older ; mentions)
open import CA24K.Image using (nought)
open import CA27F.Exact using (Shows ; Lists ; shown ; shown-lists)
open import CA27F.Union using (Block ; names ; selected ; says ; joint)
open import CA29D.Forest using (Family ; Forest ; at ; module Sums)
open import CA29D.OfBlocks using (union-of)
open import CA29F.Weights using (both ; Table ; chosen)
open import CA30D.Triples using (Plan ; prefixes ; module Corrected)
open import CA31G.Exact using (Every ; module Same)
open import CA31G.OfBlocks using (mass ; limits ; forest-masses ; module Tuples)
open import CA32G.Product using (weigh ; product ; product′ ; product-mass ; seen-pair ; others) renaming (lower-limit to lower-of ; upper-limit to upper-of ; pair-mass to pair-of)
open import CA32G.Exact using (PRODUCT ; pair-right ; same-shown ; same-limits) renaming (limits-hold to one-holds)
open import CA33G.Sum

private variable
  j n : Nat
  A B C X : Set

private
  plus : {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
  plus refl refl = refl

  swapped : (a b c d : Nat) → (a + b) + (c + d) ≡ (a + c) + (b + d)
  swapped a b c d = arrange (a ∷ b ∷ c ∷ d ∷ []) ((# 0 ⊕ # 1) ⊕ (# 2 ⊕ # 3)) ((# 0 ⊕ # 2) ⊕ (# 1 ⊕ # 3)) refl

  map-map : (f : B → C) (g : A → B) (xs : List A) → map f (map g xs) ≡ map (λ x → f (g x)) xs
  map-map f g []       = refl
  map-map f g (x ∷ xs) = cong (f (g x) ∷_) (map-map f g xs)

  added-same : (f g : A → Nat) → ((x : A) → f x ≡ g x) → (xs : List A) → added (map f xs) ≡ added (map g xs)
  added-same f g h []       = refl
  added-same f g h (x ∷ xs) = plus (h x) (added-same f g h xs)

------------------------------------------------------------------------
-- 1. ONE WALK FOR ALL TERMS

private
  each-times : (f g : A → Nat) (xs : List A) → in-each (map f xs) (map g xs) ≡ map (λ x → f x * g x) xs
  each-times f g []       = refl
  each-times f g (x ∷ xs) = cong (f x * g x ∷_) (each-times f g xs)

products-right : (w j : Nat) (σ : Store w) (r : Row w j) (Ps : Terms j) → products w j σ r Ps ≡ map (product w j σ r) Ps
products-right zero    j σ             r Ps = refl
products-right (suc w) j (σ , just h)  r Ps = products-right w j σ (older w j h r) Ps
products-right (suc w) j (σ , nothing) r Ps = by (mentions w j r)
  where
  r′ = older w j nought r
  by : (m : Bool) → products′ m w j σ r Ps ≡ map (product′ m w j σ r) Ps
  by false = products-right w j σ r′ Ps
  by true  = trans (cong (λ ks → in-each ks (map (λ P → both (seen-pair w j r P)) Ps)) (trans (products-right w j σ r′ (map (others w j r) Ps)) (map-map (product w j σ r′) (others w j r) Ps)))
                   (each-times (λ P → product w j σ r′ (others w j r P)) (λ P → both (seen-pair w j r P)) Ps)

term-by-term : (Ps : Terms j) (b : Block j) → sum-mass Ps b ≡ added (map (λ P → product-mass P b) Ps)
term-by-term {j} Ps b = by (solve (names b) (says b))
  where
  nothing-each : (Ps : Terms j) → 0 ≡ added (map (λ _ → 0) Ps)
  nothing-each []       = refl
  nothing-each (_ ∷ Ps) = nothing-each Ps
  by : (m : Maybe (Store (names b))) → in-store b Ps m ≡ added (map (λ P → CA32G.Product.in-store b P m) Ps)
  by nothing  = nothing-each Ps
  by (just σ) = cong added (products-right (names b) j σ (as-row (names b) j (selected b)) Ps)

private
  total-0 : (xs : List A) → 0 ≡ total (λ _ → 0) xs
  total-0 []       = refl
  total-0 (_ ∷ xs) = total-0 xs

  total-plus : (f g : A → Nat) (xs : List A) → total f xs + total g xs ≡ total (λ x → f x + g x) xs
  total-plus f g []       = refl
  total-plus f g (x ∷ xs) = trans (swapped (f x) (total f xs) (g x) (total g xs)) (cong (f x + g x +_) (total-plus f g xs))

-- Over any list of tuples it doesn't matter whether terms or tuples are added first.
either-order : (Ps : Terms j) (vs : List (Val j)) → added (map (λ P → total (weigh j P) vs) Ps) ≡ total (weighs j Ps) vs
either-order         []       vs = total-0 vs
either-order {j = j} (P ∷ Ps) vs = trans (cong (total (weigh j P) vs +_) (either-order Ps vs)) (total-plus (weigh j P) (weighs j Ps) vs)

-- THE COMPUTED MASS is the sum over the different tuples of the block, each once.
SUM : (Ps : Terms j) (b : Block j) → sum-mass Ps b ≡ mass (weighs j Ps) b
SUM {j} Ps b = trans (term-by-term Ps b) (trans (added-same _ _ (λ P → PRODUCT P b) Ps) (either-order Ps (shown b)))

pair-sum : (Ps : Terms j) (a b : Block j) (vs : List (Val j)) → Lists (λ v → Shows a v × Shows b v) vs → pair-mass Ps a b ≡ total (weighs j Ps) vs
pair-sum Ps a b vs L = trans (term-by-term Ps (joint a b)) (trans (added-same _ _ (λ P → pair-right P a b vs L) Ps) (either-order Ps vs))

------------------------------------------------------------------------
-- 2. HIDDEN NAMES DON'T COUNT. Blocks that show the same tuples have the same mass, whatever else is in them, however many rows show a tuple.

only-shown : (Ps : Terms j) (a b : Block j) → ((v : Val j) → Shows a v ⇔ Shows b v) → sum-mass Ps a ≡ sum-mass Ps b
only-shown Ps a b h = trans (term-by-term Ps a) (trans (added-same _ _ (λ P → same-shown P a b h) Ps) (sym (term-by-term Ps b)))

------------------------------------------------------------------------
-- 3. LIMITS

private
  -- All sums of CA29D and CA30D are additive in what a member counts.
  module Two {X : Set} (meet : X → X → X) (f g : X → Nat) where
    module F = Corrected meet f
    module G = Corrected meet g
    module H = Corrected meet (λ x → f x + g x)
    module SF = Sums meet f
    module SG = Sums meet g
    module SH = Sums meet (λ x → f x + g x)

    singles : (xs : Family X n) → SH.singles xs ≡ SF.singles xs + SG.singles xs
    singles {zero}  _        = refl
    singles {suc n} (xs , x) = trans (cong (_+ (f x + g x)) (singles xs)) (swapped (SF.singles xs) (SG.singles xs) (f x) (g x))

    edges : (F : Forest n) (xs : Family X n) → SH.edges F xs ≡ SF.edges F xs + SG.edges F xs
    edges {zero}  _             _        = refl
    edges {suc n} (F , nothing) (xs , x) = trans (cong (_+ 0) (edges F xs)) (swapped (SF.edges F xs) (SG.edges F xs) 0 0)
    edges {suc n} (F , just i)  (xs , x) = trans (cong (_+ _) (edges F xs)) (swapped (SF.edges F xs) (SG.edges F xs) _ _)

    each : (xs : Family X n) (x : X) → SH.with-each xs x ≡ SF.with-each xs x + SG.with-each xs x
    each {zero}  _        x = refl
    each {suc n} (xs , y) x = trans (cong (_+ _) (each xs x)) (swapped (SF.with-each xs x) (SG.with-each xs x) _ _)

    pairs : (xs : Family X n) → SH.pairs xs ≡ SF.pairs xs + SG.pairs xs
    pairs {zero}  _        = refl
    pairs {suc n} (xs , x) = trans (plus (pairs xs) (each xs x)) (swapped (SF.pairs xs) (SG.pairs xs) (SF.with-each xs x) (SG.with-each xs x))

    over : (F : Forest n) (xs : Family X n) (x : X) → H.over F xs x ≡ F.over F xs x + G.over F xs x
    over {zero}  _             _        x = refl
    over {suc n} (F , nothing) (xs , y) x = trans (cong (_+ 0) (over F xs x)) (swapped (F.over F xs x) (G.over F xs x) 0 0)
    over {suc n} (F , just i)  (xs , y) x = trans (cong (_+ _) (over F xs x)) (swapped (F.over F xs x) (G.over F xs x) _ _)

    triples : (Q : Plan n) (xs : Family X n) → H.triples Q xs ≡ F.triples Q xs + G.triples Q xs
    triples {zero}  _       _        = refl
    triples {suc n} (Q , F) (xs , x) = trans (plus (triples Q xs) (over F xs x)) (swapped (F.triples Q xs) (G.triples Q xs) (F.over F xs x) (G.over F xs x))

  -- Taking away stops at 0, so taking away part by part never leaves less.
  part-by-part : (a b c d : Nat) → (a + b) - (c + d) ≤ (a - c) + (b - d)
  part-by-part a       b zero    d = one-part a b d
    where
    one-part : (a b d : Nat) → (a + b) - d ≤ a + (b - d)
    one-part zero    b       d       = ≤-refl (b - d)
    one-part (suc a) b       zero    = ≤-refl (suc a + b)
    one-part (suc a) b       (suc d) = ≤-trans ((a + b) - d) (a + (b - d)) (suc a + (b - suc d)) (one-part a b d) (less-by-one a b d)
      where
      less-by-one : (a b d : Nat) → a + (b - d) ≤ suc a + (b - suc d)
      less-by-one (suc a) b       d       = less-by-one a b d
      less-by-one zero    zero    zero    = tt
      less-by-one zero    zero    (suc d) = tt
      less-by-one zero    (suc b) zero    = ≤-refl b
      less-by-one zero    (suc b) (suc d) = less-by-one zero b d
  part-by-part zero    b (suc c) d = fewer b (suc c) d
    where
    fewer : (b c d : Nat) → b - (c + d) ≤ b - d
    fewer b       zero    d       = ≤-refl (b - d)
    fewer zero    (suc c) d       = tt
    fewer (suc b) (suc c) d       = ≤-trans (b - (c + d)) (b - d) (suc b - d) (fewer b c d) (up b d)
      where
      up : (b d : Nat) → b - d ≤ suc b - d
      up b       zero    = subst (b ≤_) (+-comm b 1) (≤-more b 1)
      up zero    (suc d) = tt
      up (suc b) (suc d) = up b d
  part-by-part (suc a) b (suc c) d = part-by-part a b c d

  -- With enough in each part nothing is lost.
  exactly-parts : (a b c d : Nat) → c ≤ a → d ≤ b → (a + b) - (c + d) ≡ (a - c) + (b - d)
  exactly-parts a       b       zero    zero    p q = refl
  exactly-parts a       (suc b) zero    (suc d) p q = trans (cong (_- suc d) (+-suc′ a b)) (exactly-parts a b zero d p q)
    where
    +-suc′ : (a b : Nat) → a + suc b ≡ suc (a + b)
    +-suc′ a b = arrange (a ∷ 1 ∷ b ∷ []) (# 0 ⊕ (# 1 ⊕ # 2)) (# 1 ⊕ (# 0 ⊕ # 2)) refl
  exactly-parts (suc a) b       (suc c) d       p q = exactly-parts a b c d p q

  minus : {a b c d : Nat} → a ≡ b → c ≡ d → a - c ≡ b - d
  minus refl refl = refl

  -- The sums for two ways to count that agree
  all : (as : Family X n) → Every (λ _ → ⊤) as
  all {n = zero}  _        = tt
  all {n = suc n} (as , _) = all as , tt

  agree : (f g : Block j → Nat) → ((b : Block j) → f b ≡ g b) → (F : Forest n) (as : Family (Block j) n)
        → (Corrected.corrected joint f (prefixes F) as ≡ Corrected.corrected joint g (prefixes F) as) × (Sums.at-most joint f F as ≡ Sums.at-most joint g F as)
  agree f g h F as = minus (plus (S.singles-same as (all as)) (S.triples-same (prefixes F) as (all as))) (S.pairs-same as (all as)) , minus (S.singles-same as (all as)) (S.edges-same F as (all as))
    where module S = Same joint f g (λ _ → ⊤) (λ _ _ _ → tt) (λ b _ → h b)

  -- The masses, term by term
  one-by-one : Terms j → Block j → Nat
  one-by-one Ps b = added (map (λ P → product-mass P b) Ps)

  module None {X : Set} (meet : X → X → X) where
    module S = Sums meet (λ _ → 0)
    module C = Corrected meet (λ _ → 0)

    singles : (xs : Family X n) → S.singles xs ≡ 0
    singles {zero}  _        = refl
    singles {suc n} (xs , _) = trans (+-zero _) (singles xs)

    over : (F : Forest n) (xs : Family X n) (x : X) → C.over F xs x ≡ 0
    over {zero}  _             _        x = refl
    over {suc n} (F , nothing) (xs , _) x = trans (+-zero _) (over F xs x)
    over {suc n} (F , just _)  (xs , _) x = trans (+-zero _) (over F xs x)

    triples : (Q : Plan n) (xs : Family X n) → C.triples Q xs ≡ 0
    triples {zero}  _       _        = refl
    triples {suc n} (Q , F) (xs , x) = plus (triples Q xs) (over F xs x)

  none-left : (k : Nat) → 0 - k ≡ 0
  none-left zero    = refl
  none-left (suc k) = refl

module _ {j n : Nat} (F : Forest n) (as : Family (Block j) n) where

  -- Both limits are limits: with the mass of the union, by any list of its tuples
  limits-hold : (Ps : Terms j) (us : List (Val j)) → Lists (Tuples.Some (weighs j Ps) as) us → (lower-limit Ps F as ≤ total (weighs j Ps) us) × (total (weighs j Ps) us ≤ upper-limit Ps F as)
  limits-hold Ps us U = subst (_≤ total (weighs j Ps) us) (sym (fst E)) (fst (snd L)) , subst (total (weighs j Ps) us ≤_) (sym (snd E)) (snd (snd L))
    where
    L = limits (weighs j Ps) as us U F (prefixes F)
    E = agree (sum-mass Ps) (mass (weighs j Ps)) (SUM Ps) F as

  private
    -- No forest has more in common along its edges than all members have.
    enough : (f : Block j → Nat) (w : Val j → Nat) → ((b : Block j) → f b ≡ mass w b) → (us : List (Val j)) → Lists (Tuples.Some w as) us → Sums.edges joint f F as ≤ Sums.singles joint f as
    enough f w h us U = subst (_≤ Sums.singles joint f as) (sym (S.edges-same F as (all as))) (subst (Sums.edges joint (mass w) F as ≤_) (sym (S.singles-same as (all as)))
        (≤-trans E (total w us + E) (Sums.singles joint (mass w) as) (subst (E ≤_) (+-comm E (total w us)) (≤-more E (total w us))) (fst (forest-masses w as us U F))))
      where
      module S = Same joint f (mass w) (λ _ → ⊤) (λ _ _ _ → tt) (λ b _ → h b)
      E = Sums.edges joint (mass w) F as

    U-of L-of : (Block j → Nat) → Nat
    U-of f = Sums.at-most joint f F as
    L-of f = Corrected.corrected joint f (prefixes F) as

  -- THE UPPER LIMIT is additive, and there always is a list of the tuples of the union.
  upper-additive : (Ps : Terms j) → upper-limit Ps F as ≡ upper-by-terms Ps F as
  upper-additive Ps = trans (snd (agree (sum-mass Ps) (one-by-one Ps) (term-by-term Ps) F as)) (go Ps)
    where
    us = fst (union-of as)
    U  = snd (union-of as)
    go : (Ps : Terms j) → U-of (one-by-one Ps) ≡ upper-by-terms Ps F as
    go []       = trans (cong (_- Sums.edges joint (λ _ → 0) F as) (None.singles joint as)) (none-left (Sums.edges joint (λ _ → 0) F as))
    go (P ∷ Ps) = trans (minus (T.singles as) (T.edges F as)) (trans (exactly-parts (T.SF.singles as) (T.SG.singles as) (T.SF.edges F as) (T.SG.edges F as) (enough (product-mass P) (weigh j P) (PRODUCT P) us U)
        (enough (one-by-one Ps) (weighs j Ps) (λ b → trans (sym (term-by-term Ps b)) (SUM Ps b)) us U)) (cong (upper-of P F as +_) (go Ps)))
      where module T = Two joint (product-mass P) (one-by-one Ps)

  -- THE LOWER LIMIT is only smaller if the terms are added first: where one term's lower limit is 0 because its pairs weigh more than
  -- its blocks and triples, that is taken from the other terms.
  lower-by-terms-is-more : (Ps : Terms j) → lower-limit Ps F as ≤ lower-by-terms Ps F as
  lower-by-terms-is-more Ps = subst (_≤ lower-by-terms Ps F as) (sym (fst (agree (sum-mass Ps) (one-by-one Ps) (term-by-term Ps) F as))) (go Ps)
    where
    go : (Ps : Terms j) → L-of (one-by-one Ps) ≤ lower-by-terms Ps F as
    go []       = ≤-same (trans (cong (_- Sums.pairs joint (λ _ → 0) as) (plus (None.singles joint as) (None.triples joint (prefixes F) as))) (none-left (Sums.pairs joint (λ _ → 0) as)))
    go (P ∷ Ps) = subst (_≤ lower-by-terms (P ∷ Ps) F as) (sym (minus (trans (plus (T.singles as) (T.triples (prefixes F) as)) (swapped p₁ q₁ p₃ q₃)) (T.pairs as)))
        (≤-trans (((p₁ + p₃) + (q₁ + q₃)) - (p₂ + q₂)) (L-of (product-mass P) + L-of (one-by-one Ps)) (lower-by-terms (P ∷ Ps) F as) (part-by-part (p₁ + p₃) (q₁ + q₃) p₂ q₂)
          (≤-plus (L-of (product-mass P)) (L-of (product-mass P)) (L-of (one-by-one Ps)) (lower-by-terms Ps F as) (≤-refl (L-of (product-mass P))) (go Ps)))
      where
      module T = Two joint (product-mass P) (one-by-one Ps)
      p₁ = T.SF.singles as
      p₂ = T.SF.pairs as
      p₃ = T.F.triples (prefixes F) as
      q₁ = T.SG.singles as
      q₂ = T.SG.pairs as
      q₃ = T.G.triples (prefixes F) as

  -- And the added lower limits are still a limit.
  lower-by-terms-holds : (Ps : Terms j) (us : List (Val j)) → Lists (Tuples.Some (weighs j Ps) as) us → lower-by-terms Ps F as ≤ total (weighs j Ps) us
  lower-by-terms-holds Ps us U = subst (lower-by-terms Ps F as ≤_) (either-order Ps us) (go Ps)
    where
    go : (Ps : Terms j) → lower-by-terms Ps F as ≤ added (map (λ P → total (weigh j P) us) Ps)
    go []       = tt
    go (P ∷ Ps) = ≤-plus (lower-of P F as) (total (weigh j P) us) (lower-by-terms Ps F as) (added (map (λ P → total (weigh j P) us) Ps)) (fst (one-holds P as F us U)) (go Ps)

------------------------------------------------------------------------
-- 4. EQUAL BITS, and every other weight

private
  times : {a b c d : Nat} → a ≡ b → c ≡ d → a * c ≡ b * d
  times refl refl = refl

  same-bit : Bool → Bool → Bool
  same-bit true  b = b
  same-bit false true  = false
  same-bit false false = true

  counted : Bool → Nat → Nat
  counted true  k = k
  counted false k = 0

  counted-times : (b : Bool) (k m : Nat) → counted b k * m ≡ counted b (k * m)
  counted-times true  k m = refl
  counted-times false k m = refl

  at-kept : (b c : Bool) (p : _) (k : Nat) → k * chosen (kept b p) c ≡ counted (same-bit b c) (k * chosen p c)
  at-kept false false (p , q) k = refl
  at-kept false true  (p , q) k = *-zero k
  at-kept true  false (p , q) k = *-zero k
  at-kept true  true  (p , q) k = refl

-- A term with one position fixed: the other tuples weigh 0.
only-right : (j : Nat) (x : Var j) (b : Bool) (P : Table j) (v : Val j) → weigh j (only x b P) v ≡ counted (same-bit b (look j v x)) (weigh j P v)
only-right (suc j) (inl _) b (P , p) (v , c) = at-kept b c p (weigh j P v)
only-right (suc j) (inr x) b (P , p) (v , c) = trans (cong (_* chosen p c) (only-right j x b P v)) (counted-times (same-bit b (look j v x)) (weigh j P v) (chosen p c))

EQUAL : (x y : Var j) (P : Table j) (v : Val j) → weighs j (where-equal x y P) v ≡ counted (same-bit (look j v x) (look j v y)) (weigh j P v)
EQUAL {j} x y P v = trans (plus (two false false) (cong (_+ 0) (two true true))) (by (look j v x) (look j v y) (weigh j P v))
  where
  two : (b c : Bool) → weigh j (only x b (only y c P)) v ≡ counted (same-bit b (look j v x)) (counted (same-bit c (look j v y)) (weigh j P v))
  two b c = trans (only-right j x b (only y c P) v) (cong (counted (same-bit b (look j v x))) (only-right j y c P v))
  by : (a b : Bool) (k : Nat) → counted (same-bit false a) (counted (same-bit false b) k) + (counted (same-bit true a) (counted (same-bit true b) k) + 0) ≡ counted (same-bit a b) k
  by false false k = +-zero k
  by false true  k = refl
  by true  false k = refl
  by true  true  k = +-zero k

private
  added-++ : (f : A → Nat) (xs ys : List A) → added (map f (xs ++ ys)) ≡ added (map f xs) + added (map f ys)
  added-++ f []       ys = refl
  added-++ f (x ∷ xs) ys = trans (cong (f x +_) (added-++ f xs ys)) (sym (+-assoc (f x) _ _))

  -- Terms that are 0 where the newest bit is another one
  scaled : (p : _) (b : Bool) (Ps : Terms j) (v : Val j) → added (map (λ P → weigh (suc j) P (v , b)) (map (newest p) Ps)) ≡ added (map (λ P → weigh j P v * chosen p b) Ps)
  scaled p b Ps v = cong added (map-map _ (newest p) Ps)

  all-of-it : (Ps : Terms j) (v : Val j) → added (map (λ P → weigh j P v * 1) Ps) ≡ weighs j Ps v
  all-of-it {j} Ps v = added-same _ _ (λ P → trans (*-comm (weigh j P v) 1) (+-zero _)) Ps

  none-of-it : (Ps : Terms j) (v : Val j) → added (map (λ P → weigh j P v * 0) Ps) ≡ 0
  none-of-it     []       v = refl
  none-of-it {j} (P ∷ Ps) v = plus (*-zero (weigh j P v)) (none-of-it Ps v)

-- EVERY WEIGHT IS A SUM, for one position or more. It may take a term for each choice of bits at all positions but one.
EVERY : (j : Nat) (f : Val (suc j) → Nat) (v : Val (suc j)) → weighs (suc j) (of-weight j f) v ≡ f v
EVERY zero    f ((tt) , false) = trans (+-zero _) (+-zero _)
EVERY zero    f ((tt) , true)  = trans (+-zero _) (+-zero _)
EVERY (suc j) f (v , false)    = trans (added-++ _ (map (newest (1 , 0)) (of-weight j λ v → f (v , false))) _)
  (trans (plus (trans (scaled (1 , 0) false (of-weight j λ v → f (v , false)) v) (trans (all-of-it (of-weight j λ v → f (v , false)) v) (EVERY j (λ v → f (v , false)) v))) (trans (scaled (0 , 1) false (of-weight j λ v → f (v , true)) v) (none-of-it (of-weight j λ v → f (v , true)) v))) (+-zero _))
EVERY (suc j) f (v , true)     = trans (added-++ _ (map (newest (1 , 0)) (of-weight j λ v → f (v , false))) _)
  (plus (trans (scaled (1 , 0) true (of-weight j λ v → f (v , false)) v) (none-of-it (of-weight j λ v → f (v , false)) v)) (trans (scaled (0 , 1) true (of-weight j λ v → f (v , true)) v) (trans (all-of-it (of-weight j λ v → f (v , true)) v) (EVERY j (λ v → f (v , true)) v))))
