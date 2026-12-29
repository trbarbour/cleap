{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33E: the interval can't be improved. A number q is between the limits just when there are
-- fifteen numbers, one for each set of members, for the tuples that show just this set, with which
-- the members, pairs and triples have the given numbers and all four have q. With that many
-- different tuples for each set one has four finite sets. A block can't always show such a set.

module CA33E.Tight where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; Means ; tested ; # ; _⊕_ ; arrange ; +-cancel ; +-comm ; more ; restores ; difference-least ; difference-covers ; smaller ; smaller-fits ; smaller-greatest)
open import CA13H.Language using (_⇔_)
open import CA30R.Ledger using (lowest ; highest ; larger)
open import CA33E.Interval

------------------------------------------------------------------------
-- 1. The fourteen inequalities, without a subtraction

Each : (Side → Set) → List Side → Set
Each P []       = ⊤
Each P (s ∷ ss) = P s × Each P ss

Above Below : Nat → Side → Set
Above q (s , p) = s ≤ p + q
Below q (s , p) = p + q ≤ s

Fits : Proper → Nat → Set
Fits c q = Each (Above q) (at-least c) × (Below q (Proper.wxy c , 0) × Each (Below q) (at-most c))

Between : Proper → Nat → Set
Between c q = (lowest (four-limits c) ≤ q) × (q ≤ highest (four-limits c))

private
  larger-least : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
  larger-least a b z p q = by (a ≤ᵇ b)
    where
    by : (d : Bool) → choose d b a ≤ z
    by true  = q
    by false = p

  larger-fits : (a b z : Nat) → larger a b ≤ z → (a ≤ z) × (b ≤ z)
  larger-fits a b z = by (a ≤ᵇ b) (tested a b)
    where
    before : (a b z : Nat) → suc a ≤ b → b ≤ z → a ≤ z
    before zero    b       z       _ _ = tt
    before (suc a) zero    z       () _
    before (suc a) (suc b) zero    _ ()
    before (suc a) (suc b) (suc z) p q = before a b z p q
    by : (d : Bool) → Means a b d → choose d b a ≤ z → (a ≤ z) × (b ≤ z)
    by true  p l = ≤-trans a b z p l , l
    by false p l = l , before b a z p l

  under : (p t q : Nat) → p + q ≤ t → q ≤ (t - p)
  under zero    t       q l = l
  under (suc p) zero    q ()
  under (suc p) (suc t) q l = under p t q l

  over : (p t q : Nat) → p ≤ t → q ≤ (t - p) → p + q ≤ t
  over zero    t       q _ l = l
  over (suc p) zero    q ()
  over (suc p) (suc t) q m l = over p t q m l

  below-all : (q : Nat) (ss : List Side) → Each (Above q) ss → largest-of ss ≤ q
  below-all q []             _        = tt
  below-all q ((s , p) ∷ ss) (h , hs) = larger-least (s - p) (largest-of ss) q (difference-least s p q h) (below-all q ss hs)

  each-below : (q : Nat) (ss : List Side) → largest-of ss ≤ q → Each (Above q) ss
  each-below q []             _ = tt
  each-below q ((s , p) ∷ ss) l = let h , hs = larger-fits (s - p) (largest-of ss) q l in difference-covers s p q h , each-below q ss hs

  above-all : (q : Nat) (r : Side) (ss : List Side) → Below q r → Each (Below q) ss → q ≤ smallest-of r ss
  above-all q (s , p) []       h _        = under p s q h
  above-all q (s , p) (r ∷ rs) h (k , ks) = smaller-greatest (s - p) (smallest-of r rs) q (under p s q h) (above-all q r rs k ks)

  -- Here some number is known to fit, so no difference is cut off at 0.
  each-above : (q₀ q : Nat) (r : Side) (ss : List Side) → Below q₀ r → Each (Below q₀) ss → q ≤ smallest-of r ss → Below q r × Each (Below q) ss
  each-above q₀ q (s , p) []       h _        l = over p s q (≤-trans p (p + q₀) s (subst (p ≤_) (+-comm q₀ p) (more q₀ p)) h) l , tt
  each-above q₀ q (s , p) (r ∷ rs) h (k , ks) l = let a , b = smaller-fits (s - p) (smallest-of r rs) q l in
    over p s q (≤-trans p (p + q₀) s (subst (p ≤_) (+-comm q₀ p) (more q₀ p)) h) a , each-above q₀ q r rs k ks b

-- The numbers of a family fit, so its number is between the limits.
fits-between : (c : Proper) (q : Nat) → Fits c q → Between c q
fits-between c q (l , h , hs) = below-all q (at-least c) l , above-all q (Proper.wxy c , 0) (at-most c) h hs

-- And if any number fits, so does each between the limits.
between-fits : (c : Proper) (q₀ q : Nat) → Fits c q₀ → Between c q → Fits c q
between-fits c q₀ q (_ , h , hs) (l , m) = each-below q (at-least c) l , each-above q₀ q (Proper.wxy c , 0) (at-most c) h hs m

------------------------------------------------------------------------
-- 2. The fifteen sets of members

-- How many tuples show just these members
record Regions : Set where
  field
    w x y z           : Nat
    wx wy wz xy xz yz : Nat
    wxy wxz wyz xyz   : Nat
    all               : Nat

counted : Regions → Proper
counted r = record
  { w   = w + ((wx + (wy + wz)) + ((wxy + (wxz + wyz)) + all))
  ; x   = x + ((wx + (xy + xz)) + ((wxy + (wxz + xyz)) + all))
  ; y   = y + ((wy + (xy + yz)) + ((wxy + (wyz + xyz)) + all))
  ; z   = z + ((wz + (xz + yz)) + ((wxz + (wyz + xyz)) + all))
  ; wx  = wx + ((wxy + wxz) + all) ; wy  = wy + ((wxy + wyz) + all) ; wz  = wz + ((wxz + wyz) + all)
  ; xy  = xy + ((wxy + xyz) + all) ; xz  = xz + ((wxz + xyz) + all) ; yz  = yz + ((wyz + xyz) + all)
  ; wxy = wxy + all ; wxz = wxz + all ; wyz = wyz + all ; xyz = xyz + all }
  where open Regions r

private
  at-end : {a b : Nat} (k : Nat) → a ≡ k + b → b ≤ a
  at-end {b = b} k refl = more k b

  pair-fits : (p a b q : Nat) → (a + q) + (b + q) ≤ (p + ((a + b) + q)) + q
  pair-fits p a b q = at-end p (arrange (p ∷ a ∷ b ∷ q ∷ []) ((# 0 ⊕ ((# 1 ⊕ # 2) ⊕ # 3)) ⊕ # 3) (# 0 ⊕ ((# 1 ⊕ # 3) ⊕ (# 2 ⊕ # 3))) refl)

  single-fits : (s k l m a b c q : Nat) → ((k + ((a + b) + q)) + ((l + ((a + c) + q)) + (m + ((b + c) + q)))) + q ≤ (s + ((k + (l + m)) + ((a + (b + c)) + q))) + ((a + q) + ((b + q) + (c + q)))
  single-fits s k l m a b c q = at-end s (arrange (s ∷ k ∷ l ∷ m ∷ a ∷ b ∷ c ∷ q ∷ [])
    ((# 0 ⊕ ((# 1 ⊕ (# 2 ⊕ # 3)) ⊕ ((# 4 ⊕ (# 5 ⊕ # 6)) ⊕ # 7))) ⊕ ((# 4 ⊕ # 7) ⊕ ((# 5 ⊕ # 7) ⊕ (# 6 ⊕ # 7))))
    (# 0 ⊕ (((# 1 ⊕ ((# 4 ⊕ # 5) ⊕ # 7)) ⊕ ((# 2 ⊕ ((# 4 ⊕ # 6) ⊕ # 7)) ⊕ (# 3 ⊕ ((# 5 ⊕ # 6) ⊕ # 7)))) ⊕ # 7)) refl)

regions-fit : (r : Regions) → Fits (counted r) (Regions.all r)
regions-fit r = (pair-fits wx wxy wxz all , pair-fits wy wxy wyz all , pair-fits wz wxz wyz all , pair-fits xy wxy xyz all , pair-fits xz wxz xyz all , pair-fits yz wyz xyz all , tt)
              , (more wxy all , more wxz all , more wyz all , more xyz all
              , single-fits w wx wy wz wxy wxz wyz all , single-fits x wx xy xz wxy wxz xyz all , single-fits y wy xy yz wxy wyz xyz all , single-fits z wz xz yz wxz wyz xyz all , tt)
  where open Regions r

------------------------------------------------------------------------
-- 3. The regions for numbers that fit

module _ (c : Proper) (q : Nat) where
  open Proper c

  triple-region : Nat → Nat
  triple-region t = t - q

  pair-region : (p a b : Nat) → Nat
  pair-region p a b = (p + q) - (a + b)

  single-region : (s ps ts : Nat) → Nat
  single-region s ps ts = (s + ts) - (ps + q)

  regions : Regions
  regions = record
    { w   = single-region w (wx + (wy + wz)) (wxy + (wxz + wyz)) ; x = single-region x (wx + (xy + xz)) (wxy + (wxz + xyz))
    ; y   = single-region y (wy + (xy + yz)) (wxy + (wyz + xyz)) ; z = single-region z (wz + (xz + yz)) (wxz + (wyz + xyz))
    ; wx  = pair-region wx wxy wxz ; wy = pair-region wy wxy wyz ; wz = pair-region wz wxz wyz
    ; xy  = pair-region xy wxy xyz ; xz = pair-region xz wxz xyz ; yz = pair-region yz wyz xyz
    ; wxy = triple-region wxy ; wxz = triple-region wxz ; wyz = triple-region wyz ; xyz = triple-region xyz ; all = q }

  private
    triple-is : (t : Nat) → q ≤ t → triple-region t + q ≡ t
    triple-is t h = trans (+-comm (t - q) q) (restores t q h)

    pair-is : (p a b : Nat) → q ≤ a → q ≤ b → a + b ≤ p + q → pair-region p a b + ((triple-region a + triple-region b) + q) ≡ p
    pair-is p a b g h l = +-cancel q (trans (arrange (e ∷ a′ ∷ b′ ∷ q ∷ []) (# 3 ⊕ (# 0 ⊕ ((# 1 ⊕ # 2) ⊕ # 3))) (((# 1 ⊕ # 3) ⊕ (# 2 ⊕ # 3)) ⊕ # 0) refl)
      (trans (both (both (triple-is a g) (triple-is b h)) refl) (trans (restores (p + q) (a + b) l) (+-comm p q))))
      where
      e = pair-region p a b
      a′ = triple-region a
      b′ = triple-region b
      both : {a b c e : Nat} → a ≡ b → c ≡ e → a + c ≡ b + e
      both refl refl = refl

    single-is : (s k l m a b g : Nat) (k′ l′ m′ : Nat) → q ≤ a → q ≤ b → q ≤ g →
                k′ + ((triple-region a + triple-region b) + q) ≡ k → l′ + ((triple-region a + triple-region g) + q) ≡ l → m′ + ((triple-region b + triple-region g) + q) ≡ m →
                (k + (l + m)) + q ≤ s + (a + (b + g)) →
                single-region s (k + (l + m)) (a + (b + g)) + ((k′ + (l′ + m′)) + ((triple-region a + (triple-region b + triple-region g)) + q)) ≡ s
    single-is s k l m a b g k′ l′ m′ ha hb hg refl refl refl h = +-cancel (a + (b + g)) (trans (cong (_+ (f + ((k′ + (l′ + m′)) + ((a′ + (b′ + g′)) + q)))) (sym whole))
      (trans (arrange (f ∷ k′ ∷ l′ ∷ m′ ∷ a′ ∷ b′ ∷ g′ ∷ q ∷ [])
         (((# 4 ⊕ # 7) ⊕ ((# 5 ⊕ # 7) ⊕ (# 6 ⊕ # 7))) ⊕ (# 0 ⊕ ((# 1 ⊕ (# 2 ⊕ # 3)) ⊕ ((# 4 ⊕ (# 5 ⊕ # 6)) ⊕ # 7))))
         ((((# 1 ⊕ ((# 4 ⊕ # 5) ⊕ # 7)) ⊕ ((# 2 ⊕ ((# 4 ⊕ # 6) ⊕ # 7)) ⊕ (# 3 ⊕ ((# 5 ⊕ # 6) ⊕ # 7)))) ⊕ # 7) ⊕ # 0) refl)
        (trans (restores (s + (a + (b + g))) (((k′ + ((a′ + b′) + q)) + ((l′ + ((a′ + g′) + q)) + (m′ + ((b′ + g′) + q)))) + q) h) (+-comm s (a + (b + g))))))
      where
      a′ = triple-region a
      b′ = triple-region b
      g′ = triple-region g
      f = single-region s ((k′ + ((a′ + b′) + q)) + ((l′ + ((a′ + g′) + q)) + (m′ + ((b′ + g′) + q)))) (a + (b + g))
      whole : (a′ + q) + ((b′ + q) + (g′ + q)) ≡ a + (b + g)
      whole = both (triple-is a ha) (both (triple-is b hb) (triple-is g hg))
        where
        both : {a b c e : Nat} → a ≡ b → c ≡ e → a + c ≡ b + e
        both refl refl = refl

    same-proper : {w x y z wx wy wz xy xz yz wxy wxz wyz xyz w′ x′ y′ z′ wx′ wy′ wz′ xy′ xz′ yz′ wxy′ wxz′ wyz′ xyz′ : Nat} →
                  w ≡ w′ → x ≡ x′ → y ≡ y′ → z ≡ z′ → wx ≡ wx′ → wy ≡ wy′ → wz ≡ wz′ → xy ≡ xy′ → xz ≡ xz′ → yz ≡ yz′ → wxy ≡ wxy′ → wxz ≡ wxz′ → wyz ≡ wyz′ → xyz ≡ xyz′ →
                  proper w x y z wx wy wz xy xz yz wxy wxz wyz xyz ≡ proper w′ x′ y′ z′ wx′ wy′ wz′ xy′ xz′ yz′ wxy′ wxz′ wyz′ xyz′
    same-proper refl refl refl refl refl refl refl refl refl refl refl refl refl refl = refl

  attained : Fits c q → counted regions ≡ c
  attained ((p₁ , p₂ , p₃ , p₄ , p₅ , p₆ , _) , (t₁ , t₂ , t₃ , t₄ , s₁ , s₂ , s₃ , s₄ , _)) = same-proper
      (single-is w wx wy wz wxy wxz wyz (Regions.wx regions) (Regions.wy regions) (Regions.wz regions) t₁ t₂ t₃ e₁ e₂ e₃ s₁) (single-is x wx xy xz wxy wxz xyz (Regions.wx regions) (Regions.xy regions) (Regions.xz regions) t₁ t₂ t₄ e₁ e₄ e₅ s₂)
      (single-is y wy xy yz wxy wyz xyz (Regions.wy regions) (Regions.xy regions) (Regions.yz regions) t₁ t₃ t₄ e₂ e₄ e₆ s₃) (single-is z wz xz yz wxz wyz xyz (Regions.wz regions) (Regions.xz regions) (Regions.yz regions) t₂ t₃ t₄ e₃ e₅ e₆ s₄)
      e₁ e₂ e₃ e₄ e₅ e₆ (triple-is wxy t₁) (triple-is wxz t₂) (triple-is wyz t₃) (triple-is xyz t₄)
    where
    e₁ = pair-is wx wxy wxz t₁ t₂ p₁
    e₂ = pair-is wy wxy wyz t₁ t₃ p₂
    e₃ = pair-is wz wxz wyz t₂ t₃ p₃
    e₄ = pair-is xy wxy xyz t₁ t₄ p₄
    e₅ = pair-is xz wxz xyz t₂ t₄ p₅
    e₆ = pair-is yz wyz xyz t₃ t₄ p₆

-- For numbers that some regions have, the interval is the set of all numbers that all four can have.
Possible : Proper → Nat → Set
Possible c q = Σ Regions λ r → (counted r ≡ c) × (Regions.all r ≡ q)

fits-possible : (c : Proper) (q : Nat) → Fits c q ⇔ Possible c q
fits-possible c q = (λ f → regions c q , attained c q f , refl) , λ { (r , refl , refl) → regions-fit r }

just-between : (c : Proper) (q₀ q : Nat) → Possible c q₀ → Between c q ⇔ Possible c q
just-between c q₀ q p = (λ b → fst (fits-possible c q) (between-fits c q₀ q (snd (fits-possible c q₀) p) b)) , λ p → fits-between c q (snd (fits-possible c q) p)
