{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36K: when the limits of one ledger are inside those of another one.
--
-- A ledger tells at least what another one tells, if both have the same numbers for the pairs, and the first one has every number of a triple
-- that the second one has, or a better one (`Tells`). Then
--
-- * both have the same plan (3),
-- * the lower limit is no lower, whatever the client's choice of earlier members is (4),
-- * the upper limit is no higher, if the choice doesn't depend on the triples (`Steady`, 5).
--
-- CA32D's choice `if-gaining` does depend on them, and for it the last point is false (Controls.agda).

module CA36K.Inside where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; Means ; tested ; smaller ; smaller-fits ; smaller-greatest ; difference-least ; difference-covers ; +-mono)
open import CA13H.Language using (Var)
open import CA29D.Forest using (Family ; Forest ; at)
open import CA30E.Grow using (everyone ; same)
open import CA30E.Plan using (Plan ; forest-of ; in-order ; parts)
open import CA30R.Ledger
open import CA31D.Two using (Near ; near ; known-third ; possible ; largest-low ; with-two ; seconds ; firsts ; discount-of)
open import CA31E.Splits using (_⊒_)
open import CA32D.Many
open import CA32R.Combined using (many-bounds)
open import CA33F.Rest using () renaming (same-plan to one-plan)

private variable
  m n : Nat

------------------------------------------------------------------------
-- 1. Numbers

private
  weaker : (b a : Nat) → suc b ≤ a → b ≤ a
  weaker zero    a       _ = tt
  weaker (suc b) zero    ()
  weaker (suc b) (suc a) p = weaker b a p

  as-is : {a b : Nat} → a ≡ b → a ≤ b
  as-is {a} e = subst (a ≤_) e (≤-refl a)

larger-least : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
larger-least a b z p q = by (a ≤ᵇ b)
  where
  by : (d : Bool) → choose d b a ≤ z
  by true  = q
  by false = p

larger-both : (a b : Nat) → (a ≤ larger a b) × (b ≤ larger a b)
larger-both a b = by (a ≤ᵇ b) (tested a b)
  where
  by : (d : Bool) → Means a b d → (a ≤ choose d b a) × (b ≤ choose d b a)
  by true  p = p , ≤-refl b
  by false p = ≤-refl a , weaker b a p

larger-up : (a a′ b b′ : Nat) → a ≤ a′ → b ≤ b′ → larger a b ≤ larger a′ b′
larger-up a a′ b b′ p q = larger-least a b (larger a′ b′) (≤-trans a a′ (larger a′ b′) p (fst (larger-both a′ b′))) (≤-trans b b′ (larger a′ b′) q (snd (larger-both a′ b′)))

smaller-up : (a a′ b b′ : Nat) → a ≤ a′ → b ≤ b′ → smaller a b ≤ smaller a′ b′
smaller-up a a′ b b′ p q = smaller-greatest a′ b′ (smaller a b) (≤-trans (smaller a b) a a′ (fst both) p) (≤-trans (smaller a b) b b′ (snd both) q)
  where
  both = smaller-fits a b (smaller a b) (≤-refl (smaller a b))

take-more : (a b c : Nat) → b ≤ c → (a - c) ≤ (a - b)
take-more a b c l = difference-least a c (a - b) (≤-trans a (b + (a - b)) (c + (a - b)) (difference-covers a b (a - b) (≤-refl (a - b))) (+-mono b c (a - b) (a - b) l (≤-refl (a - b))))

------------------------------------------------------------------------
-- 2. What a ledger tells

SamePairs : Ledger n → Ledger n → Set
SamePairs t t′ = (a b : Var _) → (low (look t a b) ≡ low (look t′ a b)) × (high (look t a b) ≡ high (look t′ a b))

-- For one cell: a triple's number counts from below as the first one that is stored, and 0 without any. From above, the smallest one counts.
More : List (Var n × Nat) → List (Var n × Nat) → Set
More ts ts′ = (a : Var _) → (found-third a ts ≤ found-third a ts′) × ((z : Nat) → known-third a ts′ z ≤ known-third a ts z)

-- The second one tells at least what the first one tells.
Tells : Ledger n → Ledger n → Set
Tells t t′ = SamePairs t t′ × ((b c : Var _) → More (thirds (look t b c)) (thirds (look t′ b c)))

more-refl : (ts : List (Var n × Nat)) → More ts ts
more-refl ts a = ≤-refl (found-third a ts) , λ z → ≤-refl (known-third a ts z)

more-trans : (ts ts′ ts″ : List (Var n × Nat)) → More ts ts′ → More ts′ ts″ → More ts ts″
more-trans ts ts′ ts″ h g a = ≤-trans (found-third a ts) (found-third a ts′) (found-third a ts″) (fst (h a)) (fst (g a))
                            , λ z → ≤-trans (known-third a ts″ z) (known-third a ts′ z) (known-third a ts z) (snd (g a) z) (snd (h a) z)

tells-refl : (t : Ledger n) → Tells t t
tells-refl t = (λ _ _ → refl , refl) , λ b c → more-refl (thirds (look t b c))

tells-trans : (t t′ t″ : Ledger n) → Tells t t′ → Tells t′ t″ → Tells t t″
tells-trans t t′ t″ (p , h) (q , g) = (λ a b → trans (fst (p a b)) (fst (q a b)) , trans (snd (p a b)) (snd (q a b)))
                                    , λ b c → more-trans (thirds (look t b c)) (thirds (look t′ b c)) (thirds (look t″ b c)) (h b c) (g b c)

third-up : (a : Var n) (ts : List (Var n × Nat)) (z z′ : Nat) → z ≤ z′ → known-third a ts z ≤ known-third a ts z′
third-up a []             z z′ l = l
third-up a ((b , v) ∷ ts) z z′ l = third-up a ts _ _ (by (same a b))
  where
  by : (d : Bool) → choose d (smaller v z) z ≤ choose d (smaller v z′) z′
  by true  = smaller-up v v z z′ (≤-refl v) l
  by false = l

------------------------------------------------------------------------
-- 3. The plan depends on the low numbers of the pairs only (CA33F.Rest).

same-plan : (t t′ : Ledger n) → SamePairs t t′ → planned t ≡ planned t′
same-plan t t′ p = one-plan t t′ (λ a b → fst (p a b))

------------------------------------------------------------------------
-- 4. The lower limit

module _ (ns : Family Nat n) (t t′ : Ledger n) (h : Tells t t′) where
  private
    lows-same : (a b : Var n) → low (look t a b) ≡ low (look t′ a b)
    lows-same a b = fst (fst h a b)

    squeezed-same : (x y z : Var n) → squeezed ns t x y z ≡ squeezed ns t′ x y z
    squeezed-same x y z = trans (cong (λ v → (v + low (look t y z)) - at ns y) (lows-same x y)) (cong (λ v → (low (look t′ x y) + v) - at ns y) (lows-same y z))

  certain-up : (a b c : Var n) → certain ns t a b c ≤ certain ns t′ a b c
  certain-up a b c = larger-up (found-third a (thirds (look t b c))) (found-third a (thirds (look t′ b c))) _ _ (fst (snd h b c a))
    (larger-up (squeezed ns t a b c) (squeezed ns t′ a b c) _ _ (as-is (squeezed-same a b c)) (larger-up (squeezed ns t b a c) (squeezed ns t′ b a c) _ _ (as-is (squeezed-same b a c)) (as-is (squeezed-same a c b))))

  private
    with-each-same : (ps : Family (Var n) m) (b : Var n) → with-each-high t ps b ≡ with-each-high t′ ps b
    with-each-same {zero}  _        b = refl
    with-each-same {suc m} (ps , a) b = trans (cong (_+ high (look t a b)) (with-each-same ps b)) (cong (with-each-high t′ ps b +_) (snd (fst h a b)))

    over-up : (F : Forest m) (ps : Family (Var n) m) (c : Var n) → over-certain ns t F ps c ≤ over-certain ns t′ F ps c
    over-up {zero}  _             _        c = tt
    over-up {suc m} (F , nothing) (ps , b) c = +-mono (over-certain ns t F ps c) (over-certain ns t′ F ps c) 0 0 (over-up F ps c) tt
    over-up {suc m} (F , just i)  (ps , b) c = +-mono (over-certain ns t F ps c) (over-certain ns t′ F ps c) (certain ns t (at ps i) b c) (certain ns t′ (at ps i) b c) (over-up F ps c) (certain-up (at ps i) b c)

    sum-up : (F : Forest m) (ps : Family (Var n) m) → sum-low ns t F ps ≤ sum-low ns t′ F ps
    sum-up {zero}  _       _        = tt
    sum-up {suc m} (F , o) (ps , b) = +-mono (sum-low ns t F ps) (sum-low ns t′ F ps) _ _ (sum-up F ps)
      (take-more (at ns b) (with-each-high t′ ps b - over-certain ns t′ F ps b) (with-each-high t ps b - over-certain ns t F ps b)
        (subst (λ w → (with-each-high t′ ps b - over-certain ns t′ F ps b) ≤ (w - over-certain ns t F ps b)) (sym (with-each-same ps b))
          (take-more (with-each-high t′ ps b) (over-certain ns t F ps b) (over-certain ns t′ F ps b) (over-up F ps b))))

  -- Whatever the choice is
  LOWER : (which : Choice n) → lowest (many-bounds which ns t) ≤ lowest (many-bounds which ns t′)
  LOWER which = subst (λ P → lowest (limits-with ns t (planned t)) ≤ lowest (limits-with ns t′ P)) (same-plan t t′ (fst h))
    (larger-up (largest ns) (largest ns) (sum-low ns t (forest-of (planned t)) (in-order (planned t) (everyone n))) (sum-low ns t′ (forest-of (planned t)) (in-order (planned t) (everyone n)))
      (≤-refl (largest ns)) (sum-up (forest-of (planned t)) (in-order (planned t) (everyone n))))

------------------------------------------------------------------------
-- 5. The upper limit

-- The same earlier members with the same numbers for the pairs
Alike : List (Near n) → List (Near n) → Set
Alike []             []               = ⊤
Alike []             (_ ∷ _)          = ⊥
Alike (_ ∷ _)        []               = ⊥
Alike ((a , p) ∷ as) ((a′ , p′) ∷ as′) = ((a ≡ a′) × ((low p ≡ low p′) × (high p ≡ high p′))) × Alike as as′

-- A choice that depends on nothing else
Steady : Choice n → Set
Steady which = (over over′ : Shared _) (as as′ : List (Near _)) → Alike as as′ → which over as ≡ which over′ as′

all-is-steady : Steady {n} all-earlier
all-is-steady over over′ []       []         _       = refl
all-is-steady over over′ (_ ∷ as) (_ ∷ as′) (_ , l) = cong (true ∷_) (all-is-steady over over′ as as′ l)
all-is-steady over over′ []       (_ ∷ _)   ()
all-is-steady over over′ (_ ∷ _)  []        ()

private
  -- Alike, and the second list's cells tell at least as much
  Better : List (Near n) → List (Near n) → Set
  Better []             []               = ⊤
  Better []             (_ ∷ _)          = ⊥
  Better (_ ∷ _)        []               = ⊥
  Better ((a , p) ∷ as) ((a′ , p′) ∷ as′) = ((a ≡ a′) × ((low p ≡ low p′) × ((high p ≡ high p′) × More (thirds p) (thirds p′)))) × Better as as′

  Fits : Near n → Near n → Set
  Fits (a , p) (a′ , p′) = (a ≡ a′) × ((low p ≡ low p′) × ((high p ≡ high p′) × More (thirds p) (thirds p′)))

  better-alike : (as as′ : List (Near n)) → Better as as′ → Alike as as′
  better-alike []       []         _                       = tt
  better-alike []       (_ ∷ _)    ()
  better-alike (_ ∷ _)  []         ()
  better-alike (_ ∷ as) (_ ∷ as′) ((e , (l , (g , _))) , b) = (e , (l , g)) , better-alike as as′ b

  kept-better : (bs : List Bool) (as as′ : List (Near n)) → Better as as′ → Better (kept bs as) (kept bs as′)
  kept-better []           as       as′        _       = tt
  kept-better (_ ∷ _)      []       []         _       = tt
  kept-better (_ ∷ _)      []       (_ ∷ _)    ()
  kept-better (_ ∷ _)      (_ ∷ _)  []         ()
  kept-better (true ∷ bs)  (_ ∷ as) (_ ∷ as′) (f , b) = f , kept-better bs as as′ b
  kept-better (false ∷ bs) (_ ∷ as) (_ ∷ as′) (_ , b) = kept-better bs as as′ b

  lows-alike : (as as′ : List (Near n)) → Better as as′ → lows as ≡ lows as′
  lows-alike []       []         _                       = refl
  lows-alike []       (_ ∷ _)    ()
  lows-alike (_ ∷ _)  []         ()
  lows-alike (a ∷ as) (a′ ∷ as′) ((_ , (l , _)) , b) = trans (cong (_+ low (snd a)) (lows-alike as as′ b)) (cong (lows as′ +_) l)

  largest-alike : (as as′ : List (Near n)) → Better as as′ → largest-low as ≡ largest-low as′
  largest-alike []       []         _                       = refl
  largest-alike []       (_ ∷ _)    ()
  largest-alike (_ ∷ _)  []         ()
  largest-alike (a ∷ as) (a′ ∷ as′) ((_ , (l , _)) , b) = trans (cong (larger (low (snd a))) (largest-alike as as′ b)) (cong (λ v → larger v (largest-low as′)) l)

  -- A number that is raised to another one, if a test says that this could matter: it is as good as raising it always.
  raised : (s best w : Nat) → w ≤ s → (b : Bool) → Means s best b → (best ≤ choose b best (larger best w)) × (w ≤ choose b best (larger best w))
  raised s best w l true  p = ≤-refl best , ≤-trans w s best l p
  raised s best w l false _ = larger-both best w

  not-above : (best w z : Nat) (b : Bool) → best ≤ z → w ≤ z → choose b best (larger best w) ≤ z
  not-above best w z true  p q = p
  not-above best w z false p q = larger-least best w z p q

  less : (a b : Nat) → (a - b) ≤ a
  less a b = difference-least a b a (below b a)
    where
    below : (b a : Nat) → a ≤ b + a
    below zero    a = ≤-refl a
    below (suc b) a = step a (b + a) (below b a)
      where
      step : (a c : Nat) → a ≤ c → a ≤ suc c
      step zero    c       _ = tt
      step (suc a) zero    ()
      step (suc a) (suc c) p = step a c p

module _ (t t′ : Ledger n) (h : Tells t t′) where
  private
    possible-down : (a b a′ b′ : Near n) → Fits a a′ → Fits b b′ → possible t′ a′ b′ ≤ possible t a b
    possible-down (a , p) (b , q) (a′ , p′) (b′ , q′) (e , (_ , (g , m))) (f , (_ , (k , w))) =
      subst (λ a′ → possible t′ (a′ , p′) (b′ , q′) ≤ possible t (a , p) (b , q)) e (subst (λ b′ → possible t′ (a , p′) (b′ , q′) ≤ possible t (a , p) (b , q)) f
        (≤-trans (known-third b (thirds p′) (known-third a (thirds q′) z′)) (known-third b (thirds p′) (known-third a (thirds q) z)) (known-third b (thirds p) (known-third a (thirds q) z))
          (third-up b (thirds p′) (known-third a (thirds q′) z′) (known-third a (thirds q) z)
            (≤-trans (known-third a (thirds q′) z′) (known-third a (thirds q) z′) (known-third a (thirds q) z) (snd (w a) z′) (third-up a (thirds q) z′ z (as-is (sym same-high)))))
          (snd (m b) (known-third a (thirds q) z))))
      where
      z  = smaller (high (look t a b)) (smaller (high p) (high q))
      z′ = smaller (high (look t′ a b)) (smaller (high p′) (high q′))
      same-high : z ≡ z′
      same-high = trans (cong (λ v → smaller v (smaller (high p) (high q))) (snd (fst h a b)))
        (trans (cong (λ v → smaller (high (look t′ a b)) (smaller v (high q))) g) (cong (λ v → smaller (high (look t′ a b)) (smaller (high p′) v)) k))

    ------------------------------------------------------------------
    -- Two earlier members

    -- `with-two` has a test before the triple is looked up.
    two-is : (u : Ledger n) (a b : Near n) (best : Nat) → with-two u a b best ≡ choose ((low (snd a) + low (snd b)) ≤ᵇ best) best (larger best ((low (snd a) + low (snd b)) - possible u a b))
    two-is u a b best with (low (snd a) + low (snd b)) ≤ᵇ best
    ... | true  = refl
    ... | false = refl

    two-up : (a b a′ b′ : Near n) → Fits a a′ → Fits b b′ → (best best′ : Nat) → best ≤ best′ → with-two t a b best ≤ with-two t′ a′ b′ best′
    two-up a b a′ b′ f g best best′ l = subst (_≤ with-two t′ a′ b′ best′) (sym (two-is t a b best)) (subst (choose (s ≤ᵇ best) best (larger best w) ≤_) (sym (two-is t′ a′ b′ best′))
      (not-above best w (choose (s′ ≤ᵇ best′) best′ (larger best′ w′)) (s ≤ᵇ best) (≤-trans best best′ _ l (fst R))
        (≤-trans w w′ _ (≤-trans w (s′ - possible t a b) w′ (as-is (cong (_- possible t a b) same-sum)) (take-more s′ (possible t′ a′ b′) (possible t a b) (possible-down a b a′ b′ f g))) (snd R))))
      where
      s  = low (snd a) + low (snd b)
      s′ = low (snd a′) + low (snd b′)
      w  = s - possible t a b
      w′ = s′ - possible t′ a′ b′
      same-sum : s ≡ s′
      same-sum = trans (cong (_+ low (snd b)) (fst (snd f))) (cong (low (snd a′) +_) (fst (snd g)))
      R = raised s′ best′ w′ (less s′ (possible t′ a′ b′)) (s′ ≤ᵇ best′) (tested s′ best′)

    seconds-up : (a a′ : Near n) → Fits a a′ → (bs bs′ : List (Near n)) → Better bs bs′ → (best best′ : Nat) → best ≤ best′ → seconds t a bs best ≤ seconds t′ a′ bs′ best′
    seconds-up a a′ f []       []         _       best best′ l = l
    seconds-up a a′ f []       (_ ∷ _)    ()
    seconds-up a a′ f (_ ∷ _)  []         ()
    seconds-up a a′ f (b ∷ bs) (b′ ∷ bs′) (g , r) best best′ l = seconds-up a a′ f bs bs′ r (with-two t a b best) (with-two t′ a′ b′ best′) (two-up a b a′ b′ f g best best′ l)

    firsts-up : (as as′ : List (Near n)) → Better as as′ → (best best′ : Nat) → best ≤ best′ → firsts t as best ≤ firsts t′ as′ best′
    firsts-up []       []         _       best best′ l = l
    firsts-up []       (_ ∷ _)    ()
    firsts-up (_ ∷ _)  []         ()
    firsts-up (a ∷ as) (a′ ∷ as′) (f , r) best best′ l = firsts-up as as′ r (seconds t a as best) (seconds t′ a′ as′ best′) (seconds-up a a′ f as as′ r best best′ l)

    discount-up : (as as′ : List (Near n)) → Better as as′ → discount-of t as ≤ discount-of t′ as′
    discount-up as as′ r = firsts-up as as′ r (largest-low as) (largest-low as′) (as-is (largest-alike as as′ r))

    ------------------------------------------------------------------
    -- Any number of them, for one choice

    with-all-down : (a a′ : Near n) → Fits a a′ → (bs bs′ : List (Near n)) → Better bs bs′ → with-all (possible t′) a′ bs′ ≤ with-all (possible t) a bs
    with-all-down a a′ f []       []         _       = tt
    with-all-down a a′ f []       (_ ∷ _)    ()
    with-all-down a a′ f (_ ∷ _)  []         ()
    with-all-down a a′ f (b ∷ bs) (b′ ∷ bs′) (g , r) = +-mono (with-all (possible t′) a′ bs′) (with-all (possible t) a bs) (possible t′ a′ b′) (possible t a b) (with-all-down a a′ f bs bs′ r) (possible-down a b a′ b′ f g)

    overlaps-down : (as as′ : List (Near n)) → Better as as′ → overlaps (possible t′) as′ ≤ overlaps (possible t) as
    overlaps-down []       []         _       = tt
    overlaps-down []       (_ ∷ _)    ()
    overlaps-down (_ ∷ _)  []         ()
    overlaps-down (a ∷ as) (a′ ∷ as′) (f , r) = +-mono (overlaps (possible t′) as′) (overlaps (possible t) as) (with-all (possible t′) a′ as′) (with-all (possible t) a as) (overlaps-down as as′ r) (with-all-down a a′ f as as′ r)

    gain-up : (as as′ : List (Near n)) → Better as as′ → gain (possible t) as ≤ gain (possible t′) as′
    gain-up as as′ r = subst (λ s → gain (possible t) as ≤ (s - overlaps (possible t′) as′)) (lows-alike as as′ r) (take-more (lows as) (overlaps (possible t′) as′) (overlaps (possible t) as) (overlaps-down as as′ r))

    -- `with-many` has a test before the gain is worked out.
    many-is : (u : Ledger n) (as : List (Near n)) (best : Nat) → with-many u as best ≡ choose (lows as ≤ᵇ best) best (larger best (gain (possible u) as))
    many-is u as best with lows as ≤ᵇ best
    ... | true  = refl
    ... | false = refl

    many-up : (as as′ : List (Near n)) → Better as as′ → (best best′ : Nat) → best ≤ best′ → with-many t as best ≤ with-many t′ as′ best′
    many-up as as′ r best best′ l = subst (_≤ with-many t′ as′ best′) (sym (many-is t as best)) (subst (choose (lows as ≤ᵇ best) best (larger best w) ≤_) (sym (many-is t′ as′ best′))
      (not-above best w (choose (lows as′ ≤ᵇ best′) best′ (larger best′ w′)) (lows as ≤ᵇ best) (≤-trans best best′ _ l (fst R)) (≤-trans w w′ _ (gain-up as as′ r) (snd R))))
      where
      w  = gain (possible t) as
      w′ = gain (possible t′) as′
      R = raised (lows as′) best′ w′ (less (lows as′) (overlaps (possible t′) as′)) (lows as′ ≤ᵇ best′) (tested (lows as′) best′)

    -- As in `near`: a member is listed if it shares something for certain.
    listed-if : Nat → Near n → List (Near n) → List (Near n)
    listed-if zero    a as = as
    listed-if (suc _) a as = a ∷ as

    near-is : (u : Ledger n) (ps : Family (Var n) m) (a x : Var n) → near u (ps , a) x ≡ listed-if (low (look u a x)) (a , look u a x) (near u ps x)
    near-is u ps a x with low (look u a x)
    ... | zero  = refl
    ... | suc _ = refl

    near-better : (ps : Family (Var n) m) (x : Var n) → Better (near t ps x) (near t′ ps x)
    near-better {zero}  _        x = tt
    near-better {suc m} (ps , a) x = subst (λ as → Better as (near t′ (ps , a) x)) (sym (near-is t ps a x)) (subst (Better (listed-if (low (look t a x)) (a , look t a x) (near t ps x))) (sym (near-is t′ ps a x))
      (subst (λ l → Better (listed-if (low (look t a x)) (a , look t a x) (near t ps x)) (listed-if l (a , look t′ a x) (near t′ ps x))) (fst (fst h a x)) (by (low (look t a x)))))
      where
      by : (l : Nat) → Better (listed-if l (a , look t a x) (near t ps x)) (listed-if l (a , look t′ a x) (near t′ ps x))
      by zero    = near-better ps x
      by (suc _) = (refl , (fst (fst h a x) , (snd (fst h a x) , snd h a x))) , near-better ps x

    module _ (which : Choice n) (steady : Steady which) where

      best-up : (as as′ : List (Near n)) → Better as as′ → best-of which t as ≤ best-of which t′ as′
      best-up as as′ r = subst (λ bs → best-of which t as ≤ with-many t′ (kept bs as′) (discount-of t′ as′)) (steady (possible t) (possible t′) as as′ (better-alike as as′ r))
        (many-up (kept bs as) (kept bs as′) (kept-better bs as as′ r) (discount-of t as) (discount-of t′ as′) (discount-up as as′ r))
        where
        bs = which (possible t) as

      savings-up : (ps : Family (Var n) m) → savings-with which t ps ≤ savings-with which t′ ps
      savings-up {zero}  _        = tt
      savings-up {suc m} (ps , x) = +-mono (savings-with which t ps) (savings-with which t′ ps) _ _ (savings-up ps) (best-up (near t ps x) (near t′ ps x) (near-better ps x))

  UPPER : (ns : Family Nat n) (which : Choice n) → Steady which → highest (many-bounds which ns t′) ≤ highest (many-bounds which ns t)
  UPPER ns which steady = subst (λ P → upper-with which ns t′ P ≤ upper-with which ns t (planned t)) (same-plan t t′ (fst h))
    (take-more (parts ns) (savings-with which t (in-order (planned t) (everyone n))) (savings-with which t′ (in-order (planned t) (everyone n))) (savings-up which steady (in-order (planned t) (everyone n))))

-- With a steady choice, a ledger that tells more has limits inside.
INSIDE : (which : Choice n) → Steady which → (ns : Family Nat n) (t t′ : Ledger n) → Tells t t′ → many-bounds which ns t ⊒ many-bounds which ns t′
INSIDE which steady ns t t′ h = LOWER ns t t′ h which , UPPER t t′ h ns which steady
