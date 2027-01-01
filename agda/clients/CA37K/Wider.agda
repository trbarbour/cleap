{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37K: when the limits with a memory don't get wider.
--
-- * As long as no pair changes, no look is wider than one before it (`SAME-PAIRS`), nor than the limits of CA36K's client for any ledger that somebody
--   looked at (`ALL-LOOKS`). So the best number of these looks tells nothing that the memory doesn't tell.
-- * A single look is never wider than the client's limits for the same ledger, whatever is remembered (`AS-GOOD`), also after a new pair.
-- * With a new pair the first point is false (Controls.agda). Then the best number is needed beside the memory, and `looked` keeps it (`NARROWS`).
module CA37K.Wider where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; Means ; tested ; smaller ; difference-least ; +-mono)
open import CA13H.Language using (Var)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (everyone ; same)
open import CA30E.Plan using (Plan ; _⊹_ ; in-order ; parts)
open import CA30R.Ledger
open import CA31D.Two using (Near ; near ; known-third ; possible ; largest-low ; with-two ; seconds ; firsts ; discount-of)
open import CA31E.Splits using (_⊒_ ; ⊒-trans ; ⊒-refl)
open import CA31R.Client using (narrower)
open import CA31R.Splits using (narrower-is)
open import CA32D.Many
open import CA32R.Combined using (many-bounds)
open import CA36K.Inside
open import CA36K.Paid using (second-is)
open import CA37K.Recall

private variable
  m n : Nat

private
  as-is : {a b : Nat} → a ≡ b → a ≤ b
  as-is {a} e = subst (a ≤_) e (≤-refl a)

  same-self : (x : Var n) → same x x ≡ true
  same-self {suc n} (inl _) = refl
  same-self {suc n} (inr x) = same-self x

------------------------------------------------------------------------
-- 1. More answers, and the same pairs: the same earlier blocks hold at least as much. These proofs are CA36K's, where they are private.

private
  Better : List (Near n) → List (Near n) → Set
  Better []             []               = ⊤
  Better []             (_ ∷ _)          = ⊥
  Better (_ ∷ _)        []               = ⊥
  Better ((a , p) ∷ as) ((a′ , p′) ∷ as′) = ((a ≡ a′) × ((low p ≡ low p′) × ((high p ≡ high p′) × More (thirds p) (thirds p′)))) × Better as as′

  Fits : Near n → Near n → Set
  Fits (a , p) (a′ , p′) = (a ≡ a′) × ((low p ≡ low p′) × ((high p ≡ high p′) × More (thirds p) (thirds p′)))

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


    ------------------------------------------------------------------
    -- 2. The noted choice is found again.

    again-is : (whole : Note n) (bs : List Bool) (as as′ : List (Near n)) → Better as as′ → kept (again whole (noted bs as) as′) as′ ≡ kept bs as′
    again-is whole []       []             []             _ = refl
    again-is whole (_ ∷ _)  []             []             _ = refl
    again-is whole bs       []             (_ ∷ _)        ()
    again-is whole bs       (_ ∷ _)        []             ()
    again-is whole []       ((a , _) ∷ as) ((a′ , p) ∷ as′) ((e , _) , r) = trans (cong (λ b → kept (choose b false (flag whole a′) ∷ again whole (noted [] as) as′) ((a′ , p) ∷ as′)) (is-same e))
        (again-is whole [] as as′ r)
      where
      is-same : {a b : Var n} → a ≡ b → same b a ≡ true
      is-same {a} refl = same-self a
    again-is whole (b ∷ bs) ((a , _) ∷ as) ((a′ , p) ∷ as′) ((e , _) , r) = trans (cong (λ c → kept (choose c b (flag whole a′) ∷ again whole (noted bs as) as′) ((a′ , p) ∷ as′)) (is-same e)) (by b)
      where
      is-same : {a b : Var n} → a ≡ b → same b a ≡ true
      is-same {a} refl = same-self a
      by : (b : Bool) → kept (b ∷ again whole (noted bs as) as′) ((a′ , p) ∷ as′) ≡ kept (b ∷ bs) ((a′ , p) ∷ as′)
      by true  = cong ((a′ , p) ∷_) (again-is whole bs as as′ r)
      by false = again-is whole bs as as′ r

    ------------------------------------------------------------------
    -- 3. A look after another one, with the same pairs

    old-stays : (old new : Taken) → worth old ≤ worth (better old new)
    old-stays old new = by (worth new ≤ᵇ worth old) (tested (worth new) (worth old))
      where
      weaker : (b a : Nat) → suc b ≤ a → b ≤ a
      weaker zero    a       _ = tt
      weaker (suc b) zero    ()
      weaker (suc b) (suc a) p = weaker b a p
      by : (d : Bool) → Means (worth new) (worth old) d → worth old ≤ worth (choose d old new)
      by true  _ = ≤-refl (worth old)
      by false p = weaker (worth old) (worth new) p

    valued-is : (as : List (Near n)) (old new : Taken) → worth old ≡ gain (possible t) (kept (marks old) as) → worth new ≡ gain (possible t) (kept (marks new) as) →
                worth (better old new) ≡ gain (possible t) (kept (marks (better old new)) as)
    valued-is as old new p q = by (worth new ≤ᵇ worth old)
      where
      by : (d : Bool) → worth (choose d old new) ≡ gain (possible t) (kept (marks (choose d old new)) as)
      by true  = p
      by false = q

    module _ (which : Choice n) where

      -- What was used is found again and holds at least as much now.
      used-up : (old whole : Note n) (as as′ : List (Near n)) → Better as as′ →
                let c = used which t old as ; note = noted (marks c) as in worth c ≤ worth (used which t′ note as′)
      used-up old whole as as′ r = ≤-trans (worth c) (gain (possible t) (kept (marks c) as)) (worth (used which t′ note as′))
        (as-is (valued-is as (valued t as (again old old as)) (valued t as (which (possible t) as)) refl refl))
        (≤-trans (gain (possible t) (kept (marks c) as)) (gain (possible t′) (kept (again note note as′) as′)) (worth (used which t′ note as′))
          (subst (λ ks → gain (possible t) (kept (marks c) as) ≤ gain (possible t′) ks) (sym (again-is note (marks c) as as′ r))
            (gain-up (kept (marks c) as) (kept (marks c) as′) (kept-better (marks c) as as′ r)))
          (old-stays (valued t′ as′ (again note note as′)) (valued t′ as′ (which (possible t′) as′))))
        where
        c    = used which t old as
        note = noted (marks c) as

      along-up : (whole whole′ : Memory n) (ps : Family (Var n) m) (M : Family (Var n × Note n) m) →
                 saved (along which t whole ps M) ≤ saved (along which t′ whole′ ps (notes (along which t whole ps M)))
      along-up {m = zero}  whole whole′ _        _       = tt
      along-up {m = suc m} whole whole′ (ps , x) (M , r) = +-mono (saved (along which t whole ps M)) (saved (along which t′ whole′ ps (notes (along which t whole ps M)))) _ _ (along-up whole whole′ ps M)
        (larger-up (discount-of t as) (discount-of t′ as′) (worth c) _ (discount-up as as′ r′)
          (subst (λ b → worth c ≤ worth (used which t′ (choose b note (search whole′ x)) as′)) (sym (same-self x)) (used-up (for-one whole x r) (for-one whole x r) as as′ r′)))
        where
        as   = near t ps x
        as′  = near t′ ps x
        r′   = near-better ps x
        c    = used which t (for-one whole x r) as
        note = noted (marks c) as

  -- Same pairs, and at least the same answers: the look at the second ledger, with what the first look noted, isn't wider.
  SAME-PAIRS : (which : Choice n) (ns : Family Nat n) (M : Memory n) → between (recalled which ns M t) ⊒ between (recalled which ns (memory (recalled which ns M t)) t′)
  SAME-PAIRS which ns M = LOWER ns t t′ h which
    , subst (λ P → highest (between (at-plan P)) ≤ highest (between (recalled which ns M t))) (same-plan t t′ (fst h))
        (take-more (parts ns) (saved (along which t M ps M)) (saved (along which t′ M′ ps M′)) (along-up which M M′ ps M))
    where
    ps = in-order (planned t) (everyone n)
    M′ = memory (recalled which ns M t)
    at-plan : Plan 0 n → Look n
    at-plan P = look-is (from-to (lowest (limits-with ns t′ P)) (parts ns - saved (along which t′ M′ (in-order P (everyone n)) M′))) M′

------------------------------------------------------------------------
-- 4. A look beside the client's limits for the same ledger

module _ (which : Choice n) (t : Ledger n) where
  private
    new-counts : (old new : Taken) → worth new ≤ worth (better old new)
    new-counts old new = by (worth new ≤ᵇ worth old) (tested (worth new) (worth old))
      where
      by : (d : Bool) → Means (worth new) (worth old) d → worth new ≤ worth (choose d old new)
      by true  p = p
      by false _ = ≤-refl (worth new)

    -- `with-many` is never more than the larger of both.
    many-within : (as : List (Near n)) (best : Nat) → with-many t as best ≤ larger best (gain (possible t) as)
    many-within as best with lows as ≤ᵇ best
    ... | true  = fst (larger-both best (gain (possible t) as))
    ... | false = ≤-refl (larger best (gain (possible t) as))

    along-more : (whole : Memory n) (ps : Family (Var n) m) (M : Family (Var n × Note n) m) → savings-with which t ps ≤ saved (along which t whole ps M)
    along-more {m = zero}  whole _        _       = tt
    along-more {m = suc m} whole (ps , x) (M , r) = +-mono (savings-with which t ps) (saved (along which t whole ps M)) (most-shared which t ps x) (larger e (worth (better old new))) (along-more whole ps M)
      (≤-trans (most-shared which t ps x) (larger e (worth new)) (larger e (worth (better old new))) (many-within (kept (which (possible t) as) as) e)
        (larger-up e e (worth new) (worth (better old new)) (≤-refl e) (new-counts old new)))
      where
      as  = near t ps x
      e   = discount-of t as
      old = valued t as (again (for-one whole x r) (for-one whole x r) as)
      new = valued t as (which (possible t) as)

  AS-GOOD : (ns : Family Nat n) (M : Memory n) → many-bounds which ns t ⊒ between (recalled which ns M t)
  AS-GOOD ns M = ≤-refl (lowest (many-bounds which ns t)) , take-more (parts ns) (savings-with which t ps) (saved (along which t M ps M)) (along-more M ps M)
    where ps = in-order (planned t) (everyone n)

------------------------------------------------------------------------
-- 5. Many looks

module _ (which : Choice n) (ns : Family Nat n) where

  -- Only the memory goes from look to look.
  looks : Look n → List (Ledger n) → Look n
  looks L []       = L
  looks L (t ∷ ts) = looks (recalled which ns (memory L) t) ts

  -- The client's way: the best number of all looks, and no memory
  numbers : Limits → List (Ledger n) → Limits
  numbers k []       = k
  numbers k (t ∷ ts) = numbers (narrower k (many-bounds which ns t)) ts

  -- Each one tells at least what the one before it tells, with the same pairs.
  Growing : Ledger n → List (Ledger n) → Set
  Growing t []        = ⊤
  Growing t (t′ ∷ ts) = Tells t t′ × Growing t′ ts

  private
    both-within : (k m w : Limits) → k ⊒ w → m ⊒ w → narrower k m ⊒ w
    both-within (from-to l h) (from-to l′ h′) w (p , p′) (q , q′) = larger-least l l′ (lowest w) p q , smaller-most h h′ (highest w) p′ q′
      where
      smaller-most : (a b z : Nat) → z ≤ a → z ≤ b → z ≤ smaller a b
      smaller-most a b z p q = by (a ≤ᵇ b)
        where
        by : (d : Bool) → z ≤ choose d a b
        by true  = p
        by false = q

    from-here : (t : Ledger n) (M : Memory n) (k : Limits) (ts : List (Ledger n)) → Growing t ts → k ⊒ between (recalled which ns M t) →
                numbers k ts ⊒ between (looks (recalled which ns M t) ts)
    from-here t M k []        _       p = p
    from-here t M k (t′ ∷ ts) (h , g) p = from-here t′ M′ (narrower k (many-bounds which ns t′)) ts g
        (both-within k (many-bounds which ns t′) (between (recalled which ns M′ t′)) (⊒-trans k (between (recalled which ns M t)) (between (recalled which ns M′ t′)) p (SAME-PAIRS t t′ h which ns M)) (AS-GOOD which t′ ns M′))
      where M′ = memory (recalled which ns M t)

  -- **With the same pairs the last look with a memory is as good as the best number of all looks at the same ledgers.**
  ALL-LOOKS : (t : Ledger n) (M : Memory n) (ts : List (Ledger n)) → Growing t ts → numbers (many-bounds which ns t) ts ⊒ between (looks (recalled which ns M t) ts)
  ALL-LOOKS t M ts g = from-here t M (many-bounds which ns t) ts g (AS-GOOD which t ns M)

  -- With the best number beside it no look makes the limits wider, whatever has changed, and they are no wider than the client's for this ledger.
  NARROWS : (L : Look n) (t : Ledger n) → (between L ⊒ between (looked which ns L t)) × (many-bounds which ns t ⊒ between (looked which ns L t))
  NARROWS L t = narrower-is (between L) (between R) , ⊒-trans (many-bounds which ns t) (between R) (narrower (between L) (between R)) (AS-GOOD which t ns (memory L)) (second-is (between L) (between R))
    where
    R = recalled which ns (memory L) t
