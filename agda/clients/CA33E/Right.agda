{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33E, the theorems, for any four members that each show finitely many things, and then for
-- CA27F's blocks.
--
-- * The number of all four is between the limits of the interval, and that of the union between those
--   that follow. If the interval has one number only, both are known.
-- * What is read off a sound ledger is right, whether or not CA31R's client made it.
-- * The way out keeps the number between the limits for every allowance. With ten solves and one
--   question for all four the limits meet, as in CA32P. If the interval has one number, no question for
--   all four is used up. An empty triple is such a case.

module CA33E.Right where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (Discrete ; subst ; sym ; trans ; cong)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; Means ; tested ; test-true ; smaller ; smaller-fits ; smaller-greatest ; +-zero ; +-suc ; +-comm ; +-assoc ; difference-least ; more)
open import CA13H.Language using (Val ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Lists using (Listing ; united)
open import CA29D.Exact using () renaming (module General to Pairs)
open import CA29D.Forest using (Family ; at)
import CA29D.OfBlocks as D
open import CA23S.Lists using (no-longer)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Right using (module Enclosed)
open import CA30R.Spend using (Question)
open import CA31D.Right using () renaming (module Tight to Two)
open import CA31E.Resume using (meets ; unasked)
open import CA31F.Right using (module Kept)
open import CA31R.Client using (narrower)
open import CA31R.Tight using (Step ; bounds ; module Tight)
open import CA32P.Escape using (Outcome ; outcome ; reached ; around ; left ; spare ; Counted ; full ; short ; module Count ; answer ; all-four ; six-pairs ; four-triples ; known ; some-zero ; p₁ ; p₂ ; p₃ ; p₄)
open import CA32P.Four using () renaming (module General to Numbers)
open import CA32P.Right using (module Finish)
open import CA33E.Client
open import CA33E.Interval
open import CA33E.Tight

private
  larger-least : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
  larger-least a b z p q = by (a ≤ᵇ b)
    where
    by : (d : Bool) → choose d b a ≤ z
    by true  = q
    by false = p

  if-meets : (k : Limits) → meets k ≡ true → highest k ≤ lowest k
  if-meets k e = subst (Means (highest k) (lowest k)) e (tested (highest k) (lowest k))

  both-ways : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
  both-ways zero    zero    _ _ = refl
  both-ways zero    (suc b) _ ()
  both-ways (suc a) zero    () _
  both-ways (suc a) (suc b) p q = cong suc (both-ways a b p q)

  taken-back : (u m k : Nat) → u + m ≡ k → (k - m) ≡ u
  taken-back u m k e = subst (λ v → (v - m) ≡ u) e (off u m)
    where
    off : (u m : Nat) → ((u + m) - m) ≡ u
    off u zero    = +-zero u
    off u (suc m) = trans (cong (_- suc m) (+-suc u m)) (off u m)

  -- What is taken off is less, so more is left.
  less-off : (k a b : Nat) → a ≤ b → (k - b) ≤ (k - a)
  less-off k       a       zero    l = subst (λ a → k ≤ (k - a)) (sym (both-ways a zero l tt)) (≤-refl k)
  less-off zero    a       (suc b) l = tt
  less-off (suc k) zero    (suc b) l = ≤-trans (k - b) k (suc k) (difference-least k b k (more b k)) (more 1 k)
  less-off (suc k) (suc a) (suc b) l = less-off k a b l

  right-up : (a b c : Nat) → b ≤ c → a + b ≤ a + c
  right-up zero    b c l = l
  right-up (suc a) b c l = right-up a b c l

-- If the number of all four is between its limits, that of the union is between those that follow.
union-between : (c : Proper) (u q : Nat) → u + (all-pairs c + q) ≡ without-four c → Between c q → (lowest (union-limits c) ≤ u) × (u ≤ highest (union-limits c))
union-between c u q e (l , h) = subst (union-with c (highest (four-limits c)) ≤_) is (off q (highest (four-limits c)) h)
                              , subst (_≤ union-with c (lowest (four-limits c))) is (off (lowest (four-limits c)) q l)
  where
  is : union-with c q ≡ u
  is = taken-back u (all-pairs c + q) (without-four c) e
  off : (a b : Nat) → a ≤ b → union-with c b ≤ union-with c a
  off a b p = less-off (without-four c) (all-pairs c + a) (all-pairs c + b) (right-up (all-pairs c) a b p)

------------------------------------------------------------------------
-- 1. Which members a tuple has to show. All 15 sets of the four members are treated alike.

private
  _∨_ : Bool → Bool → Bool
  true  ∨ _ = true
  false ∨ b = b

record Mask : Set where
  constructor mask
  field
    m₁ m₂ m₃ m₄ : Bool

private
  _∪_ : Mask → Mask → Mask
  mask a b c e ∪ mask a′ b′ c′ e′ = mask (a ∨ a′) (b ∨ b′) (c ∨ c′) (e ∨ e′)

  If : Bool → Set → Set
  If true  P = P
  If false P = ⊤

  if-left : {P : Set} (a b : Bool) → If (a ∨ b) P → If a P
  if-left true  b h = h
  if-left false b h = tt

  if-right : {P : Set} (a b : Bool) → If (a ∨ b) P → If b P
  if-right true  true  h = h
  if-right true  false h = tt
  if-right false b     h = h

  if-either : {P : Set} (a b : Bool) → If a P → If b P → If (a ∨ b) P
  if-either true  b h _ = h
  if-either false b _ h = h

module Interval {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
                (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
                (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Two d Shows listed meet meet-exact number number-right using (Sound ; two-enclosed)
  open Pairs d Shows listed meet meet-exact number number-right using (Some)
  open Enclosed d Shows listed meet meet-exact number number-right using (squeeze)
  open Kept d Shows listed meet meet-exact number number-right using (fewer)
  open Numbers d Shows listed meet meet-exact number number-right using (same-number ; three)
  open Finish d Shows listed meet meet-exact number number-right using (Inside ; known-right ; Fine ; count-fine ; Leaves ; count-leaves ; answers-of ; all-numbers ; after-good)

  module _ (a b c e : X) where

    All : Mask → A → Set
    All (mask m₁ m₂ m₃ m₄) v = If m₁ (Shows a v) × (If m₂ (Shows b v) × (If m₃ (Shows c v) × If m₄ (Shows e v)))

    -- A member that shows just what is in all of these
    Is : X → Mask → Set
    Is x m = (v : A) → Shows x v ⇔ All m v

    private
      from-left : (m n : Mask) (v : A) → All (m ∪ n) v → All m v
      from-left (mask a b c e) (mask a′ b′ c′ e′) v (p , q , r , s) = if-left a a′ p , if-left b b′ q , if-left c c′ r , if-left e e′ s

      from-right : (m n : Mask) (v : A) → All (m ∪ n) v → All n v
      from-right (mask a b c e) (mask a′ b′ c′ e′) v (p , q , r , s) = if-right a a′ p , if-right b b′ q , if-right c c′ r , if-right e e′ s

      from-both : (m n : Mask) (v : A) → All m v → All n v → All (m ∪ n) v
      from-both (mask a b c e) (mask a′ b′ c′ e′) v (p , q , r , s) (p′ , q′ , r′ , s′) = if-either a a′ p p′ , if-either b b′ q q′ , if-either c c′ r r′ , if-either e e′ s s′

    met : (x y : X) (m n : Mask) → Is x m → Is y n → Is (meet x y) (m ∪ n)
    met x y m n h k v = (λ s → let p , q = fst (meet-exact x y v) s in from-both m n v (fst (h v) p) (fst (k v) q))
                      , λ s → snd (meet-exact x y v) (snd (h v) (from-left m n v s) , snd (k v) (from-right m n v s))

    alike : (x y : X) (m : Mask) → Is x m → Is y m → number x ≡ number y
    alike x y m h k = same-number x y λ v → (λ s → snd (k v) (fst (h v) s)) , λ s → snd (h v) (fst (k v) s)

    inside : (x y : X) (m n : Mask) → Is x (m ∪ n) → Is y n → (v : A) → Shows x v → Shows y v
    inside x y m n h k v s = snd (k v) (from-right m n v (fst (h v) s))

    -- Two parts of y: together they aren't more than y and what they share.
    two-in : (y s t r : X) (i j k : Mask) → Is y k → Is s (i ∪ k) → Is t (k ∪ j) → Is r ((i ∪ k) ∪ (k ∪ j)) → number s + number t ≤ number y + number r
    two-in y s t r i j k hy hs ht hr = subst (λ n → n + number t ≤ number y + number r) (same-number (meet s y) s λ v → (λ p → fst (fst (meet-exact s y v) p)) , λ p → snd (meet-exact s y v) (p , in-y v p))
        (subst (λ n → number (meet s y) + n ≤ number y + number r) (same-number (meet y t) t λ v → (λ p → snd (fst (meet-exact y t v) p)) , λ p → snd (meet-exact y t v) (t-in-y v p , p))
          (squeeze s y t r λ v → (λ p → let q = fst (hr v) p ; l = snd (hs v) (from-left (i ∪ k) (k ∪ j) v q) ; m = snd (ht v) (from-right (i ∪ k) (k ∪ j) v q)
                                        in snd (meet-exact s y v) (l , in-y v l) , snd (meet-exact y t v) (t-in-y v m , m))
                               , λ (p , q) → snd (hr v) (from-both (i ∪ k) (k ∪ j) v (fst (hs v) (fst (fst (meet-exact s y v) p))) (fst (ht v) (snd (fst (meet-exact y t v) q))))))
      where
      in-y : (v : A) → Shows s v → Shows y v
      in-y v p = snd (hy v) (from-right i k v (fst (hs v) p))
      t-in-y : (v : A) → Shows t v → Shows y v
      t-in-y v p = snd (hy v) (from-left k j v (fst (ht v) p))

    -- Three parts of y, with what each two and all three share
    three-in : (y r s t rs rt st q : X) → ((v : A) → (Shows r v ⊎ Shows s v) ⊎ Shows t v → Shows y v) → number (meet r s) ≡ number rs → number (meet r t) ≡ number rt → number (meet s t) ≡ number st →
               number (meet (meet r s) t) ≡ number q → (number r + (number s + number t)) + number q ≤ number y + (number rs + (number rt + number st))
    three-in y r s t rs rt st q h e₁ e₂ e₃ e₄ = subst (_≤ number y + pairs) whole (left-up (size us) (number y) pairs small)
      where
      U : Σ (List A) (Listing d (λ v → (Shows r v ⊎ Shows s v) ⊎ Shows t v))
      U = united d (fst V) (fst (listed t)) (snd V) (snd (listed t))
        where V = united d (fst (listed r)) (fst (listed s)) (snd (listed r)) (snd (listed s))
      us = fst U
      pairs = number rs + (number rt + number st)
      left-up : (a b c : Nat) → a ≤ b → a + c ≤ b + c
      left-up a b c l = subst (_≤ b + c) (+-comm c a) (subst (c + a ≤_) (+-comm c b) (right-up c a b l))
      small : size us ≤ number y
      small = subst (size us ≤_) (number-right y (fst (listed y)) (snd (listed y))) (no-longer us (fst (listed y)) (fst (snd U)) λ v m → snd (snd (snd (listed y)) v) (h v (fst (snd (snd U) v) m)))
      whole : size us + pairs ≡ (number r + (number s + number t)) + number q
      whole = trans (cong (size us +_) (trans (both (sym e₁) (both (sym e₂) (sym e₃))) (sym (+-assoc (number (meet r s)) (number (meet r t)) (number (meet s t))))))
        (trans (three r s t us (snd U)) (both (+-assoc (number r) (number s) (number t)) e₄))
        where
        both : {a b c e : Nat} → a ≡ b → c ≡ e → a + c ≡ b + e
        both refl refl = refl

    numbers : Proper
    numbers = record
      { w = number a ; x = number b ; y = number c ; z = number e
      ; wx = number ab ; wy = number ac ; wz = number ae ; xy = number bc ; xz = number be ; yz = number ce
      ; wxy = number abc ; wxz = number abe ; wyz = number ace ; xyz = number bce }
      where
      ab = meet a b
      ac = meet a c
      ae = meet a e
      bc = meet b c
      be = meet b e
      ce = meet c e
      abc = meet ab c
      abe = meet ab e
      ace = meet ac e
      bce = meet bc e

    private
      I₁ I₂ I₃ I₄ : Mask
      I₁ = mask true false false false
      I₂ = mask false true false false
      I₃ = mask false false true false
      I₄ = mask false false false true

      is₁ : Is a I₁
      is₁ v = (λ p → p , tt , tt , tt) , fst
      is₂ : Is b I₂
      is₂ v = (λ p → tt , p , tt , tt) , λ h → fst (snd h)
      is₃ : Is c I₃
      is₃ v = (λ p → tt , tt , p , tt) , λ h → fst (snd (snd h))
      is₄ : Is e I₄
      is₄ v = (λ p → tt , tt , tt , p) , λ h → snd (snd (snd h))

      ab = met a b I₁ I₂ is₁ is₂
      ac = met a c I₁ I₃ is₁ is₃
      ae = met a e I₁ I₄ is₁ is₄
      bc = met b c I₂ I₃ is₂ is₃
      be = met b e I₂ I₄ is₂ is₄
      ce = met c e I₃ I₄ is₃ is₄
      abc = met (meet a b) c (I₁ ∪ I₂) I₃ ab is₃
      abe = met (meet a b) e (I₁ ∪ I₂) I₄ ab is₄
      ace = met (meet a c) e (I₁ ∪ I₃) I₄ ac is₄
      bce = met (meet b c) e (I₂ ∪ I₃) I₄ bc is₄
      every = met (meet (meet a b) c) e ((I₁ ∪ I₂) ∪ I₃) I₄ abc is₄

      Q = meet (meet (meet a b) c) e
      pair-in : (y s t : X) (k i j : Mask) → Is y k → Is s (i ∪ k) → Is t (k ∪ j) → Is Q ((i ∪ k) ∪ (k ∪ j)) → number s + number t ≤ number y + number Q
      pair-in y s t k i j hy hs ht hq = two-in y s t Q i j k hy hs ht hq

    -- The fourteen inequalities hold for the numbers of any four members.
    fitting : Fits numbers (number Q)
    fitting =
        ( pair-in _ _ _ (I₁ ∪ I₂) I₃ I₄ ab abc abe every
        , pair-in _ _ _ (I₁ ∪ I₃) I₂ I₄ ac abc ace every
        , pair-in _ _ _ (I₁ ∪ I₄) I₂ I₃ ae abe ace every
        , pair-in _ _ _ (I₂ ∪ I₃) I₁ I₄ bc abc bce every
        , pair-in _ _ _ (I₂ ∪ I₄) I₁ I₃ be abe bce every
        , pair-in _ _ _ (I₃ ∪ I₄) I₁ I₂ ce ace bce every , tt)
      , fewer Q (meet (meet a b) c) (inside _ _ I₄ ((I₁ ∪ I₂) ∪ I₃) every abc)
      , ( fewer Q (meet (meet a b) e) (inside _ _ I₃ ((I₁ ∪ I₂) ∪ I₄) every abe)
        , fewer Q (meet (meet a c) e) (inside _ _ I₂ ((I₁ ∪ I₃) ∪ I₄) every ace)
        , fewer Q (meet (meet b c) e) (inside _ _ I₁ ((I₂ ∪ I₃) ∪ I₄) every bce)
        , three-in a _ _ _ _ _ _ Q (λ v → (λ { (inl (inl p)) → fst (fst (meet-exact a b v) p) ; (inl (inr p)) → fst (fst (meet-exact a c v) p) ; (inr p) → fst (fst (meet-exact a e v) p) }))
            (alike _ _ _ (met _ _ _ _ ab ac) abc) (alike _ _ _ (met _ _ _ _ ab ae) abe) (alike _ _ _ (met _ _ _ _ ac ae) ace) (alike _ _ _ (met _ _ _ _ (met _ _ _ _ ab ac) ae) every)
        , three-in b _ _ _ _ _ _ Q (λ v → (λ { (inl (inl p)) → snd (fst (meet-exact a b v) p) ; (inl (inr p)) → fst (fst (meet-exact b c v) p) ; (inr p) → fst (fst (meet-exact b e v) p) }))
            (alike _ _ _ (met _ _ _ _ ab bc) abc) (alike _ _ _ (met _ _ _ _ ab be) abe) (alike _ _ _ (met _ _ _ _ bc be) bce) (alike _ _ _ (met _ _ _ _ (met _ _ _ _ ab bc) be) every)
        , three-in c _ _ _ _ _ _ Q (λ v → (λ { (inl (inl p)) → snd (fst (meet-exact a c v) p) ; (inl (inr p)) → snd (fst (meet-exact b c v) p) ; (inr p) → fst (fst (meet-exact c e v) p) }))
            (alike _ _ _ (met _ _ _ _ ac bc) abc) (alike _ _ _ (met _ _ _ _ ac ce) ace) (alike _ _ _ (met _ _ _ _ bc ce) bce) (alike _ _ _ (met _ _ _ _ (met _ _ _ _ ac bc) ce) every)
        , three-in e _ _ _ _ _ _ Q (λ v → (λ { (inl (inl p)) → snd (fst (meet-exact a e v) p) ; (inl (inr p)) → snd (fst (meet-exact b e v) p) ; (inr p) → snd (fst (meet-exact c e v) p) }))
            (alike _ _ _ (met _ _ _ _ ae be) abe) (alike _ _ _ (met _ _ _ _ ae ce) ace) (alike _ _ _ (met _ _ _ _ be ce) bce) (alike _ _ _ (met _ _ _ _ (met _ _ _ _ ae be) ce) every)
        , tt)

    four-between : Between numbers (number Q)
    four-between = fits-between numbers (number Q) fitting

  ----------------------------------------------------------------------
  -- 2. A family, and what is read off a sound ledger

  module _ (xs : Family X 4) (us : List A) (U : Listing d (Some xs) us) where
    private
      N = each number xs
      F = all-four meet number xs
      C = numbers (at xs p₁) (at xs p₂) (at xs p₃) (at xs p₄)

    four-inside : Inside (four-limits C) F
    four-inside = four-between (at xs p₁) (at xs p₂) (at xs p₃) (at xs p₄)

    union-inside : Inside (union-limits C) (size us)
    union-inside = union-between C (size us) F (all-numbers xs us U) four-inside

    -- One number in the interval is the number of all four.
    forced : meets (four-limits C) ≡ true → F ≡ highest (four-limits C)
    forced e = both-ways F (highest (four-limits C)) (snd four-inside) (≤-trans (highest (four-limits C)) (lowest (four-limits C)) F (if-meets (four-limits C) e) (fst four-inside))

    Truly : Told → Set
    Truly (needs _ _) = ⊤
    Truly (tells k u) = Inside k F × Inside u (size us)

    module _ (t : Ledger 4) (s : Sound xs t) where

      private
        all-known : (qs : List (Question 4)) → without-answer N t qs ≡ [] → answers N t qs ≡ answers-of xs qs
        all-known []       e = refl
        all-known (q ∷ qs) e = by (unasked N t q) refl e
          where
          by : (b : Bool) → unasked N t q ≡ b → choose b (q ∷ without-answer N t qs) (without-answer N t qs) ≡ [] → (known N t q ∷ answers N t qs) ≡ (answer meet number xs q ∷ answers-of xs qs)
          by true  _ ()
          by false u e = two (known-right xs t q s u) (all-known qs e)
            where
            two : {v w : Nat} {vs ws : List Nat} → v ≡ w → vs ≡ ws → (v ∷ vs) ≡ (w ∷ ws)
            two refl refl = refl

        apart : (qs rs : List (Question 4)) → without-answer N t (qs ++ rs) ≡ [] → (without-answer N t qs ≡ []) × (without-answer N t rs ≡ [])
        apart []       rs e = refl , e
        apart (q ∷ qs) rs = by (unasked N t q)
          where
          by : (b : Bool) → choose b (q ∷ without-answer N t (qs ++ rs)) (without-answer N t (qs ++ rs)) ≡ [] → (choose b (q ∷ without-answer N t qs) (without-answer N t qs) ≡ []) × (without-answer N t rs ≡ [])
          by true  ()
          by false e = apart qs rs e

      read-right : Truly (read N t)
      read-right = by (without-answer N t (six-pairs ++ four-triples)) refl
        where
        by : (qs : List (Question 4)) → without-answer N t (six-pairs ++ four-triples) ≡ qs → Truly (told N t qs (proper-of N (answers N t six-pairs) (answers N t four-triples)))
        by (_ ∷ _) _ = tt
        by []      e = subst (λ c → Inside (four-limits c) F × Inside (union-limits c) (size us)) (sym same) (four-inside , union-inside)
          where
          same : proper-of N (answers N t six-pairs) (answers N t four-triples) ≡ C
          same = trans (cong (λ ps → proper-of N ps (answers N t four-triples)) (all-known six-pairs (fst (apart six-pairs four-triples e))))
                       (cong (proper-of N (answers-of xs six-pairs)) (all-known four-triples (snd (apart six-pairs four-triples e))))

    --------------------------------------------------------------------
    -- 3. The way out

    open Settle meet number xs N
    open Count meet number xs N using (count)

    Good : Outcome 4 → Set
    Good o = Sound xs (reached o) × Inside (around o) (size us)

    private
      narrower-inside : (k k′ : Limits) → Inside k (size us) → Inside k′ (size us) → Inside (narrower k k′) (size us)
      narrower-inside k k′ (l , h) (l′ , h′) = larger-least (lowest k) (lowest k′) (size us) l l′ , smaller-greatest (highest k) (highest k′) (size us) h h′

      settle-good : (t : Ledger 4) (k : Limits) (left spare : Nat) → Sound xs t → Inside k (size us) → Good (settle t k left spare C)
      settle-good t k left s h i = by s (meets (four-limits C))
        where
        by : (s : Nat) (b : Bool) → Good (settle-if t k left C s b)
        by s       true  = h , union-inside
        by zero    false = h , narrower-inside k (union-limits C) i union-inside
        by (suc s) false = h , subst (λ u → Inside (from-to u u) (size us)) (sym exact) (≤-refl (size us) , ≤-refl (size us))
          where
          exact : union-with C F ≡ size us
          exact = taken-back (size us) (all-pairs C + F) (without-four C) (all-numbers xs us U)

      after-triples-good : (k : Limits) (s : Nat) (c : Counted 4) → Inside k (size us) → Fine xs four-triples c → Good (after-triples k s (answers-of xs six-pairs) c)
      after-triples-good k s (short t)        i h          = h , narrower-inside k (bounds N t) i (two-enclosed xs t h (planned t) us U)
      after-triples-good k s (full ._ t left) i (refl , h) = settle-good t k left s h i

      after-pairs-good : (k : Limits) (s : Nat) (c : Counted 4) → Inside k (size us) → Fine xs six-pairs c → Good (after-pairs k s c)
      after-pairs-good k s (short t)        i h          = h , narrower-inside k (bounds N t) i (two-enclosed xs t h (planned t) us U)
      after-pairs-good k s (full ._ t left) i (refl , h) = after-triples-good k s (count four-triples t left) i (count-fine xs four-triples t left h)

    attempt-good : (t : Ledger 4) (k : Limits) (left spare : Nat) → Sound xs t → Inside k (size us) → Good (attempt t k left spare)
    attempt-good t k left s h i = by (meets k)
      where
      by : (b : Bool) → Good (choose b (outcome t k left s) (after-pairs k s (count six-pairs t left)))
      by true  = h , i
      by false = after-pairs-good k s (count six-pairs t left) i (count-fine xs six-pairs t left h)

    -- With ten solves the pairs and triples are complete, and one question for all four is enough. It
    -- is given back if the interval has one number.
    Settled : Outcome 4 → Set
    Settled o = highest (around o) ≤ lowest (around o)

    -- After ten solves, with s questions allowed
    Ends : Nat → Outcome 4 → Set
    Ends s o = (meets (four-limits C) ≡ true → Settled o × (spare o ≡ s)) × (1 ≤ s → Settled o)

    private
      union-meets : (c : Proper) → meets (four-limits c) ≡ true → highest (union-limits c) ≤ lowest (union-limits c)
      union-meets c e = less-off (without-four c) (all-pairs c + highest (four-limits c)) (all-pairs c + lowest (four-limits c)) (right-up (all-pairs c) (highest (four-limits c)) (lowest (four-limits c)) (if-meets (four-limits c) e))

      settle-ends : (t : Ledger 4) (k : Limits) (left s : Nat) → Ends s (settle t k left s C)
      settle-ends t k left s = by s (meets (four-limits C)) refl
        where
        by : (s : Nat) (b : Bool) → meets (four-limits C) ≡ b → (b ≡ true → Settled (settle-if t k left C s b) × (spare (settle-if t k left C s b) ≡ s)) × (1 ≤ s → Settled (settle-if t k left C s b))
        by s       true  e = (λ _ → union-meets C e , refl) , λ _ → union-meets C e
        by zero    false e = (λ ()) , λ ()
        by (suc s) false e = (λ ()) , λ _ → ≤-refl (union-with C F)

    ten-enough : (t : Ledger 4) (k : Limits) (left s : Nat) → Sound xs t → 10 ≤ left → Ends s (attempt t k left s)
    ten-enough t k left s h l = by (meets k) refl
      where
      triples-end : (c : Counted 4) → Leaves xs 0 c → Fine xs four-triples c → Ends s (after-triples k s (answers-of xs six-pairs) c)
      triples-end (full ._ t left) _ (refl , _) = settle-ends t k left s
      triples-end (short _)        ()
      pairs-end : (c : Counted 4) → Leaves xs 4 c → Fine xs six-pairs c → Ends s (after-pairs k s c)
      pairs-end (full ._ t left) l (refl , h) = triples-end (count four-triples t left) (count-leaves xs four-triples t 0 left l) (count-fine xs four-triples t left h)
      pairs-end (short _)        ()
      by : (b : Bool) → meets k ≡ b → Ends s (choose b (outcome t k left s) (after-pairs k s (count six-pairs t left)))
      by true  e = (λ _ → if-meets k e , refl) , λ _ → if-meets k e
      by false _ = pairs-end (count six-pairs t left) (count-leaves xs six-pairs t 4 left l) (count-fine xs six-pairs t left h)

    -- CA32P's second way to save the question is one of these.
    empty-forced : some-zero (answers-of xs four-triples) ≡ true → meets (four-limits C) ≡ true
    empty-forced e = test-true (highest (four-limits C)) (lowest (four-limits C)) (subst (_≤ lowest (four-limits C)) (sym (none (highest (four-limits C)) (zero-first (Proper.wxy C) (Proper.wxz C) (Proper.wyz C) (Proper.xyz C) _ e))) tt)
      where
      none : (a : Nat) → a ≤ 0 → a ≡ 0
      none zero    _ = refl
      none (suc _) ()
      first-fits : (a b : Nat) → smaller a b ≤ a
      first-fits a b = fst (smaller-fits a b (smaller a b) (≤-refl (smaller a b)))
      then-fits : (a b k : Nat) → b ≤ k → smaller a b ≤ k
      then-fits a b k l = ≤-trans (smaller a b) b k (snd (smaller-fits a b (smaller a b) (≤-refl (smaller a b)))) l
      zero-first : (k l m o r : Nat) → some-zero (k ∷ l ∷ m ∷ o ∷ []) ≡ true → smaller k (smaller l (smaller m (smaller o r))) ≤ 0
      zero-first zero    l       m       o       r _ = first-fits 0 (smaller l (smaller m (smaller o r)))
      zero-first (suc k) zero    m       o       r _ = then-fits (suc k) (smaller 0 (smaller m (smaller o r))) 0 (first-fits 0 (smaller m (smaller o r)))
      zero-first (suc k) (suc l) zero    o       r _ = then-fits (suc k) (smaller (suc l) (smaller 0 (smaller o r))) 0 (then-fits (suc l) (smaller 0 (smaller o r)) 0 (first-fits 0 (smaller o r)))
      zero-first (suc k) (suc l) (suc m) zero    r _ = then-fits (suc k) (smaller (suc l) (smaller (suc m) (smaller 0 r))) 0
        (then-fits (suc l) (smaller (suc m) (smaller 0 r)) 0 (then-fits (suc m) (smaller 0 r) 0 (first-fits 0 r)))
      zero-first (suc k) (suc l) (suc m) (suc o) r ()

    --------------------------------------------------------------------
    -- 4. After CA31R's client, whatever its parts were

    module _ (steps : List Step) (period : Maybe Nat) (parts : List Nat) (extra spares : Nat) where

      after : Outcome 4
      after = Opened.after-parts meet number steps period parts extra spares xs

      private
        module T = Tight meet number xs N steps period
        w = T.add-all parts (T.start , 0)
        -- CA32P's way out does nothing without an allowance, so its theorem speaks of CA31R's client.
        held = after-good xs us U steps period parts 0 0

      after-inside : Good after
      after-inside = attempt-good (T.ledger-of (fst w)) (T.best (fst w)) (snd w + extra) spares (fst held) (snd held)

      after-ends : 10 ≤ extra → Ends spares after
      after-ends l = ten-enough (T.ledger-of (fst w)) (T.best (fst w)) (snd w + extra) spares (fst held) (≤-trans 10 extra (snd w + extra) l (more (snd w) extra))

------------------------------------------------------------------------
-- 5. CA27F's blocks

module OfBlocks {j : Nat} = Interval (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right

module _ {j : Nat} (as : Family (Block j) 4) (us : List (Val j)) (U : Lists (D.Some as) us) (steps : List Step) (period : Maybe Nat) (parts : List Nat) (more spares : Nat) where

  union-around : let k = around (Blocks.after-parts steps period parts more spares as) in (lowest k ≤ size us) × (size us ≤ highest k)
  union-around = snd (OfBlocks.after-inside as us U steps period parts more spares)

  -- With ten solves more, and one question for all four, the number is known.
  union-known : 10 ≤ more → 1 ≤ spares → highest (around (Blocks.after-parts steps period parts more spares as)) ≤ lowest (around (Blocks.after-parts steps period parts more spares as))
  union-known l = snd (OfBlocks.after-ends as us U steps period parts more spares l)
