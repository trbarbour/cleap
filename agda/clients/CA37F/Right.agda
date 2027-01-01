{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37F, what a five that is found means. The ledger must be sound, and each answer for four must be right. Then
--
-- * the five members are different (`all-differ`), and at least as many tuples as the search says are in all of them (`really-shared`);
-- * a longer anchor finds at least what a shorter one does, if all numbers are exact (`longer-anchor`);
-- * without a number for one of the others an anchor proves nothing (`nothing-unknown`): the inequality can't hold with a 0.
--
-- The inequality itself needs no list of tuples (`anchor`). It is CA30R's one for two sets inside P, used once for each further member.
module CA37F.Right where

open import Kics.Base
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (# ; _⊕_ ; arrange ; _-_ ; _<_ ; _≤ᵇ_ ; choose ; smaller ; +-zero ; +-comm ; +-assoc ; +-mono ; reflexive ; difference-least)
open import CA13H.Language using (Val ; Var ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Lists using (Listing)
open import CA29D.Forest using (Family ; at)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each ; everyone)
open import CA30E.Orders using (at-each)
open import CA30R.Ledger
open import CA30R.Right using () renaming (module Enclosed to Old)
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31D.Right using () renaming (module Tight to Two)
open import CA31E.Resume using (unasked)
open import CA32P.Escape using (Order ; answer ; known ; found ; most-found ; other-orders)
open import CA32P.Four using () renaming (module General to Numbers)
open import CA32P.Right using (module Finish)
open import CA34H.Cliques using (names)
open import CA35D.Right using (All-in)
open import CA35E.Cycle using (same-var)
open import CA35E.Right using (same-var-is)
open import CA36E.Quads using (Four ; four ; Five ; five ; Answers)
open import CA36E.Right using (module Fifths)
open import CA36F.Batch using (Plan)
import CA36R.Client as CA36R
open import CA36R.Right using (Good ; turns-good)
open import CA37F.Anchor renaming (Found to Named ; found to named)

private variable
  A B : Set
  m n : Nat

------------------------------------------------------------------------
-- 1. Lists, choices and numbers

private
  chosen : (P : B → Set) (b : Bool) {x y : B} → (b ≡ true → P x) → (b ≡ false → P y) → P (choose b x y)
  chosen P true  f g = f refl
  chosen P false f g = g refl

  no : true ≡ false → ⊥
  no ()

  yes-both : (a b : Bool) → (a also b) ≡ true → (a ≡ true) × (b ≡ true)
  yes-both true  b e = refl , e
  yes-both false b ()

  larger-below : (a b u : Nat) → a ≤ u → b ≤ u → larger a b ≤ u
  larger-below a b u p q = by (a ≤ᵇ b)
    where
    by : (c : Bool) → choose c b a ≤ u
    by true  = q
    by false = p

  larger-left : (a b : Nat) → a ≤ larger a b
  larger-left a b = by (a ≤ᵇ b) refl
    where
    is-below : (a b : Nat) → (a ≤ᵇ b) ≡ true → a ≤ b
    is-below zero    b       _ = tt
    is-below (suc a) zero    ()
    is-below (suc a) (suc b) e = is-below a b e
    by : (c : Bool) → (a ≤ᵇ b) ≡ c → a ≤ choose c b a
    by true  e = is-below a b e
    by false _ = ≤-refl a

  just-is : {a b : A} → just a ≡ just b → a ≡ b
  just-is {a = a} e = cong (λ { (just x) → x ; nothing → a }) e

  is-in : (a : Var n) (bs : List (Var n)) → one-of a bs ≡ true → a ∈ bs
  is-in a []       ()
  is-in a (b ∷ bs) = chosen (λ c → c ≡ true → a ∈ (b ∷ bs)) (same-var _ a b) (λ e _ → inl (sym (same-var-is _ a b e))) (λ _ m → inr (is-in a bs m))

  holds-in : {P : A → Set} (as : List A) → All-in P as → {a : A} → a ∈ as → P a
  holds-in (a ∷ as) (p , ps) (inl e) = subst _ e p
  holds-in (a ∷ as) (p , ps) (inr m) = holds-in as ps m

  all-from : {P : Var n → Set} (as bs : List (Var n)) → all-of as bs ≡ true → All-in P bs → All-in P as
  all-from []       bs _ h = tt
  all-from (a ∷ as) bs e h = let p , q = yes-both (one-of a bs) (all-of as bs) e in holds-in bs h (is-in a bs p) , all-from as bs q h

those-of : (A → B) → List A → List B
those-of f []       = []
those-of f (a ∷ as) = f a ∷ those-of f as

------------------------------------------------------------------------
-- 2. Different members

Differ : List (Var n) → Set
Differ []       = ⊤
Differ (a ∷ as) = All-in (λ b → a ≡ b → ⊥) as × Differ as

private
  same-itself : (w : Nat) (a : Var w) → same-var w a a ≡ true
  same-itself (suc w) (inl _) = refl
  same-itself (suc w) (inr a) = same-itself w a

  none-of : (a : Var n) (bs : List (Var n)) → one-of a bs ≡ false → All-in (λ b → a ≡ b → ⊥) bs
  none-of a []       _ = tt
  none-of a (b ∷ bs) = chosen (λ c → c ≡ false → All-in (λ b → a ≡ b → ⊥) (b ∷ bs)) (same-var _ a b) (λ _ ())
    λ e h → (λ p → no (trans (sym (same-itself _ a)) (trans (cong (same-var _ a) p) e))) , none-of a bs h

differ : (as : List (Var n)) → different as ≡ true → Differ as
differ []       _ = tt
differ (a ∷ as) = by (one-of a as) refl
  where
  by : (b : Bool) → one-of a as ≡ b → choose b false (different as) ≡ true → Differ (a ∷ as)
  by true  _ ()
  by false e h = none-of a as e , differ as h

list-of : Five n → List (Var n)
list-of (five a b c e o) = a ∷ b ∷ c ∷ e ∷ o ∷ []

as-five-is : (ps : List (Var n)) (k : Nat) (f : Named n) → as-five ps k ≡ just f → (ps ≡ list-of (five-members f)) × ((shares f ≡ k) × (different ps ≡ true))
as-five-is []                            k       f ()
as-five-is (_ ∷ [])                      k       f ()
as-five-is (_ ∷ _ ∷ [])                  k       f ()
as-five-is (_ ∷ _ ∷ _ ∷ [])              k       f ()
as-five-is (_ ∷ _ ∷ _ ∷ _ ∷ [])          k       f ()
as-five-is (_ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _) k       f ()
as-five-is (_ ∷ _ ∷ _ ∷ _ ∷ _ ∷ [])      zero    f ()
as-five-is ps@(a ∷ b ∷ c ∷ e ∷ o ∷ []) (suc k) f = by (different ps) refl
  where
  g = named (five a b c e o) k
  by : (d : Bool) → different ps ≡ d → choose d (just g) nothing ≡ just f → (ps ≡ list-of (five-members f)) × ((shares f ≡ suc k) × (different ps ≡ true))
  by true  h q = subst (λ f → (ps ≡ list-of (five-members f)) × ((shares f ≡ suc k) × (different ps ≡ true))) (just-is q) (refl , refl , h)
  by false _ ()

------------------------------------------------------------------------
-- 3. The inequality, for members that each show finitely many things

module General {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
               (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
               (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Old d Shows listed meet meet-exact number number-right using (squeeze ; certain-right)
  open Two d Shows listed meet meet-exact number number-right using (Sound)
  open Numbers d Shows listed meet meet-exact number number-right using (same-number)
  open Finish d Shows listed meet meet-exact number number-right using (known-right)
  open Fifths d Shows listed meet meet-exact number number-right using (Sound₄ ; asked₄)

  private
    into : (x y : X) (v : A) → Shows x v → Shows y v → Shows (meet x y) v
    into x y v p q = snd (meet-exact x y v) (p , q)

    out : (x y : X) (v : A) → Shows (meet x y) v → Shows x v × Shows y v
    out x y v = fst (meet-exact x y v)

  -- What `p` shares with all of these
  with-all : X → List X → X
  with-all p []       = p
  with-all p (b ∷ bs) = meet (with-all p bs) b

  all-met : X → List X → Nat
  all-met p []       = 0
  all-met p (b ∷ bs) = number (meet p b) + all-met p bs

  private
    inside : (p : X) (bs : List X) (v : A) → Shows (with-all p bs) v → Shows p v
    inside p []       v s = s
    inside p (b ∷ bs) v s = inside p bs v (fst (out (with-all p bs) b v s))

    -- Two sets inside p
    one-more : (p q b : X) → ((v : A) → Shows q v → Shows p v) → number q + number (meet p b) ≤ number p + number (meet q b)
    one-more p q b h = subst (λ k → k + number (meet p b) ≤ number p + number (meet q b)) (same-number (meet q p) q λ v → (λ s → fst (out q p v s)) , λ s → into q p v s (h v s))
      (squeeze q p b (meet q b) λ v → (λ s → let x , y = out q b v s in into q p v x (h v x) , into p b v (h v x) y) , λ (s , r) → into q b v (fst (out q p v s)) (snd (out p b v r)))

    subst₂-≤ : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → a ≤ b → a′ ≤ b′
    subst₂-≤ refl refl h = h

    swapped : (a b c : Nat) → a + (b + c) ≡ b + (c + a)
    swapped a b c = trans (+-comm a (b + c)) (+-assoc b c a)

  -- If each of m things in p were in at most m - 1 of the others, the left side would be at most the first part of the right one.
  anchor : (p : X) (bs : List X) → all-met p bs ≤ all-but-one (number p) bs + number (with-all p bs)
  anchor p []             = tt
  anchor p (b ∷ [])       = reflexive (+-zero (number (meet p b)))
  anchor p (b ∷ c ∷ bs) = ≤-trans (M + S) (M + (T + Q)) ((P + T) + R) (+-mono M M S (T + Q) (≤-refl M) (anchor p (c ∷ bs)))
      (subst (_≤ (P + T) + R) (sym (swapped M T Q)) (subst (T + (Q + M) ≤_) (trans (sym (+-assoc T P R)) (cong (_+ R) (+-comm T P)))
        (+-mono T T (Q + M) (P + R) (≤-refl T) (one-more p (with-all p (c ∷ bs)) b (inside p (c ∷ bs))))))
    where
    P = number p
    M = number (meet p b)
    S = all-met p (c ∷ bs)
    T = all-but-one P (c ∷ bs)
    Q = number (with-all p (c ∷ bs))
    R = number (meet (with-all p (c ∷ bs)) b)

  -- An anchor with one more member is at least as good. Move b from the others into the anchor: the excess doesn't fall.
  longer-anchor : (p b c : X) (cs : List X) →
    all-met p (b ∷ c ∷ cs) + all-but-one (number (meet p b)) (c ∷ cs) ≤ all-met (meet p b) (c ∷ cs) + all-but-one (number p) (b ∷ c ∷ cs)
  longer-anchor p b c [] = subst₂-≤ (sym (trans (+-zero (V + (C + 0))) (cong (V +_) (+-zero C))))
      (trans (+-comm P D) (sym (trans (cong (_+ (P + 0)) (+-zero D)) (cong (D +_) (+-zero P)))))
      (one-more p (meet p b) c λ v s → fst (out p b v s))
    where
    P = number p
    V = number (meet p b)
    C = number (meet p c)
    D = number (meet (meet p b) c)
  longer-anchor p b c cs@(e ∷ es) = subst₂-≤
      (arrange (V ∷ C ∷ S ∷ T ∷ []) ((# 0 ⊕ # 1) ⊕ ((# 0 ⊕ # 2) ⊕ # 3)) ((# 0 ⊕ (# 1 ⊕ # 2)) ⊕ (# 0 ⊕ # 3)) refl)
      (arrange (P ∷ D ∷ Q ∷ U ∷ []) ((# 0 ⊕ # 1) ⊕ (# 2 ⊕ (# 0 ⊕ # 3))) ((# 1 ⊕ # 2) ⊕ (# 0 ⊕ (# 0 ⊕ # 3))) refl)
      (+-mono (V + C) (P + D) ((V + S) + T) (Q + (P + U)) (one-more p (meet p b) c λ v s → fst (out p b v s)) (longer-anchor p b e es))
    where
    P = number p
    V = number (meet p b)
    C = number (meet p c)
    D = number (meet (meet p b) c)
    S = all-met p cs
    T = all-but-one V cs
    Q = all-met (meet p b) cs
    U = all-but-one P cs

  ----------------------------------------------------------------------
  -- 4. What is read

  module _ {n : Nat} (xs : Family X n) where
    private
      N     = each number xs
      asked = answer meet number xs

    -- `x` shows what all of these members show.
    Common : List (Var n) → X → Set
    Common ps x = (v : A) → Shows x v ⇔ All-in (λ a → Shows (at xs a) v) ps

    private
      as-many : (ps qs : List (Var n)) (x y : X) → Common ps x → Common qs y → ((v : A) → let S = λ a → Shows (at xs a) v in All-in S ps ⇔ All-in S qs) → number x ≡ number y
      as-many ps qs x y f g h = same-number x y λ v → (λ s → snd (g v) (fst (h v) (fst (f v) s))) , λ s → snd (f v) (snd (h v) (fst (g v) s))

      of-one : (a : Var n) → Common (a ∷ []) (at xs a)
      of-one a v = (λ s → s , tt) , fst

      of-two : (a b : Var n) → Common (a ∷ b ∷ []) (meet (at xs a) (at xs b))
      of-two a b v = (λ s → let p , q = out _ _ v s in p , q , tt) , λ (p , q , _) → into _ _ v p q

      of-three : (a b c : Var n) → Common (a ∷ b ∷ c ∷ []) (meet (meet (at xs a) (at xs b)) (at xs c))
      of-three a b c v = (λ s → let r , z = out _ _ v s ; p , q = out _ _ v r in p , q , z , tt) , λ (p , q , z , _) → into _ _ v (into _ _ v p q) z

      of-these : (f : Four n) → Common (members-of f) (meet (meet (meet (at xs (Four.a f)) (at xs (Four.b f))) (at xs (Four.c f))) (at xs (Four.e f)))
      of-these (four a b c e) v = (λ s → let r , z = out _ _ v s ; q , y = out _ _ v r ; w , x = out _ _ v q in w , x , y , z , tt)
        , λ (w , x , y , z , _) → into _ _ v (into _ _ v (into _ _ v w x) y) z

    five-as-one : Five n → X
    five-as-one (five a b c e o) = meet (meet (meet (meet (at xs a) (at xs b)) (at xs c)) (at xs e)) (at xs o)

    private
      of-five : (f : Five n) → Common (list-of f) (five-as-one f)
      of-five (five a b c e o) v = (λ s → let t , p₅ = out _ _ v s ; r , p₄ = out _ _ v t ; q , p₃ = out _ _ v r ; p₁ , p₂ = out _ _ v q in p₁ , p₂ , p₃ , p₄ , p₅ , tt)
        , λ (p₁ , p₂ , p₃ , p₄ , p₅ , _) → into _ _ v (into _ _ v (into _ _ v (into _ _ v p₁ p₂) p₃) p₄) p₅

      with-one : (ps : List (Var n)) (p : X) (b : Var n) → Common ps p → Common (b ∷ ps) (meet p (at xs b))
      with-one ps p b h v = (λ s → let x , y = out p (at xs b) v s in y , fst (h v) x) , λ (y , x) → into p (at xs b) v (snd (h v) x) y

      with-these : (ps bs : List (Var n)) (p : X) → Common ps p → (xs′ : List X) → xs′ ≡ those-of (at xs) bs → Common (bs ++ ps) (with-all p xs′)
      with-these ps []       p h _ refl = h
      with-these ps (b ∷ bs) p h _ refl = with-one (bs ++ ps) (with-all p (those-of (at xs) bs)) b (with-these ps bs p h _ refl)

    module _ (t : Ledger n) (s : Sound xs t) (st : Answers n) (s₄ : Sound₄ xs st) where
      private
        triple-below : (a b c : Var n) → certain N t a b c ≤ asked (triple a b c)
        triple-below = certain-right xs t (fst s)

        found-below : (w : Nat) (o : Order n) → asked (triple (fst o) (fst (snd o)) (snd (snd o))) ≡ w → found t o ≤ w
        found-below w (a , b , c) e = subst (found t (a , b , c) ≤_) e (≤-trans (found t (a , b , c)) (certain N t a b c) (asked (triple a b c)) (larger-left (found t (a , b , c)) (larger (squeezed N t a b c) (larger (squeezed N t b a c) (squeezed N t a c b)))) (triple-below a b c))

        known-below : (q : Question n) → known N t q ≤ asked q
        known-below (pair a b)     = fst (fst s a b)
        known-below (triple a b c) = larger-below (certain N t a b c) (most-found t (a , b , c) (other-orders a b c)) W (triple-below a b c) (each-below (a , b , c) (other-orders a b c) (refl
          , turned a c b (λ v → (λ (x , z , y , e) → x , y , z , e) , λ (x , y , z , e) → x , z , y , e)
          , turned b a c (λ v → (λ (y , x , z , e) → x , y , z , e) , λ (x , y , z , e) → y , x , z , e)
          , turned b c a (λ v → (λ (y , z , x , e) → x , y , z , e) , λ (x , y , z , e) → y , z , x , e)
          , turned c a b (λ v → (λ (z , x , y , e) → x , y , z , e) , λ (x , y , z , e) → z , x , y , e)
          , turned c b a (λ v → (λ (z , y , x , e) → x , y , z , e) , λ (x , y , z , e) → z , y , x , e) , tt))
          where
          W = asked (triple a b c)
          turned : (e f g : Var n) → ((v : A) → let S = λ a → Shows (at xs a) v in All-in S (e ∷ f ∷ g ∷ []) ⇔ All-in S (a ∷ b ∷ c ∷ [])) → asked (triple e f g) ≡ W
          turned e f g = as-many (e ∷ f ∷ g ∷ []) (a ∷ b ∷ c ∷ []) _ _ (of-three e f g) (of-three a b c)
          of : Order n → Nat
          of (a , b , c) = asked (triple a b c)
          each-below : (o : Order n) (os : List (Order n)) → All-in (λ o → of o ≡ W) (o ∷ os) → most-found t o os ≤ W
          each-below o []        (e , _)  = found-below W o e
          each-below o (o′ ∷ os) (e , es) = larger-below (found t o) (most-found t o′ os) W (found-below W o e) (each-below o′ os es)

        any-order-right : (ps : List (Var n)) (x : X) → Common ps x → (st : Answers n) → Sound₄ xs st → in-any-order st ps ≤ number x
        any-order-right ps x h []             _        = tt
        any-order-right ps x h ((f@(four _ _ _ _) , w) ∷ st) (e , es) = chosen (_≤ number x) (all-of ps (members-of f) also all-of (members-of f) ps)
          (λ y → let p , q = yes-both (all-of ps (members-of f)) _ y in reflexive (trans e (as-many (members-of f) ps _ x (of-these f) h λ v → all-from ps (members-of f) p , all-from (members-of f) ps q)))
          (λ _ → any-order-right ps x h st es)

      at-least-right : (ps : List (Var n)) (x : X) → Common ps x → at-least-of N t st ps ≤ number x
      at-least-right []                        x h = tt
      at-least-right (_ ∷ [])                  x h = tt
      at-least-right (a ∷ b ∷ [])              x h = subst (known N t (pair a b) ≤_) (as-many (a ∷ b ∷ []) (a ∷ b ∷ []) _ x (of-two a b) h λ v → (λ s → s) , λ s → s) (known-below (pair a b))
      at-least-right (a ∷ b ∷ c ∷ [])          x h = subst (known N t (triple a b c) ≤_) (as-many (a ∷ b ∷ c ∷ []) (a ∷ b ∷ c ∷ []) _ x (of-three a b c) h λ v → (λ s → s) , λ s → s) (known-below (triple a b c))
      at-least-right ps@(_ ∷ _ ∷ _ ∷ _ ∷ [])  x h = any-order-right ps x h st s₄
      at-least-right (_ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _)   x h = tt

      -- These members with an upper number, as one
      at-most-right : (ps : List (Var n)) (p : Nat) → at-most-of N t st ps ≡ just p → Σ X λ x → Common ps x × (number x ≤ p)
      at-most-right []                    p ()
      at-most-right (a ∷ [])              p e = at xs a , of-one a , reflexive (trans (sym (at-each number xs a)) (just-is e))
      at-most-right (a ∷ b ∷ [])          p e = meet (at xs a) (at xs b) , of-two a b , subst (asked (pair a b) ≤_) (just-is e) (fst (snd (fst s a b)))
      at-most-right (a ∷ b ∷ c ∷ [])      p = by (unasked N t (triple a b c)) refl
        where
        by : (u : Bool) → unasked N t (triple a b c) ≡ u → choose u nothing (just (known N t (triple a b c))) ≡ just p → Σ X λ x → Common (a ∷ b ∷ c ∷ []) x × (number x ≤ p)
        by true  _ ()
        by false u e = _ , of-three a b c , reflexive (trans (sym (known-right xs t (triple a b c) s u)) (just-is e))
      at-most-right (_ ∷ _ ∷ _ ∷ _ ∷ _) p ()

      ------------------------------------------------------------------
      -- 5. The search

      private
        Below : (r : Var n → Nat) → List (Entry n) → Set
        Below r = All-in λ (v , b) → v ≤ r b

        kept-below : {P : B → Set} (m : Nat) (es : List B) → All-in P es → All-in P (keep m es)
        kept-below zero    es       h        = tt
        kept-below (suc m) []       h        = tt
        kept-below (suc m) (e ∷ es) (p , ps) = p , kept-below m es ps

        put-below : (r : Var n → Nat) (m : Nat) (e : Entry n) (es : List (Entry n)) → fst e ≤ r (snd e) → Below r es → Below r (put m e es)
        put-below r zero    e       _              p h        = tt
        put-below r (suc m) e       []             p h        = p , tt
        put-below r (suc m) (v , b) ((w , c) ∷ es) p (q , qs) = by (w < v)
          where
          by : (d : Bool) → Below r (placed m (v , b) (w , c) es d)
          by true  = p , kept-below m _ (q , qs)
          by false = q , put-below r m (v , b) es p qs

        largest-below : (r r′ : Var n → Nat) → ((b : Var n) → r b ≤ r′ b) → (m : Nat) (bs : List (Var n)) → Below r′ (largest-of m r bs)
        largest-below r r′ h m []       = tt
        largest-below r r′ h m (b ∷ bs) = put-below r′ m (r b , b) (largest-of m r bs) (h b) (largest-below r r′ h m bs)

        values-below : (p : X) (es : List (Entry n)) → Below (λ b → number (meet p (at xs b))) es → all-values es ≤ all-met p (those-of (at xs) (their-names es))
        values-below p []             h        = tt
        values-below p ((v , b) ∷ es) (q , qs) = +-mono v (number (meet p (at xs b))) (all-values es) (all-met p (those-of (at xs) (their-names es))) q (values-below p es qs)

        parts-below : (p q : Nat) → p ≤ q → (es : List (Entry n)) → all-but-one p (those-of (at xs) (their-names es)) ≤ all-but-one q es
        parts-below p q h []           = tt
        parts-below p q h (_ ∷ [])     = tt
        parts-below p q h (_ ∷ e ∷ es) = +-mono p q (all-but-one p (those-of (at xs) (their-names (e ∷ es)))) (all-but-one q (e ∷ es)) h (parts-below p q h (e ∷ es))

      Right-one : Named n → Set
      Right-one f = (shares f ≤ number (five-as-one (five-members f))) × Differ (list-of (five-members f))

      private
        judged-right : (ps : List (Var n)) (p : Nat) (x : X) → Common ps x → number x ≤ p → (es : List (Entry n)) → Below (λ b → number (meet x (at xs b))) es →
                       (f : Named n) → judged-by N t st ps p es ≡ just f → Right-one f
        judged-right ps p x h l es b f e =
            subst (_≤ number (five-as-one (five-members f))) (sym k) (subst (all-values es - all-but-one p es ≤_) same
              (difference-least (all-values es) (all-but-one p es) (number (with-all x ys))
                (≤-trans (all-values es) (all-met x ys) (all-but-one p es + number (with-all x ys)) (values-below x es b)
                  (≤-trans (all-met x ys) (all-but-one (number x) ys + number (with-all x ys)) (all-but-one p es + number (with-all x ys)) (anchor x ys)
                    (+-mono (all-but-one (number x) ys) (all-but-one p es) (number (with-all x ys)) (number (with-all x ys)) (parts-below (number x) p l es) (≤-refl (number (with-all x ys))))))))
          , subst Differ q (differ _ u)
          where
          ys = those-of (at xs) (their-names es)
          is = as-five-is (their-names es ++ ps) (all-values es - all-but-one p es) f e
          q  = fst is
          k  = fst (snd is)
          u  = snd (snd is)
          same : number (with-all x ys) ≡ number (five-as-one (five-members f))
          same = as-many (their-names es ++ ps) (list-of (five-members f)) _ _ (with-these ps (their-names es) x h ys refl) (of-five (five-members f))
            λ v → subst (All-in _) q , subst (All-in _) (sym q)

      anchor-right : (ps : List (Var n)) (m : Nat) (os : List (Var n)) (f : Named n) → with-anchor N t st ps m os ≡ just f → Right-one f
      anchor-right ps m os f = by (at-most-of N t st ps) refl
        where
        by : (a : Maybe Nat) → at-most-of N t st ps ≡ a → tried N t st ps m os a ≡ just f → Right-one f
        by nothing           _ ()
        by (just zero)       _ ()
        by (just p@(suc _)) e = let x , h , l = at-most-right ps p e in
          judged-right ps p x h l _ (largest-below _ _ (λ b → at-least-right (b ∷ ps) (meet x (at xs b)) (with-one ps x b h)) m os) f

      scan-right : (x : Extent) (m : Nat) (ss : List (Split n)) (f : Named n) → scan N t st x m ss ≡ just f → Right-one f
      scan-right x m []               f ()
      scan-right x m ((ps , os) ∷ ss) f = by x (with-anchor N t st ps m os) refl
        where
        by : (y : Extent) (a : Maybe (Named n)) → with-anchor N t st ps m os ≡ a → went-on N t st x m ss y a ≡ just f → Right-one f
        by first-one nothing  _ = scan-right x m ss f
        by widest    nothing  _ = scan-right x m ss f
        by first-one (just g) e h = subst Right-one (just-is h) (anchor-right ps m os g e)
        by widest    (just g) e h = subst Right-one (just-is h) (on (scan N t st x m ss) refl)
          where
          on : (a : Maybe (Named n)) → scan N t st x m ss ≡ a → Right-one (wider g a)
          on nothing  _ = anchor-right ps m os g e
          on (just i) q = chosen Right-one (one-less g < one-less i) (λ _ → scan-right x m ss i q) (λ _ → anchor-right ps m os g e)

      search-right : (x : Extent) (rs : List Nat) (f : Named n) → search N t st x rs ≡ just f → Right-one f
      search-right x []       f ()
      search-right x (r ∷ rs) f = by (scan N t st x (5 - r) ss) refl
        where
        ss = choices r (names (everyone n)) []
        by : (a : Maybe (Named n)) → scan N t st x (5 - r) ss ≡ a → next-size N t st x rs a ≡ just f → Right-one f
        by nothing  _ = search-right x rs f
        by (just g) e h = subst Right-one (just-is h) (scan-right x (5 - r) ss g e)

------------------------------------------------------------------------
-- 6. What isn't known proves nothing.

-- With a 0 among the numbers of the others, and none above the anchor's, the sum isn't too large.
module _ (p : Nat) where
  private
    Fit : List (Entry n) → Set
    Fit = All-in λ (v , _) → v ≤ p

    Without : List (Entry n) → Set
    Without []             = ⊥
    Without ((v , _) ∷ es) = (v ≡ 0) ⊎ Without es

    one-each : (es : List (Entry n)) → Fit es → all-values es ≤ p + all-but-one p es
    one-each []                              _        = tt
    one-each ((v , _) ∷ [])                  (h , _)  = +-mono v p 0 0 h tt
    one-each ((v , _) ∷ es@((_ , _) ∷ _)) (h , hs) = +-mono v p (all-values es) (p + all-but-one p es) h (one-each es hs)

  not-too-large : (es : List (Entry n)) → Fit es → Without es → all-values es ≤ all-but-one p es
  not-too-large []                              _        ()
  not-too-large ((_ , _) ∷ [])                  _        (inl refl) = tt
  not-too-large ((_ , _) ∷ [])                  _        (inr ())
  not-too-large ((_ , _) ∷ es@((_ , _) ∷ _)) (_ , hs) (inl refl) = one-each es hs
  not-too-large ((v , _) ∷ es@((_ , _) ∷ _)) (h , hs) (inr w)    = +-mono v p (all-values es) (all-but-one p es) h (not-too-large es hs w)

  nothing-unknown : (ns : Family Nat n) (t : Ledger n) (st : Answers n) (ps : List (Var n)) (es : List (Entry n)) → Fit es → Without es → judged-by ns t st ps p es ≡ nothing
  nothing-unknown ns t st ps es h w = none (all-values es - all-but-one p es) (their-names es ++ ps)
    (difference-least (all-values es) (all-but-one p es) 0 (subst (all-values es ≤_) (sym (+-zero (all-but-one p es))) (not-too-large es h w)))
    where
    none : (k : Nat) (qs : List (Var n)) → k ≤ 0 → as-five qs k ≡ nothing
    none (suc _) _                             ()
    none zero    []                            _ = refl
    none zero    (_ ∷ [])                      _ = refl
    none zero    (_ ∷ _ ∷ [])                  _ = refl
    none zero    (_ ∷ _ ∷ _ ∷ [])              _ = refl
    none zero    (_ ∷ _ ∷ _ ∷ _ ∷ [])          _ = refl
    none zero    (_ ∷ _ ∷ _ ∷ _ ∷ _ ∷ [])      _ = refl
    none zero    (_ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _) _ = refl

------------------------------------------------------------------------
-- 7. For blocks, and CA36R's turn with a look before the fours

module Of (j : Nat) = General (val-discrete j) Shows (λ a → shown a , shown-lists a) joint joint-exact tuples tuples-right

module _ {j n : Nat} (how : List (Four n) → Plan n) (as : Family (Block j) n) (sizes : List Nat) where
  private
    N = each tuples as
  open Stops how as N sizes
  open CA36R.Turns how as N using (turn ; turns)

  -- It is one of CA36R's turns, with a smaller budget for fours if five are found. So all that CA36R proves for turns holds here.
  as-a-turn : (b b₄ : Nat) (s : CA36R.State n) → fst (turn-unless (b , b₄) s) ≡ turn (b , left-for b₄ (snd (turn-unless (b , b₄) s))) s
  as-a-turn b b₄ s = refl

  module _ (us : List (Val j)) (U : Lists (D.Some as) us) where

    five-is-right : (b b₄ : Nat) (s : CA36R.State n) → Good how as us U s → (f : Named n) → snd (turn-unless (b , b₄) s) ≡ just f →
                    (shares f ≤ tuples (Of.five-as-one j as (five-members f))) × Differ (list-of (five-members f))
    five-is-right b b₄ s h f e = by (CA36R.stand s′) e
      where
      s′ = turns ((b , 0) ∷ []) s
      h′ = turns-good how as us U ((b , 0) ∷ []) s h
      t  = CA36R.ledger s′
      st = CA36R.answers s′
      by : (r : CA36R.Stand n) → look-first r t st ≡ just f → (shares f ≤ tuples (Of.five-as-one j as (five-members f))) × Differ (list-of (five-members f))
      by CA36R.settled      ()
      by (CA36R.too-many _) ()
      by (CA36R.lacks _ _)  ()
      by (CA36R.lacks₄ _ _) q = Of.search-right j as t (Good.sound h′) st (Good.sound₄ h′) first-one sizes f q
