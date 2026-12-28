{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30G, the theorems. A row weighs the same by any signed names of its classes, if the pairs
-- are turned along. So does a tuple. A hidden class doesn't notice its sign, and a seen one does
-- unless its two weights are equal. No choice of names makes two classes depend on each other.
module CA30G.Exact where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Agda.Builtin.Nat using (_*_)
open import CA10C.Polynomials using (+-comm)
open import CA13H.Brute using (every)
open import CA13H.Language using (Var ; Val ; look ; Problem ; All ; _⇔_)
open import CA13H.Store using (Form ; Store ; In ; val ; xor ; not ; negated ; start ; start-all ; solve)
open import CA15D.Rows using (Row ; map)
open import CA18H.Lists using (total)
open import CA24K.Classes using (older ; mentions)
open import CA24K.Image using (nought)
open import CA27E.Exact using (in-store)
open import CA27E.Extend using (extension ; hidden)
open import CA29F.Controls using (if-equal ; no-pairs)
open import CA29F.Exact using (over-choices ; two-bits)
open import CA29F.Weights hiding (in-store)
open import CA30G.Represent

private
  times : {a b c d : Nat} → a ≡ b → c ≡ d → a * c ≡ b * d
  times refl refl = refl

  pair : {A B : Set} {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → _≡_ {A = A × B} (a , b) (a′ , b′)
  pair refl refl = refl

  xor-xor : (p q b : Bool) → xor (xor p q) b ≡ xor p (xor q b)
  xor-xor true  true  true  = refl
  xor-xor true  true  false = refl
  xor-xor true  false b     = refl
  xor-xor false q     b     = refl

------------------------------------------------------------------------
-- 1. In a row of the store each name has the bit of its class, with its sign.

bits : (w : Nat) (σ : Store w) → Val w → Val (free w σ)
bits zero    σ             θ       = tt
bits (suc w) (σ , just _)  (ω , b) = bits w σ ω
bits (suc w) (σ , nothing) (ω , b) = bits w σ ω , b

private
  val-negated : (k : Nat) (V : Val k) (p : Bool) (f : Form k) → val k V (negated p f) ≡ xor p (val k V f)
  val-negated k V p (q , nothing) = refl
  val-negated k V p (q , just c)  = xor-xor p q (look k V c)

  val-newer : (k : Nat) (V : Val k) (b : Bool) (f : Form k) → val (suc k) (V , b) (newer f) ≡ val k V f
  val-newer k V b (p , nothing) = refl
  val-newer k V b (p , just c)  = refl

named      : (w : Nat) (σ : Store w) (θ : Val w) → In w θ σ → (x : Var w) → look w θ x ≡ val (free w σ) (bits w σ θ) (class-of w σ x)
form-named : (w : Nat) (σ : Store w) (θ : Val w) → In w θ σ → (f : Form w) → val w θ f ≡ val (free w σ) (bits w σ θ) (in-class w σ f)
named (suc w) (σ , just h)  (ω , b) (i , e) (inl _) = trans e (form-named w σ ω i h)
named (suc w) (σ , just h)  (ω , b) (i , e) (inr x) = named w σ ω i x
named (suc w) (σ , nothing) (ω , b) (i , _) (inl _) = refl
named (suc w) (σ , nothing) (ω , b) (i , _) (inr x) = trans (named w σ ω i x) (sym (val-newer (free w σ) (bits w σ ω) b (class-of w σ x)))
form-named w σ θ i (p , nothing) = refl
form-named w σ θ i (p , just x)  = trans (cong (xor p) (named w σ θ i x)) (sym (val-negated (free w σ) (bits w σ θ) p (class-of w σ x)))

------------------------------------------------------------------------
-- 2. Turned pairs

turned-right : (s : Bool) (p : Pair) (b : Bool) → chosen (turn s p) b ≡ chosen p (xor s b)
turned-right true  p true  = refl
turned-right true  p false = refl
turned-right false p b     = refl

turn-turn : (s t : Bool) (p : Pair) → turn t (turn (xor s t) p) ≡ turn s p
turn-turn true  true  p = refl
turn-turn true  false p = refl
turn-turn false true  p = refl
turn-turn false false p = refl

-- The sum of a class doesn't notice its sign.
turned-sum : (s : Bool) (p : Pair) → both (turn s p) ≡ both p
turned-sum true  (p , q) = +-comm q p
turned-sum false p       = refl

-- A single bit does, unless the two weights are equal.
harmless : (p : Pair) → ((b : Bool) → chosen (turn true p) b ≡ chosen p b) ⇔ (fst p ≡ snd p)
harmless (p , q) = (λ h → h true) , λ { e true → e ; e false → sym e }

-- Turning by the signs between two choices, and then to the free names, is turning at once.
oriented-between : (n : Nat) (S S′ : Val n) (P : Pairs n) → oriented n S′ (oriented n (between n S S′) P) ≡ oriented n S P
oriented-between zero    S       S′        P       = refl
oriented-between (suc n) (S , s) (S′ , s′) (P , p) = pair (oriented-between n S S′ P) (turn-turn s s′ p)

------------------------------------------------------------------------
-- 3. ROWS

-- The product over the classes, by the bits of the free names
by-bits : (n : Nat) → Pairs n → Val n → Nat
by-bits zero    P       V       = 1
by-bits (suc n) (P , p) (V , b) = by-bits n P V * chosen p b

private
  row-by-bits : (w : Nat) (σ : Store w) (P : Pairs (free w σ)) (θ : Val w) → row-weight w σ (placed w σ P) θ ≡ by-bits (free w σ) P (bits w σ θ)
  row-by-bits zero    σ             P       θ       = refl
  row-by-bits (suc w) (σ , just _)  P       (ω , b) = row-by-bits w σ P ω
  row-by-bits (suc w) (σ , nothing) (P , p) (ω , b) = cong (_* chosen p b) (row-by-bits w σ P ω)

  -- The classes at some places
  pulled : (n k : Nat) → (Var n → Var k) → Val k → Val n
  pulled zero    k to V = tt
  pulled (suc n) k to V = pulled n k (λ i → to (inr i)) V , look k V (to (inl tt))

  pulled-older : (n k : Nat) (to : Var n → Var k) (V : Val k) (b : Bool) → pulled n (suc k) (λ i → inr (to i)) (V , b) ≡ pulled n k to V
  pulled-older zero    k to V b = refl
  pulled-older (suc n) k to V b = pair (pulled-older n k (λ i → to (inr i)) V b) refl

  pulled-all : (n : Nat) (V : Val n) → pulled n n (λ i → i) V ≡ V
  pulled-all zero    V       = refl
  pulled-all (suc n) (V , b) = pair (trans (pulled-older n n (λ i → i) V b) (pulled-all n V)) refl

  same-class-right : {k : Nat} (V : Val k) (c d : Var k) → same-class c d ≡ true → look k V c ≡ look k V d
  same-class-right {suc k} V       (inl _) (inl _) e = refl
  same-class-right {suc k} (V , b) (inr c) (inr d) e = same-class-right V c d e
  same-class-right {suc k} V       (inl _) (inr _) ()
  same-class-right {suc k} V       (inr _) (inl _) ()

  is-just : {A : Set} {a b : A} → _≡_ {A = Maybe A} (just a) (just b) → a ≡ b
  is-just {a = a} e = cong (λ { nothing → a ; (just x) → x }) e

  -- What a sign says: the signed name has the bit of its class, turned by it.
  sign-right : {k : Nat} (V : Val k) (c : Var k) (t : Bool) (f : Form k) (s : Bool) → sign-in c t f ≡ just s → xor t (val k V f) ≡ xor s (look k V c)
  sign-right V c t (q , nothing) s ()
  sign-right {k} V c t (q , just d)  s e = by (same-class c d) refl e
    where
    by : (m : Bool) → same-class c d ≡ m → kept-if m (xor t q) ≡ just s → xor t (xor q (look k V d)) ≡ xor s (look k V c)
    by true  g h = trans (sym (xor-xor t q (look k V d))) (trans (cong (λ u → xor u (look k V d)) (is-just h)) (cong (xor s) (sym (same-class-right V c d g))))
    by false g ()

  rows : (w k n : Nat) (to : Var n → Var k) (of : Var w → Form k) (R : Names w n) (P : Pairs n) (S : Val n) (θ : Val w) (V : Val k) → ((x : Var w) → look w θ x ≡ val k V (of x))
       → signs w k n to of R ≡ just S → by-names w n R P θ ≡ by-bits n (oriented n S P) (pulled n k to V)
  rows w k zero    to of R             P       S       θ V h e = refl
  rows w k (suc n) to of (R , (t , x)) (P , p) (S , s) θ V h e = by (signs w k n (λ i → to (inr i)) of R) refl (sign-in (to (inl tt)) t (of x)) refl e
    where
    by : (m : Maybe (Val n)) → signs w k n (λ i → to (inr i)) of R ≡ m → (u : Maybe Bool) → sign-in (to (inl tt)) t (of x) ≡ u → joined m u ≡ just (S , s)
       → by-names w (suc n) (R , (t , x)) (P , p) θ ≡ by-bits (suc n) (oriented (suc n) (S , s) (P , p)) (pulled (suc n) k to V)
    by (just S₀) a (just s₀) b g = times (rows w k n (λ i → to (inr i)) of R P S θ V h (trans a (cong just (cong fst (is-just g)))))
      (trans (cong (chosen p) (trans (cong (xor t) (h x)) (sign-right V (to (inl tt)) t (of x) s (trans b (cong just (cong snd (is-just g))))))) (sym (turned-right s p (look k V (to (inl tt))))))
    by (just _) a nothing b ()
    by nothing  a u       b ()

module _ (w : Nat) (σ : Store w) where

  private
    n = free w σ

  -- What a row weighs by the caller's names is CA29F's row weight, with the pairs turned to the free names.
  by-names-right : (R : Names w n) (P : Pairs n) (S : Val n) → signs-of w σ R ≡ just S → (θ : Val w) → In w θ σ → by-names w n R P θ ≡ row-weight w σ (placed w σ (oriented n S P)) θ
  by-names-right R P S e θ i = trans (rows w n n (λ c → c) (class-of w σ) R P S θ (bits w σ θ) (named w σ θ i) e)
    (trans (cong (by-bits n (oriented n S P)) (pulled-all n (bits w σ θ))) (sym (row-by-bits w σ (oriented n S P) θ)))

  -- OTHER SIGNED NAMES, with both alternatives carried over: each row weighs the same.
  invariant : (R R′ : Names w n) (S S′ : Val n) → signs-of w σ R ≡ just S → signs-of w σ R′ ≡ just S′ → (P : Pairs n) (θ : Val w) → In w θ σ
            → by-names w n R′ (oriented n (between n S S′) P) θ ≡ by-names w n R P θ
  invariant R R′ S S′ e e′ P θ i = trans (by-names-right R′ _ S′ e′ θ i) (trans (cong (λ Q → row-weight w σ (placed w σ Q) θ) (oriented-between n S S′ P)) (sym (by-names-right R P S e θ i)))

------------------------------------------------------------------------
-- 4. TUPLES

private
  total-cong : {A : Set} (f g : A → Nat) → ((x : A) → f x ≡ g x) → (xs : List A) → total f xs ≡ total g xs
  total-cong f g h []       = refl
  total-cong f g h (x ∷ xs) = plus (h x) (total-cong f g h xs)
    where
    plus : {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
    plus refl refl = refl

module _ (w j : Nat) (σ : Store w) (r : Row w j) where

  private
    n = free w σ

  -- The product is the sum of what the caller means, over all choices of the hidden bits. By CA27E those
  -- are the rows that show the tuple, if any row does.
  fibre-by-right : (R : Names w n) (P : Pairs n) (S : Val n) → signs-of w σ R ≡ just S → (v : Val j)
                 → fibre-by w j σ r R P v ≡ just (total (λ c → by-names w n R P (extension w j σ r v c)) (every (hidden w j σ r)))
  fibre-by-right R P S e v = trans (cong (with-signs w j σ r P v) e) (cong just (trans (sym (over-choices w j σ r _ v))
    (total-cong _ _ (λ c → sym (by-names-right w σ R P S e (extension w j σ r v c) (in-store w j σ r v c))) (every (hidden w j σ r)))))

  -- OTHER SIGNED NAMES: each tuple weighs the same.
  same-tuple : (R R′ : Names w n) (S S′ : Val n) → signs-of w σ R ≡ just S → signs-of w σ R′ ≡ just S′ → (P : Pairs n) (v : Val j)
             → fibre-by w j σ r R′ (oriented n (between n S S′) P) v ≡ fibre-by w j σ r R P v
  same-tuple R R′ S S′ e e′ P v = trans (cong (with-signs w j σ r _ v) e′) (trans (cong (λ Q → just (fibre w j σ r (placed w σ Q) v)) (oriented-between n S S′ P)) (sym (cong (with-signs w j σ r P v) e)))

------------------------------------------------------------------------
-- 5. HIDDEN CLASSES don't notice any sign, right or wrong. Nor does the weight of all rows.

hidden-either : (w j : Nat) (σ : Store w) (r : Row w j) (S : Val (free w σ)) (P : Pairs (free w σ)) → hidden-sum w j σ r (placed w σ (oriented (free w σ) S P)) ≡ hidden-sum w j σ r (placed w σ P)
hidden-either zero    j σ             r S       P       = refl
hidden-either (suc w) j (σ , just h)  r S       P       = hidden-either w j σ (older w j h r) S P
hidden-either (suc w) j (σ , nothing) r (S , s) (P , p) = by (mentions w j r)
  where
  rest = hidden-either w j σ (older w j nought r) S P
  by : (m : Bool) → if-hidden m (turn s p) (hidden-sum w j σ (older w j nought r) (placed w σ (oriented (free w σ) S P))) ≡ if-hidden m p (hidden-sum w j σ (older w j nought r) (placed w σ P))
  by true  = rest
  by false = times rest (turned-sum s p)

whole-either : (w : Nat) (σ : Store w) (S : Val (free w σ)) (P : Pairs (free w σ)) → whole w σ (placed w σ (oriented (free w σ) S P)) ≡ whole w σ (placed w σ P)
whole-either zero    σ             S       P       = refl
whole-either (suc w) (σ , just _)  S       P       = whole-either w σ S P
whole-either (suc w) (σ , nothing) (S , s) (P , p) = times (whole-either w σ S P) (turned-sum s p)

------------------------------------------------------------------------
-- 6. INDEPENDENCE stays a premise. "1 if the two names are equal, else 0" is no product by any signed names.

still-apart : (R : Names 2 2) (S : Val 2) → signs-of 2 (start 2) R ≡ just S → (P : Pairs 2) → ((x y : Bool) → by-names 2 2 R P (two-bits x y) ≡ if-equal x y) → ⊥
still-apart R S e P h = no-pairs (placed 2 (start 2) (oriented 2 S P)) λ x y → trans (sym (by-names-right 2 (start 2) R P S e (two-bits x y) (start-all 2 (two-bits x y)))) (h x y)

------------------------------------------------------------------------
-- 7. CA29F's own choice: the free name itself, not negated. So each store has one, and it turns nothing.

older-names : (w n : Nat) → Names w n → Names (suc w) n
older-names w zero    R             = tt
older-names w (suc n) (R , (t , x)) = older-names w n R , (t , inr x)

own : (w : Nat) (σ : Store w) → Names w (free w σ)
own zero    σ             = tt
own (suc w) (σ , just _)  = older-names w (free w σ) (own w σ)
own (suc w) (σ , nothing) = older-names w (free w σ) (own w σ) , (false , inl tt)

unturned : (n : Nat) → Val n
unturned zero    = tt
unturned (suc n) = unturned n , false

oriented-unturned : (n : Nat) (P : Pairs n) → oriented n (unturned n) P ≡ P
oriented-unturned zero    P       = refl
oriented-unturned (suc n) (P , p) = pair (oriented-unturned n P) refl

private
  signs-older : (w k n : Nat) (to : Var n → Var k) (of : Var (suc w) → Form k) (R : Names w n) → signs (suc w) k n to of (older-names w n R) ≡ signs w k n to (λ x → of (inr x)) R
  signs-older w k zero    to of R             = refl
  signs-older w k (suc n) to of (R , (t , x)) = cong (λ m → joined m (sign-in (to (inl tt)) t (of (inr x)))) (signs-older w k n (λ i → to (inr i)) of R)

  sign-newer : {k : Nat} (c : Var k) (t : Bool) (f : Form k) → sign-in {suc k} (inr c) t (newer f) ≡ sign-in c t f
  sign-newer c t (q , nothing) = refl
  sign-newer c t (q , just d)  = refl

  signs-newer : (w k n : Nat) (to : Var n → Var k) (of : Var w → Form k) (R : Names w n) → signs w (suc k) n (λ i → inr (to i)) (λ x → newer (of x)) R ≡ signs w k n to of R
  signs-newer w k zero    to of R             = refl
  signs-newer w k (suc n) to of (R , (t , x)) = trans (cong (λ m → joined m (sign-in (inr (to (inl tt))) t (newer (of x)))) (signs-newer w k n (λ i → to (inr i)) of R))
    (cong (joined (signs w k n (λ i → to (inr i)) of R)) (sign-newer (to (inl tt)) t (of x)))

own-signs : (w : Nat) (σ : Store w) → signs-of w σ (own w σ) ≡ just (unturned (free w σ))
own-signs zero    σ             = refl
own-signs (suc w) (σ , just h)  = trans (signs-older w (free w σ) (free w σ) (λ c → c) (class-of (suc w) (σ , just h)) (own w σ)) (own-signs w σ)
own-signs (suc w) (σ , nothing) = cong (λ m → joined m (just false)) (trans (signs-older w (suc (free w σ)) (free w σ) inr (class-of (suc w) (σ , nothing)) (own w σ))
  (trans (signs-newer w (free w σ) (free w σ) (λ c → c) (class-of w σ) (own w σ)) (own-signs w σ)))

-- With it a tuple weighs what CA29F says.
own-tuple : (w j : Nat) (σ : Store w) (r : Row w j) (P : Pairs (free w σ)) (v : Val j) → fibre-by w j σ r (own w σ) P v ≡ just (fibre w j σ r (placed w σ P) v)
own-tuple w j σ r P v = trans (cong (with-signs w j σ r P v) (own-signs w σ)) (cong (λ Q → just (fibre w j σ r (placed w σ Q) v)) (oriented-unturned (free w σ) P))
