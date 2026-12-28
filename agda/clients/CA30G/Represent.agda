{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30G, the part that runs. CA29F's pair for a free class is about the bit of the class's free
-- name, which the store has picked. Here the caller names any member of each class, with a sign, and
-- gives the two weights for that signed name. The store tells how the member stands to the free
-- name, and the pair is turned if they are opposite: its two alternatives change places. A name of
-- another class, or one that is decided, is refused. There is no proof here.
module CA30G.Represent where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import CA13H.Language using (Var ; Val ; look ; Problem)
open import CA13H.Store using (Form ; Store ; xor ; negated ; solve)
open import CA15D.Rows using (Row)
open import CA21J.Tuples using (Selection)
open import CA24K.Classes using (as-row)
open import CA29F.Weights using (Pair ; chosen ; Weights ; fibre)

------------------------------------------------------------------------
-- 1. The free classes of a store, the newest free name first, and the class of a name

free : (w : Nat) → Store w → Nat
free zero    σ             = zero
free (suc w) (σ , just _)  = free w σ
free (suc w) (σ , nothing) = suc (free w σ)

newer : {k : Nat} → Form k → Form (suc k)
newer (p , nothing) = p , nothing
newer (p , just c)  = p , just (inr c)

-- A bit for a name that is decided, or the class, negated if the name is the opposite of its free name
class-of : (w : Nat) (σ : Store w) → Var w → Form (free w σ)
in-class : (w : Nat) (σ : Store w) → Form w → Form (free w σ)
class-of (suc w) (σ , just h)  (inl _) = in-class w σ h
class-of (suc w) (σ , just h)  (inr x) = class-of w σ x
class-of (suc w) (σ , nothing) (inl _) = false , just (inl tt)
class-of (suc w) (σ , nothing) (inr x) = newer (class-of w σ x)
in-class w σ (p , nothing) = p , nothing
in-class w σ (p , just x)  = negated p (class-of w σ x)

------------------------------------------------------------------------
-- 2. A signed name and a pair for each class

-- `true`: the opposite of the name
Signed : Nat → Set
Signed w = Bool × Var w

value : (w : Nat) → Val w → Signed w → Bool
value w θ (t , x) = xor t (look w θ x)

Names : (w n : Nat) → Set
Names w zero    = ⊤
Names w (suc n) = Names w n × Signed w

Pairs : Nat → Set
Pairs zero    = ⊤
Pairs (suc n) = Pairs n × Pair

-- WHAT THE CALLER MEANS: a row weighs the product, over the classes, of the weight of the signed
-- name's bit. The classes are independent of each other by this form.
by-names : (w n : Nat) → Names w n → Pairs n → Val w → Nat
by-names w zero    R       P       θ = 1
by-names w (suc n) (R , r) (P , p) θ = by-names w n R P θ * chosen p (value w θ r)

------------------------------------------------------------------------
-- 3. The sign of each name, if each is of its own class

same-class : {k : Nat} → Var k → Var k → Bool
same-class {suc k} (inl _) (inl _) = true
same-class {suc k} (inr c) (inr d) = same-class c d
same-class {suc k} _       _       = false

kept-if : Bool → Bool → Maybe Bool
kept-if true  s = just s
kept-if false s = nothing

sign-in : {k : Nat} → Var k → Bool → Form k → Maybe Bool
sign-in c t (s , nothing) = nothing
sign-in c t (s , just d)  = kept-if (same-class c d) (xor t s)

joined : {n : Nat} → Maybe (Val n) → Maybe Bool → Maybe (Val (suc n))
joined (just S) (just s) = just (S , s)
joined _        _        = nothing

signs : (w k n : Nat) → (Var n → Var k) → (Var w → Form k) → Names w n → Maybe (Val n)
signs w k zero    to of R             = just tt
signs w k (suc n) to of (R , (t , x)) = joined (signs w k n (λ i → to (inr i)) of R) (sign-in (to (inl tt)) t (of x))

signs-of : (w : Nat) (σ : Store w) → Names w (free w σ) → Maybe (Val (free w σ))
signs-of w σ = signs w (free w σ) (free w σ) (λ c → c) (class-of w σ)

------------------------------------------------------------------------
-- 4. Turning a pair carries BOTH alternatives over: the weight for `true` is now for `false`.

turn : Bool → Pair → Pair
turn true  (p , q) = q , p
turn false (p , q) = p , q

oriented : (n : Nat) → Val n → Pairs n → Pairs n
oriented zero    S       P       = tt
oriented (suc n) (S , s) (P , p) = oriented n S P , turn s p

-- Pairs about the free names are CA29F's weights.
placed : (w : Nat) (σ : Store w) → Pairs (free w σ) → Weights w σ
placed zero    σ             P       = tt
placed (suc w) (σ , just _)  P       = placed w σ P
placed (suc w) (σ , nothing) (P , p) = placed w σ P , p

-- From one choice of signed names to another
between : (n : Nat) → Val n → Val n → Val n
between zero    S       S′        = tt
between (suc n) (S , s) (S′ , s′) = between n S S′ , xor s s′

------------------------------------------------------------------------
-- 5. The weight of a tuple, by CA29F's product. `nothing`: a name is not of its class.

with-signs : (w j : Nat) (σ : Store w) → Row w j → Pairs (free w σ) → Val j → Maybe (Val (free w σ)) → Maybe Nat
with-signs w j σ r P v nothing  = nothing
with-signs w j σ r P v (just S) = just (fibre w j σ r (placed w σ (oriented (free w σ) S P)) v)

fibre-by : (w j : Nat) (σ : Store w) → Row w j → Names w (free w σ) → Pairs (free w σ) → Val j → Maybe Nat
fibre-by w j σ r R P v = with-signs w j σ r P v (signs-of w σ R)
