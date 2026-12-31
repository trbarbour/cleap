{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36B: when do decisions force "x is u and y is v"? `forced` looks at the two lifted numbers alone.
-- It says yes exactly if every way that agrees with the decisions makes them u and v.
module CA36B.Forced where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import Kics.Types using (Natᴸ; zeroᴸ; sucᴸ; choiceᴺ; failᴺ)
open import CA15E.Assignments
open import CA18B.Numbers using (Worth; WorthC)

-- Is the number this one on every way that has a value? `nothing` is a number that no value is.
Wish : Set
Wish = Maybe Nat

below : Wish → Wish
below nothing        = nothing
below (just zero)    = nothing
below (just (suc n)) = just n

is-zero : Wish → Bool
is-zero (just zero) = true
is-zero _           = false

all-are  : Decisions → Natᴸ → Wish → Bool
all-areC : Maybe Bool → Decisions → ID → Natᴸ → Natᴸ → Wish → Bool
all-are δ zeroᴸ           n = is-zero n
all-are δ (sucᴸ a)        n = all-are δ a (below n)
all-are δ (choiceᴺ i l r) n = all-areC (decided i δ) δ i l r n
all-are δ failᴺ           n = true
all-areC (just false) δ i l r n = all-are δ l n
all-areC (just true)  δ i l r n = all-are δ r n
all-areC nothing      δ i l r n = all-are ((i , false) ∷ δ) l n && all-are ((i , true) ∷ δ) r n

forced : Natᴸ → Natᴸ → Nat → Nat → Decisions → Bool
forced X Y u v δ = all-are δ X (just u) && all-are δ Y (just v)

------------------------------------------------------------------------
-- Exactly

both-yes : (a b : Bool) → (a && b) ≡ true → (a ≡ true) × (b ≡ true)
both-yes true b e = refl , e
both-yes false b ()

private
  some-no : (a b : Bool) → (a && b) ≡ false → (a ≡ false) ⊎ (b ≡ false)
  some-no true  b e = inr e
  some-no false b e = inl refl

  branch : (e : Assignment) (i : ID) (l r : Natᴸ) (b : Bool) (v : Nat) → e i ≡ b → Worth e (choiceᴺ i l r) v → WorthC b e l r v
  branch e i l r b v p w = subst′ p w
    where
    subst′ : {a b : Bool} → a ≡ b → WorthC a e l r v → WorthC b e l r v
    subst′ refl w = w

  unbranch : (e : Assignment) (i : ID) (l r : Natᴸ) (b : Bool) (v : Nat) → e i ≡ b → WorthC b e l r v → Worth e (choiceᴺ i l r) v
  unbranch e i l r b v p w = back p w
    where
    back : {a b : Bool} → a ≡ b → WorthC b e l r v → WorthC a e l r v
    back refl w = w

Meets : Wish → Nat → Set
Meets nothing  v = ⊥
Meets (just n) v = v ≡ n

private
  up : (n : Wish) (v : Nat) → Meets (below n) v → Meets n (suc v)
  up (just (suc n)) v m = cong suc m
  up (just zero)    v ()
  up nothing        v ()

  down : (n : Wish) (v : Nat) → Meets n (suc v) → Meets (below n) v
  down (just (suc n)) v m = cong less m
    where
    less : Nat → Nat
    less zero    = zero
    less (suc n) = n
  down (just zero)    v ()
  down nothing        v ()

all-are-right  : (δ : Decisions) (a : Natᴸ) (n : Wish) → all-are δ a n ≡ true → (e : Assignment) → Agrees δ e → (v : Nat) → Worth e a v → Meets n v
all-are-rightC : (c : Maybe Bool) (δ : Decisions) (i : ID) (l r : Natᴸ) (n : Wish) → decided i δ ≡ c → all-areC c δ i l r n ≡ true
               → (e : Assignment) → Agrees δ e → (v : Nat) → Worth e (choiceᴺ i l r) v → Meets n v
all-are-right δ zeroᴸ           (just zero)    h e a v w = sym w
all-are-right δ zeroᴸ           (just (suc _)) () e a v w
all-are-right δ zeroᴸ           nothing        () e a v w
all-are-right δ (sucᴸ x)        n h e a zero    w = ⊥-elim w
all-are-right δ (sucᴸ x)        n h e a (suc v) w = up n v (all-are-right δ x (below n) h e a v w)
all-are-right δ (choiceᴺ i l r) n       h e a v       w = all-are-rightC (decided i δ) δ i l r n refl h e a v w
all-are-right δ failᴺ           n       h e a v       w = ⊥-elim w
all-are-rightC (just false) δ i l r n o h e a v w = all-are-right δ l n h e a v (branch e i l r false v (a i false o) w)
all-are-rightC (just true)  δ i l r n o h e a v w = all-are-right δ r n h e a v (branch e i l r true  v (a i true o) w)
all-are-rightC nothing      δ i l r n o h e a v w = by (e i) refl
  where
  hs = both-yes (all-are ((i , false) ∷ δ) l n) _ h
  by : (b : Bool) → e i ≡ b → Meets n v
  by false p = all-are-right _ l n (fst hs) e (subst-agrees p) v (branch e i l r false v p w)
    where
    subst-agrees : {b : Bool} → e i ≡ b → Agrees ((i , b) ∷ δ) e
    subst-agrees refl = agrees-more i δ e a
  by true  p = all-are-right _ r n (snd hs) e (subst-agrees p) v (branch e i l r true v p w)
    where
    subst-agrees : {b : Bool} → e i ≡ b → Agrees ((i , b) ∷ δ) e
    subst-agrees refl = agrees-more i δ e a

-- A way on which the number is something else
Other : Decisions → Natᴸ → Wish → Set
Other δ a n = Σ Assignment λ e → Agrees δ e × Σ Nat λ v → Worth e a v × (Meets n v → ⊥)

all-are-wrong  : (δ : Decisions) (a : Natᴸ) (n : Wish) → all-are δ a n ≡ false → Other δ a n
all-are-wrongC : (c : Maybe Bool) (δ : Decisions) (i : ID) (l r : Natᴸ) (n : Wish) → decided i δ ≡ c → all-areC c δ i l r n ≡ false → Other δ (choiceᴺ i l r) n
all-are-wrong δ zeroᴸ           (just zero)    ()
all-are-wrong δ zeroᴸ           (just (suc _)) h = fill δ , fill-agrees δ , 0 , refl , λ ()
all-are-wrong δ zeroᴸ           nothing        h = fill δ , fill-agrees δ , 0 , refl , λ ()
all-are-wrong δ (sucᴸ a)        n h = let e , g , v , w , d = all-are-wrong δ a (below n) h in e , g , suc v , w , λ m → d (down n v m)
all-are-wrong δ (choiceᴺ i l r) n       h = all-are-wrongC (decided i δ) δ i l r n refl h
all-are-wrong δ failᴺ           n       ()
all-are-wrongC (just false) δ i l r n o h = let e , g , v , w , d = all-are-wrong δ l n h in e , g , v , unbranch e i l r false v (g i false o) w , d
all-are-wrongC (just true)  δ i l r n o h = let e , g , v , w , d = all-are-wrong δ r n h in e , g , v , unbranch e i l r true v (g i true o) w , d
all-are-wrongC nothing      δ i l r n o h = by (some-no (all-are ((i , false) ∷ δ) l n) _ h)
  where
  by : _ → Other δ (choiceᴺ i l r) n
  by (inl q) = let e , g , v , w , d = all-are-wrong _ l n q in e , agrees-less i false δ e o g , v , unbranch e i l r false v (agrees-newest i false δ e g) w , d
  by (inr q) = let e , g , v , w , d = all-are-wrong _ r n q in e , agrees-less i true δ e o g , v , unbranch e i l r true v (agrees-newest i true δ e g) w , d

module _ (X Y : Natᴸ) (u v : Nat) (δ : Decisions) where

  -- Yes: on every way that agrees, x is u and y is v.
  forced-right : forced X Y u v δ ≡ true → (e : Assignment) → Agrees δ e → (x y : Nat) → Worth e X x → Worth e Y y → (x ≡ u) × (y ≡ v)
  forced-right h e a x y p q = let f , g = both-yes (all-are δ X (just u)) _ h in all-are-right δ X (just u) f e a x p , all-are-right δ Y (just v) g e a y q

  -- No: there is a way that agrees on which x isn't u, or one on which y isn't v.
  forced-wrong : forced X Y u v δ ≡ false → Other δ X (just u) ⊎ Other δ Y (just v)
  forced-wrong h = by (some-no (all-are δ X (just u)) _ h)
    where
    by : _ → Other δ X (just u) ⊎ Other δ Y (just v)
    by (inl p) = inl (all-are-wrong δ X (just u) p)
    by (inr p) = inr (all-are-wrong δ Y (just v) p)
