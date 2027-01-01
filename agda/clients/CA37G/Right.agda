{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37G, the theorems, for any members that show things of one list, and any solve that says what two members have in common.
--
-- * Whatever has been solved, the number of the union is between the limits (`safe`).
-- * When the work is done, both limits are the number of the union (`exact`).
-- * Each subtraction is from a number that is at least as large (`one-member`), so nothing is cut off.
module CA37G.Right where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; smaller ; Means ; tested ; # ; _⊕_ ; arrange)
open import CA23F.Numbers using (plus ; +-zero ; +-suc ; +-comm ; +-assoc ; ≤-refl ; ≤-trans ; ≤-more ; ≤-plus ; ≤-same)
open import CA30R.Ledger using (larger)
open import CA37G.Turns using (need ; enough ; Finished)
open import CA37G.Walk

or and : Bool → Bool → Bool
or true  b = true
or false b = b
and true  b = b
and false b = false

both-true : (p q : Bool) → and p q ≡ true → (p ≡ true) × (q ≡ true)
both-true true  q e = refl , e
both-true false q ()

private
  ------------------------------------------------------------------------
  -- Numbers

  back : (a b : Nat) → b ≤ a → (a - b) + b ≡ a
  back a       zero    l = +-zero a
  back zero    (suc b) ()
  back (suc a) (suc b) l = trans (+-suc (a - b) b) (cong suc (back a b l))

  at-most-all : (a b : Nat) → (a - b) ≤ a
  at-most-all a       zero    = ≤-refl a
  at-most-all zero    (suc b) = tt
  at-most-all (suc a) (suc b) = ≤-trans (a - b) a (suc a) (at-most-all a b) (subst (a ≤_) (+-comm a 1) (≤-more a 1))

  less-off : (a b c : Nat) → b ≤ c → (a - c) ≤ (a - b)
  less-off a       zero    c       l = at-most-all a c
  less-off a       (suc b) zero    ()
  less-off zero    (suc b) (suc c) l = tt
  less-off (suc a) (suc b) (suc c) l = less-off a b c l

  cancel : (a b c : Nat) → a + c ≡ b + c → a ≡ b
  cancel a b zero    e = trans (sym (+-zero a)) (trans e (+-zero b))
  cancel a b (suc c) e = cancel a b c (down (trans (sym (+-suc a c)) (trans e (+-suc b c))))
    where
    down : {m n : Nat} → suc m ≡ suc n → m ≡ n
    down = cong λ { zero → zero ; (suc k) → k }

  up : (a : Nat) {b c : Nat} → b ≤ c → a + b ≤ a + c
  up a {b} {c} l = ≤-plus a a b c (≤-refl a) l

  up-left : {a b : Nat} (c : Nat) → a ≤ b → a + c ≤ b + c
  up-left {a} {b} c l = ≤-plus a b c c l (≤-refl c)

  then-less : {a b c : Nat} → a ≤ b → b ≤ c → a ≤ c
  then-less {a} {b} {c} = ≤-trans a b c

  more-left : (a b : Nat) → a ≤ b + a
  more-left a b = subst (a ≤_) (+-comm a b) (≤-more a b)

  chosen : {A : Set} (P : A → Set) (a b : Nat) {x y : A} → (a ≤ b → P x) → (suc b ≤ a → P y) → P (choose (a ≤ᵇ b) x y)
  chosen P a b {x} {y} f g = by (a ≤ᵇ b) (tested a b)
    where
    by : (c : Bool) → Means a b c → P (choose c x y)
    by true  m = f m
    by false m = g m

  larger-below : (a b u : Nat) → a ≤ u → b ≤ u → larger a b ≤ u
  larger-below a b u p q = chosen (_≤ u) a b (λ _ → q) (λ _ → p)

  one-less : (a : Nat) → a ≤ suc a
  one-less a = subst (a ≤_) (+-comm a 1) (≤-more a 1)

  larger-left : (a b : Nat) → a ≤ larger a b
  larger-left a b = chosen (a ≤_) a b (λ l → l) (λ _ → ≤-refl a)

  smaller-left : (a b : Nat) → smaller a b ≤ a
  smaller-left a b = chosen (_≤ a) a b (λ _ → ≤-refl a) (λ l → then-less {b} {suc b} {a} (one-less b) l)

  smaller-above : (a b u : Nat) → u ≤ a → u ≤ b → u ≤ smaller a b
  smaller-above a b u p q = chosen (u ≤_) a b (λ _ → p) (λ _ → q)

-- `χ x v`: the member x shows v. `all` is a list in which the things are counted.
module Counting {A X : Set} (all : List A) (χ : X → A → Bool) where

  private
    along : (p : A → Bool) → List A → Nat
    along p []       = 0
    along p (v ∷ vs) = choose (p v) 1 0 + along p vs

  count : (A → Bool) → Nat
  count p = along p all

  private
    one-each : (p q : Bool) → choose (or p q) 1 0 + choose (and q p) 1 0 ≡ choose p 1 0 + choose q 1 0
    one-each true  true  = refl
    one-each true  false = refl
    one-each false true  = refl
    one-each false false = refl

    fewer : (p q : Bool) → (p ≡ true → q ≡ true) → choose p 1 0 ≤ choose q 1 0
    fewer true  q h = subst (λ b → 1 ≤ choose b 1 0) (sym (h refl)) tt
    fewer false q h = tt

  count-same : (p q : A → Bool) → ((v : A) → p v ≡ q v) → count p ≡ count q
  count-same p q h = go all
    where
    go : (vs : List A) → along p vs ≡ along q vs
    go []       = refl
    go (v ∷ vs) = plus (cong (λ b → choose b 1 0) (h v)) (go vs)

  count-less : (p q : A → Bool) → ((v : A) → p v ≡ true → q v ≡ true) → count p ≤ count q
  count-less p q h = go all
    where
    go : (vs : List A) → along p vs ≤ along q vs
    go []       = tt
    go (v ∷ vs) = ≤-plus (choose (p v) 1 0) (choose (q v) 1 0) (along p vs) (along q vs) (fewer (p v) (q v) (h v)) (go vs)

  -- Union and intersection together are both together.
  count-both : (p q : A → Bool) → count (λ v → or (p v) (q v)) + count (λ v → and (q v) (p v)) ≡ count p + count q
  count-both p q = go all
    where
    turn-round : (a b c d : Nat) → (a + b) + (c + d) ≡ (a + c) + (b + d)
    turn-round a b c d = arrange (a ∷ b ∷ c ∷ d ∷ []) ((# 0 ⊕ # 1) ⊕ (# 2 ⊕ # 3)) ((# 0 ⊕ # 2) ⊕ (# 1 ⊕ # 3)) refl
    go : (vs : List A) → along (λ v → or (p v) (q v)) vs + along (λ v → and (q v) (p v)) vs ≡ along p vs + along q vs
    go []       = refl
    go (v ∷ vs) = trans (turn-round (choose (or (p v) (q v)) 1 0) _ (choose (and (q v) (p v)) 1 0) _)
      (trans (plus (one-each (p v) (q v)) (go vs)) (turn-round (choose (p v) 1 0) (choose (q v) 1 0) _ _))

  count-none : (p : A → Bool) → ((v : A) → p v ≡ false) → count p ≡ 0
  count-none p h = go all
    where
    go : (vs : List A) → along p vs ≡ 0
    go []       = refl
    go (v ∷ vs) = plus (cong (λ b → choose b 1 0) (h v)) (go vs)

-- What a solve has to say. `Good`: what is known of a member and its number
module _ {A X : Set} (all : List A) (χ : X → A → Bool) (meet : X → X → Maybe (X × Nat)) where
  open Walk meet
  open Counting all χ

  record Laws (Good : X × Nat → Set) : Set where
    field
      number  : (m : Member) → Good m → snd m ≡ count (χ (fst m))
      nothing-in-both : (a b : Member) → Good a → Good b → meet (fst a) (fst b) ≡ nothing → (v : A) → and (χ (fst b) v) (χ (fst a) v) ≡ false
      in-both : (a b c : Member) → Good a → Good b → meet (fst a) (fst b) ≡ just c → Good c × ((v : A) → χ (fst c) v ≡ and (χ (fst b) v) (χ (fst a) v))

  module Theorems {Good : X × Nat → Set} (laws : Laws Good) where
    open Laws laws

    Each : List Member → Set
    Each []       = ⊤
    Each (m ∷ ms) = Good m × Each ms

    any : List Member → A → Bool
    any []       v = false
    any (m ∷ ms) v = or (χ (fst m) v) (any ms v)

    union : List Member → Nat
    union ms = count (any ms)

    -- What the others show of a member
    within-it : Member → List Member → A → Bool
    within-it a ms v = and (any ms v) (χ (fst a) v)

    shared : Member → List Member → Nat
    shared a ms = count (within-it a ms)

    ------------------------------------------------------------------------
    -- 1. The identity of one member

    shared-inside : (a : Member) (ms : List Member) → Good a → shared a ms ≤ snd a
    shared-inside a ms g = subst (shared a ms ≤_) (sym (number a g)) (count-less (within-it a ms) (χ (fst a)) λ v e → snd (both-true (any ms v) _ e))

    -- The subtraction is a true one: `shared-inside`.
    one-member : (a : Member) (ms : List Member) → Good a → union (a ∷ ms) ≡ (snd a - shared a ms) + union ms
    one-member a ms g = cancel (union (a ∷ ms)) ((snd a - shared a ms) + union ms) (shared a ms)
      (trans (count-both (χ (fst a)) (any ms)) (trans (cong (_+ union ms) (sym (number a g))) (trans (cong (_+ union ms) (sym (back (snd a) (shared a ms) (shared-inside a ms g))))
        (arrange ((snd a - shared a ms) ∷ shared a ms ∷ union ms ∷ []) ((# 0 ⊕ # 1) ⊕ # 2) ((# 0 ⊕ # 2) ⊕ # 1) refl))))

    union-none : union [] ≡ 0
    union-none = count-none (any []) λ _ → refl

    ------------------------------------------------------------------------
    -- 2. What the work stands for

    Holds-open : Open → Nat → Set
    Holds-open (meeting s a m ms d rest) u = (Good a × (Each (m ∷ ms) × (Each d × Each rest))) × ((u ≡ s + union (a ∷ rest)) ×
                                             ((v : A) → within-it a rest v ≡ or (any d v) (within-it a (m ∷ ms) v)))
    Holds-open (within s a W rest)       u = (Good a × Each rest) × ((u ≡ s + union (a ∷ rest)) × Holds-open W (shared a rest))

    Holds : Work → Nat → Set
    Holds (done s)  u = s ≡ u
    Holds (still W) u = Holds-open W u

    next-holds : (s : Nat) (ms : List Member) (u : Nat) → Each ms → u ≡ s + union ms → Holds (next s ms) u
    next-holds s []           u g e = sym (trans e (trans (cong (s +_) union-none) (+-zero s)))
    next-holds s (a ∷ [])     u (g , _) e = sym (trans e (cong (s +_) (trans (count-same (any (a ∷ [])) (χ (fst a)) λ v → or-false (χ (fst a) v)) (sym (number a g)))))
      where
      or-false : (p : Bool) → or p false ≡ p
      or-false true  = refl
      or-false false = refl
    next-holds s (a ∷ m ∷ ms) u (g , gs) e = (g , (gs , (tt , gs))) , (e , λ v → refl)

    -- The first member's part is known.
    brings : (s : Nat) (a : Member) (rest : List Member) (u k : Nat) → Good a → Each rest → u ≡ s + union (a ∷ rest) → k ≡ shared a rest → Holds (next (s + (snd a - k)) rest) u
    brings s a rest u k g gs e refl = next-holds (s + (snd a - shared a rest)) rest u gs
      (trans e (trans (cong (s +_) (one-member a rest g)) (sym (+-assoc s (snd a - shared a rest) (union rest)))))

    wrap-holds : (s : Nat) (a : Member) (W : Work) (rest : List Member) (u : Nat) → Good a → Each rest → u ≡ s + union (a ∷ rest) → Holds W (shared a rest) → Holds (wrap s a W rest) u
    wrap-holds s a (done k)  rest u g gs e h = brings s a rest u k g gs e h
    wrap-holds s a (still W) rest u g gs e h = (g , gs) , (e , h)

    onward-holds : (s : Nat) (a : Member) (ms d rest : List Member) (u : Nat) → Good a → Each ms → Each d → Each rest → u ≡ s + union (a ∷ rest) →
                   ((v : A) → within-it a rest v ≡ or (any d v) (within-it a ms v)) → Holds (onward s a ms d rest) u
    onward-holds s a []       d rest u g _  gd gs e h = wrap-holds s a (next 0 d) rest u g gs e
      (next-holds 0 d (shared a rest) gd (count-same (within-it a rest) (any d) λ v → trans (h v) (or-false (any d v))))
      where
      or-false : (p : Bool) → or p false ≡ p
      or-false true  = refl
      or-false false = refl
    onward-holds s a (m ∷ ms) d rest u g gm gd gs e h = (g , (gm , (gd , gs))) , (e , h)

    left-over : Solved-one → Work
    left-over (solved-one _ W) = W

    private
      without : (d m r x : Bool) → and m x ≡ false → or d (and (or m r) x) ≡ or d (and r x)
      without d true  r true  ()
      without d true  true  false e = refl
      without d true  false false e = refl
      without d false r     x     e = refl

      with-it : (d m r x c : Bool) → c ≡ and m x → or d (and (or m r) x) ≡ or (or c d) (and r x)
      with-it true  true  r true  c refl = refl
      with-it true  true  r false c refl = refl
      with-it true  false r x     c refl = refl
      with-it false true  r true  c refl = refl
      with-it false true  true  false c refl = refl
      with-it false true  false false c refl = refl
      with-it false false r x     c refl = refl

    after-holds : (s : Nat) (a m : Member) (ms d rest : List Member) (u : Nat) (r : Maybe Member) → meet (fst a) (fst m) ≡ r →
                  Holds-open (meeting s a m ms d rest) u → Holds (left-over (after-meet s a ms d rest r)) u
    after-holds s a m ms d rest u nothing  i ((g , ((gm , gms) , (gd , gs))) , (e , h)) = onward-holds s a ms d rest u g gms gd gs e
      λ v → trans (h v) (without (any d v) (χ (fst m) v) (any ms v) (χ (fst a) v) (nothing-in-both a m g gm i v))
    after-holds s a m ms d rest u (just c) i ((g , ((gm , gms) , (gd , gs))) , (e , h)) = chosen (λ W → Holds W u) (snd a) (snd c) all-of-it λ _ →
        onward-holds s a ms (c ∷ d) rest u g gms (fst from , gd) gs e λ v → trans (h v) (with-it (any d v) (χ (fst m) v) (any ms v) (χ (fst a) v) (χ (fst c) v) (snd from v))
      where
      from = in-both a m c g gm i
      seen : (v : A) → χ (fst c) v ≡ true → within-it a rest v ≡ true
      seen v p = trans (h v) (trans (with-it (any d v) (χ (fst m) v) (any ms v) (χ (fst a) v) (χ (fst c) v) (snd from v)) (cong (λ b → or (or b (any d v)) (within-it a ms v)) p))
      -- The whole first member is in m.
      all-of-it : snd a ≤ snd c → Holds (next s rest) u
      all-of-it l = next-holds s rest u gs (trans e (cong (s +_) (trans (one-member a rest g) (cong (_+ union rest) (none-left (snd a) (shared a rest)
        (≤-trans (snd a) (snd c) (shared a rest) l (subst (_≤ shared a rest) (sym (number c (fst from))) (count-less (χ (fst c)) (within-it a rest) seen))))))))
        where
        none-left : (a b : Nat) → a ≤ b → (a - b) ≡ 0
        none-left zero    zero    l = refl
        none-left zero    (suc b) l = refl
        none-left (suc a) zero    ()
        none-left (suc a) (suc b) l = none-left a b l

    step-holds : (W : Open) (u : Nat) → Holds-open W u → Holds (left-over (step W)) u
    step-holds (meeting s a m ms d rest) u h = after-holds s a m ms d rest u (meet (fst a) (fst m)) refl h
    step-holds (within s a W rest)       u ((g , gs) , (e , h)) with step W | step-holds W (shared a rest) h
    ... | solved-one _ V | h′ = wrap-holds s a V rest u g gs e h′

    ------------------------------------------------------------------------
    -- 3. The limits of the work

    total-above : (ms : List Member) → Each ms → union ms ≤ total ms
    total-above []       g = ≤-same union-none
    total-above (m ∷ ms) (g , gs) = subst (_≤ snd m + total ms) (sym (one-member m ms g))
      (≤-plus (snd m - shared m ms) (snd m) (union ms) (total ms) (at-most-all (snd m) (shared m ms)) (total-above ms gs))

    private
      most-in : (ms : List Member) (p : A → Bool) → Each ms → ((v : A) → any ms v ≡ true → p v ≡ true) → most ms ≤ count p
      most-in []       p g h = tt
      most-in (m ∷ ms) p (g , gs) h = larger-below (snd m) (most ms) (count p)
        (subst (_≤ count p) (sym (number m g)) (count-less (χ (fst m)) p λ v e → h v (cong (λ b → or b (any ms v)) e)))
        (most-in ms p gs λ v e → h v (later (χ (fst m) v) e))
        where
        later : (q : Bool) {r : Bool} → r ≡ true → or q r ≡ true
        later true  e = refl
        later false e = e

      most-below : (ms : List Member) → Each ms → most ms ≤ union ms
      most-below ms g = most-in ms (any ms) g λ v e → e

      first-below : (a : Member) (rest : List Member) → Good a → snd a ≤ union (a ∷ rest)
      first-below a rest g = subst (_≤ union (a ∷ rest)) (sym (number a g)) (count-less (χ (fst a)) (any (a ∷ rest)) λ v e → cong (λ b → or b (any rest v)) e)

      rest-below : (a : Member) (rest : List Member) → Good a → Each rest → most rest ≤ union (a ∷ rest)
      rest-below a rest g gs = subst (most rest ≤_) (sym (one-member a rest g)) (≤-trans (most rest) (union rest) ((snd a - shared a rest) + union rest) (most-below rest gs) (more-left (union rest) (snd a - shared a rest)))

    limits-open : (W : Open) (u : Nat) → Holds-open W u → (low-of W ≤ u) × (u ≤ high-of W)
    limits-open (meeting s a m ms d rest) u ((g , (_ , (gd , gs))) , (refl , h)) =
        up s (larger-below (snd a) (most rest) (union (a ∷ rest)) (first-below a rest g) (rest-below a rest g gs))
      , up s (subst (_≤ (snd a - most d) + total rest) (sym (one-member a rest g)) (≤-plus (snd a - shared a rest) (snd a - most d) (union rest) (total rest)
          (less-off (snd a) (most d) (shared a rest) (most-in d (within-it a rest) gd λ v e → trans (h v) (cong (λ b → or b (within-it a (m ∷ ms) v)) e))) (total-above rest gs)))
    limits-open (within s a W rest) u ((g , gs) , (refl , h)) =
        up s (larger-below (larger (snd a) (most rest)) ((snd a - high-of W) + most rest) (union (a ∷ rest))
          (larger-below (snd a) (most rest) (union (a ∷ rest)) (first-below a rest g) (rest-below a rest g gs))
          (subst ((snd a - high-of W) + most rest ≤_) (sym (one-member a rest g)) (≤-plus (snd a - high-of W) (snd a - shared a rest) (most rest) (union rest)
            (less-off (snd a) (shared a rest) (high-of W) (snd inner)) (most-below rest gs))))
      , up s (subst (_≤ (snd a - low-of W) + total rest) (sym (one-member a rest g)) (≤-plus (snd a - shared a rest) (snd a - low-of W) (union rest) (total rest)
          (less-off (snd a) (low-of W) (shared a rest) (fst inner)) (total-above rest gs)))
      where inner = limits-open W (shared a rest) h

    limits : (W : Work) (u : Nat) → Holds W u → (lowest W ≤ u) × (u ≤ highest W)
    limits (done s)  u h = ≤-same h , ≤-same (sym h)
    limits (still W) u h = limits-open W u h

    ------------------------------------------------------------------------
    -- 4. Turns

    record Sound (u : Nat) (S : State) : Set where
      field
        holds : Holds (work S) u
        below : low S ≤ u
        above : u ≤ high S
    open Sound public

    private
      never : (a : Nat) → suc a ≤ a → ⊥
      never zero    ()
      never (suc a) l = never a l

      between : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
      between zero    zero    _ _ = refl
      between zero    (suc b) _ ()
      between (suc a) zero    () _
      between (suc a) (suc b) p q = cong suc (between a b p q)

      done-is : {s t : Nat} → done s ≡ done t → s ≡ t
      done-is {s} = cong λ { (done s) → s ; (still _) → s }

      not-done : {W : Open} {s : Nat} → still W ≡ done s → ⊥
      not-done e = subst (λ { (done _) → ⊥ ; (still _) → ⊤ }) e tt

    -- When the work is done, both limits are the number.
    Seen : Nat → State → Set
    Seen u S = (s : Nat) → work S ≡ done s → (low S ≡ u) × (high S ≡ u)

    look-sound : (W : Work) (u l h p e : Nat) → Holds W u → l ≤ u → u ≤ h → Sound u (look W l h p e) × Seen u (look W l h p e)
    look-sound W u l h p e w b a = record { holds = w ; below = larger-below l (lowest W) u b (fst (limits W u w)) ; above = smaller-above h (highest W) u a (snd (limits W u w)) }
                                 , seen W w
      where
      seen : (W : Work) → Holds W u → Seen u (look W l h p e)
      seen (still W) w s q = ⊥-elim (not-done q)
      seen (done .u) refl s q = chosen (_≡ u) l u (λ _ → refl) (λ m → ⊥-elim (never u (≤-trans (suc u) l u m b)))
                              , chosen (_≡ u) h u (λ m → between h u m a) (λ _ → refl)

    go-sound : (g : Nat) (W : Work) (u l h p e : Nat) → Holds W u → l ≤ u → u ≤ h → Sound u (go g W l h p e) × Seen u (go g W l h p e)
    go-sound zero    W         u l h p e w b a = look-sound W u l h p e w b a
    go-sound (suc g) (done s)  u l h p e w b a = look-sound (done s) u l h p e w b a
    go-sound (suc g) (still W) u l h p e w b a with step W | step-holds W u w
    ... | solved-one x V | w′ = go-sound g V u l h (suc p) (x + e) w′ b a

    safe : (g u : Nat) (S : State) → Sound u S × Seen u S → Sound u (turn g S) × Seen u (turn g S)
    safe g u S (h , k) = chosen (λ T → Sound u T × Seen u T) (high S) (low S) (λ _ → h , k) (λ _ → go-sound g (work S) u (low S) (high S) (paid S) (empty S) (holds h) (below h) (above h))

    begin-sound : (l h : Nat) (ms : List Member) → Each ms → l ≤ union ms → union ms ≤ h → Sound (union ms) (begin l h ms) × Seen (union ms) (begin l h ms)
    begin-sound l h ms g b a = look-sound (next 0 ms) (union ms) l h 0 0 (next-holds 0 ms (union ms) g refl) b a

    -- A turn with a budget for all that is left ends with the number, also where it needn't pay since the limits meet.
    exact : (g u : Nat) (S : State) → Sound u S × Seen u S → need meet (work S) ≤ g → (low (turn g S) ≡ u) × (high (turn g S) ≡ u)
    exact g u S (h , k) n = chosen (λ T → (low T ≡ u) × (high T ≡ u)) (high S) (low S)
        (λ m → between (low S) u (below h) (≤-trans u (high S) (low S) (above h) m) , between (high S) u (≤-trans (high S) (low S) u m (below h)) (above h))
        λ _ → ends (work T) refl (enough meet g (work S) (low S) (high S) (paid S) (empty S) n)
      where
      T = go g (work S) (low S) (high S) (paid S) (empty S)
      seen = snd (go-sound g (work S) u (low S) (high S) (paid S) (empty S) (holds h) (below h) (above h))
      ends : (W : Work) → work T ≡ W → Finished meet W → (low T ≡ u) × (high T ≡ u)
      ends (done s)  e f = seen s e
      ends (still W) e ()
