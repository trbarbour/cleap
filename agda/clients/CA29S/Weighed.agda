{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29S, `weighed`: `y` is computed from `x` and repeats its keys, and the sum is
-- `y + x`. CA27B refuses it for every bound. Here the path that always goes on is a witness
-- for all bounds and targets, and after any decisions once these are taken.
module CA29S.Weighed where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run)
open import Kics.Types
open import Kics.Examples using (upToᴸ; weighᴸ; _+ᴸ_)
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import CA15E.Assignments using (Assignment)
open import CA15E.Sound using (Each)
open import CA18B.Hints
open import CA18B.Syntax using (nil)
open import Link.Places using (Curried)
open import CA18B.Justified using (Known-key; known-first; known-second)
open import CA19F.Package using (Offer; Package; checked; ordinary; route; tree; route-for)
open import CA19F.Program using (Point; point; at-test; numeral?)
open import CA19F.Queries using (weighed-offer)
open import CA20F.Support using (support; read; read-at)
open import CA27B.Numbers using (Along; AlongC; numeral-keyless)
open import CA27B.Path using (Open)
open import CA28O.Chains using (numeral-after; upTo-after)
open import CA28O.Preset
open import CA28O.Way using (all-on)
open import CA29S.Meet
open import CA29S.Right
open import CA29S.Use

private variable
  Γ : Ctx

------------------------------------------------------------------------
-- 1. The keys of a list, and of the evidence

in-either : (js : List ID) {ls : List ID} {i : ID} → Known-key (js ++ ls) i → Known-key js i ⊎ Known-key ls i
in-either []       k           = inr k
in-either (_ ∷ js) (inl _ , p) = inl (inl tt , p)
in-either (_ ∷ js) {i = i} (inr x , p) = later (in-either js (x , p))
  where
  later : Known-key js i ⊎ _ → Known-key (_ ∷ js) i ⊎ _
  later (inl (x , p)) = inl (inr x , p)
  later (inr k)       = inr k

-- What holds for the keys of each number of a sum holds for all that the sum reads.
From : Set → ID → Envᴸ Γ → Item Γ → Set
From Q i γ unit   = ⊤
From Q i γ (at x) = Known-key (keysᴺ (valueᴸ x γ)) i → Q

read-from : {Q : Set} (i : ID) (γ : Envᴸ Γ) (us : List (Item Γ)) → Each (From Q i γ) us → Known-key (read γ us) i → Q
read-from i γ []          _       (() , _)
read-from i γ (unit ∷ us) (_ , h) k = read-from i γ us h k
read-from {Q = Q} i γ (at x ∷ us) (f , h) k = by (count γ x us) k
  where
  by : (c : Nat) → Known-key (read-at γ c (keysᴺ (valueᴸ x γ)) (read γ us)) i → Q
  by (suc _) k = read-from i γ us h k
  by zero    k = on (in-either (keysᴺ (valueᴸ x γ)) k)
    where
    on : _ ⊎ _ → Q
    on (inl k) = f k
    on (inr k) = read-from i γ us h k

-- CA27B's path meets all open keys of its number.
along-on : (δ : Decisions) (e : Assignment) (a : Natᴸ) → Along δ e a → (i : ID) → Known-key (keysᴺ a) i → Open δ i → On e a i
along-on δ e zeroᴸ           h i (() , _) n
along-on δ e (sucᴸ a)        h i k n = along-on δ e a h i k n
along-on δ e (choiceᴺ j l r) h i (inl _ , p) n = inl p
along-on δ e (choiceᴺ j l r) h i (inr x , p) n = inr (by (e j) h (in-either (keysᴺ l) (x , p)))
  where
  by : (b : Bool) → AlongC b δ e l r → Known-key (keysᴺ l) i ⊎ Known-key (keysᴺ r) i → OnC b e l r i
  by false (c , s) (inl k) = along-on δ e l c i k n
  by false (c , s) (inr k) = ⊥-elim (s i k n)
  by true  (c , s) (inl k) = ⊥-elim (s i k n)
  by true  (c , s) (inr k) = along-on δ e r c i k n

------------------------------------------------------------------------
-- 2. The two generated functions: decisions go inside, a path that meets a key of the
-- number they read meets it in the result, and the result has no new keys.

private
  pick-map : (f : Natᴸ → Natᴸ) (c : Maybe Bool) {l r x l′ r′ x′ : Natᴸ} → f l ≡ l′ → f r ≡ r′ → f x ≡ x′ → f (pick c l r x) ≡ pick c l′ r′ x′
  pick-map f (just false) p q s = p
  pick-map f (just true)  p q s = q
  pick-map f nothing      p q s = s

  choices : {i : ID} {l l′ r r′ : Natᴸ} → l ≡ l′ → r ≡ r′ → choiceᴺ i l r ≡ choiceᴺ i l′ r′
  choices refl refl = refl

-- A function that reads its number from the front, as the generator makes it
module Reads (F : Supply → Natᴸ → Natᴸ) (up : Natᴸ → Natᴸ) (down : Supply → Supply)
             (at-suc : (s : Supply) (a : Natᴸ) → F s (sucᴸ a) ≡ up (F (down s) a))
             (at-choice : (s : Supply) (i : ID) (l r : Natᴸ) → F s (choiceᴺ i l r) ≡ choiceᴺ i (F s l) (F s r))
             (at-fail : (s : Supply) → F s failᴺ ≡ failᴺ)
             (up-on : (e : Assignment) (a : Natᴸ) (i : ID) → On e a i → On e (up a) i)
             (up-keys : (a : Natᴸ) (i : ID) → Known-key (keysᴺ (up a)) i → Known-key (keysᴺ a) i) where

  meets : (e : Assignment) (s : Supply) (a : Natᴸ) (i : ID) → On e a i → On e (F s a) i
  meets e s (sucᴸ a)        i h = subst (λ a → On e a i) (sym (at-suc s a)) (up-on e _ i (meets e (down s) a i h))
  meets e s (choiceᴺ j l r) i h = subst (λ a → On e a i) (sym (at-choice s j l r)) (on h)
    where
    side : (b : Bool) → OnC b e l r i → OnC b e (F s l) (F s r) i
    side false h = meets e s l i h
    side true  h = meets e s r i h
    on : (j ≡ i) ⊎ OnC (e j) e l r i → (j ≡ i) ⊎ OnC (e j) e (F s l) (F s r) i
    on (inl p) = inl p
    on (inr h) = inr (side (e j) h)

  -- `K` are the keys of what comes behind the number.
  no-new : (K : ID → Set) → ((s : Supply) (i : ID) → Known-key (keysᴺ (F s zeroᴸ)) i → K i)
         → (s : Supply) (a : Natᴸ) (i : ID) → Known-key (keysᴺ (F s a)) i → Known-key (keysᴺ a) i ⊎ K i
  no-new K z s zeroᴸ           i k = inr (z s i k)
  no-new K z s failᴺ           i k = ⊥-elim (none (subst (λ a → Known-key (keysᴺ a) i) (at-fail s) k))
    where
    none : Known-key [] i → ⊥
    none (() , _)
  no-new K z s (sucᴸ a)        i k = no-new K z (down s) a i (up-keys _ i (subst (λ a → Known-key (keysᴺ a) i) (at-suc s a) k))
  no-new K z s (choiceᴺ j l r) i k = by (subst (λ a → Known-key (keysᴺ a) i) (at-choice s j l r) k)
    where
    first : Known-key (keysᴺ l) i ⊎ K i → Known-key (keysᴺ (choiceᴺ j l r)) i ⊎ K i
    first (inr q) = inr q
    first (inl k) = let x , p = known-first (keysᴺ l) (keysᴺ r) i k in inl (inr x , p)
    second : Known-key (keysᴺ r) i ⊎ K i → Known-key (keysᴺ (choiceᴺ j l r)) i ⊎ K i
    second (inr q) = inr q
    second (inl k) = let x , p = known-second (keysᴺ l) (keysᴺ r) i k in inl (inr x , p)
    on : Known-key (keysᴺ (F s l)) i ⊎ Known-key (keysᴺ (F s r)) i → Known-key (keysᴺ (choiceᴺ j l r)) i ⊎ K i
    on (inl k) = first (no-new K z s l i k)
    on (inr k) = second (no-new K z s r i k)
    by : Known-key (j ∷ (keysᴺ (F s l) ++ keysᴺ (F s r))) i → Known-key (keysᴺ (choiceᴺ j l r)) i ⊎ K i
    by (inl _ , p) = inl (inl tt , p)
    by (inr x , p) = on (in-either (keysᴺ (F s l)) (x , p))

module Weigh (a : Natᴸ) = Reads (λ s n → weighᴸ s a n) (λ b → sucᴸ (sucᴸ b)) left (λ _ _ → refl) (λ _ _ _ _ → refl) (λ _ → refl) (λ _ _ _ h → h) (λ _ _ k → k)
module Plus (b : Natᴸ) = Reads (λ s n → _+ᴸ_ s n b) sucᴸ left (λ _ _ → refl) (λ _ _ _ _ → refl) (λ _ → refl) (λ _ _ _ h → h) (λ _ _ k → k)

module _ (δ : Decisions) where

  weigh-after : (s : Supply) (a n : Natᴸ) → resolve δ (weighᴸ s a n) ≡ weighᴸ s (resolve δ a) (resolve δ n)
  weigh-after s a zeroᴸ           = refl
  weigh-after s a failᴺ           = refl
  weigh-after s a (sucᴸ n)        = cong (λ b → sucᴸ (sucᴸ b)) (weigh-after (left s) a n)
  weigh-after s a (choiceᴺ i l r) = sym (pick-map (weighᴸ s (resolve δ a)) (decided i δ) (sym (weigh-after s a l)) (sym (weigh-after s a r))
    (choices (sym (weigh-after s a l)) (sym (weigh-after s a r))))

  plus-after : (s : Supply) (n b : Natᴸ) → resolve δ (_+ᴸ_ s n b) ≡ _+ᴸ_ s (resolve δ n) (resolve δ b)
  plus-after s zeroᴸ           b = refl
  plus-after s failᴺ           b = refl
  plus-after s (sucᴸ n)        b = cong sucᴸ (plus-after (left s) n b)
  plus-after s (choiceᴺ i l r) b = sym (pick-map (λ n → _+ᴸ_ s n (resolve δ b)) (decided i δ) (sym (plus-after s l b)) (sym (plus-after s r b))
    (choices (sym (plus-after s l b)) (sym (plus-after s r b))))

------------------------------------------------------------------------
-- 3. `y` for ANY number `x`: it has the keys of `x`, and its path meets what the path of
-- `x` meets.

weight-of : Supply → Supply → Natᴸ → Natᴸ
weight-of s s′ x = weighᴸ s x (_+ᴸ_ s′ x (numᴸ 1))

weight-meets : (e : Assignment) (s s′ : Supply) (x : Natᴸ) (i : ID) → On e x i → On e (weight-of s s′ x) i
weight-meets e s s′ x i h = Weigh.meets x e s (_+ᴸ_ s′ x (numᴸ 1)) i (Plus.meets (numᴸ 1) e s′ x i h)

weight-keys : (s s′ : Supply) (x : Natᴸ) (i : ID) → Known-key (keysᴺ (weight-of s s′ x)) i → Known-key (keysᴺ x) i
weight-keys s s′ x i k = by (Weigh.no-new x (Known-key (keysᴺ x)) (λ _ _ k → k) s (_+ᴸ_ s′ x (numᴸ 1)) i k)
  where
  plus : Known-key (keysᴺ x) i ⊎ ⊥ → Known-key (keysᴺ x) i
  plus (inl k)  = k
  plus (inr ())
  by : Known-key (keysᴺ (_+ᴸ_ s′ x (numᴸ 1))) i ⊎ Known-key (keysᴺ x) i → Known-key (keysᴺ x) i
  by (inl k) = plus (Plus.no-new (numᴸ 1) (λ _ → ⊥) (λ _ i k → numeral-keyless 1 i k) s′ x i k)
  by (inr k) = k

-- So a sum that begins with `y` has a witness, if CA27B's path goes through `x` alone.
weight-first : (δ : Decisions) (e : Assignment) (s s′ : Supply) (x : Natᴸ) → Along δ e x → (i : ID) → Known-key (keysᴺ x) i → Open δ i → On e (weight-of s s′ x) i
weight-first δ e s s′ x h i k n = weight-meets e s s′ x i (along-on δ e x h i k n)

------------------------------------------------------------------------
-- 4. The query, for all arguments and after any decisions

weighed-args : Nat → Nat → Envᴸ (∅ ▸ nat ▸ nat)
weighed-args b t = (tt , numᴸ b) , numᴸ t

private
  -- The numbers at the test of an offer with a package
  its-point : {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} → Offer e f → Envᴸ Δ → Point
  its-point (checked p)  γ = at-test (Package.program p) [] γ
  its-point (ordinary _) γ = point nil [] tt failᴾ

module _ (δ : Decisions) (b t : Nat) where

  weighed-witness : Witness-route all-on (route-after δ (route weighed-offer [] (weighed-args b t)))
  weighed-witness = known (numeral? (numᴸ t))
    where
    -- The places of the generated calls
    sˣ = left (left [])
    sʸ = left (left (right []))
    sᶻ = left (left (right (right (left (right [])))))
    x = upToᴸ sˣ (numᴸ b)
    x′ = resolve δ x
    y-is : (s s′ : Supply) → resolve δ (weight-of s s′ x) ≡ weight-of s s′ x′
    y-is s s′ = trans (weigh-after δ s x (_+ᴸ_ s′ x (numᴸ 1)))
      (cong (weighᴸ s x′) (trans (plus-after δ s′ x (numᴸ 1)) (cong (_+ᴸ_ s′ x′) (numeral-after δ 1))))
    P = its-point weighed-offer (weighed-args b t)
    known : (n : Maybe Nat) → Witness-route all-on (route-after δ (route-for n P))
    known nothing  = tt
    known (just _) i k n = inl (subst (λ y → On all-on y i) (sym (y-is sʸ sᶻ))
      (weight-first [] all-on sʸ sᶻ x′ (upTo-after δ b sˣ) i
        (read-from i (resolve-all δ (Point.scope P) (Point.numbers P)) (items (Point.sum P)) ((λ k → weight-keys sʸ sᶻ x′ i (subst (λ y → Known-key (keysᴺ y) i) (y-is sʸ sᶻ) k)) , (λ k → k) , tt) (listed _ i k)) n))

  -- What a user of `weighed` runs: one search, and the whole outcome of the ordinary one
  ask-weighed : (k m : Nat) → Outcome (Nat × Nat)
  ask-weighed k m = ask-certified k m weighed-offer [] (weighed-args b t) δ (all-on , weighed-witness)

  weighed-right : (k m : Nat) → ask-weighed k m ≡ search m δ (tree weighed-offer [] (weighed-args b t))
  weighed-right k m = ask-right weighed-offer [] (weighed-args b t) k m δ (all-on , weighed-witness)
