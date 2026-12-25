{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17A, the same with every answer marked by its place in the tree. A machine
-- returns values, so two equal ones could change places unseen. `mark` puts beside each
-- value the branches that lead to it, also those that were decided before. The machine
-- can't tell: its run on the marked tree is its run on the tree, transition by
-- transition (`unmarked`). And the marks of what a client was given are a beginning of the
-- marks of the sorted derivations (`marked-prefix`), of which no two are equal.
module CA17A.Words where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA11F.Machine using (Item; item; onto)
open import CA14G.Machine
open import CA14G.Demand using (opening; requests; given)
open import CA17A.Sorting using (map; map-++; sort; sort-map)
open import CA17A.Order
open import CA17A.Prefix using (by-one; unit-prefix)
open Keep

private variable
  A B : Set

Word : Set
Word = List Bool

mark : (Word → A → B) → Tree A → Tree B
mark f (ret v)        = ret (f [] v)
mark f (choice i l r) = choice i (mark (λ w → f (false ∷ w)) l) (mark (λ w → f (true ∷ w)) r)
mark f fail           = fail

marked : Tree A → Tree (Word × A)
marked = mark _,_

------------------------------------------------------------------------
-- The word of a derivation: the branch taken at each choice, open or decided

word  : (δ : Decisions) (t : Tree A) → Success δ t → Word
wordC : (d : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) → SuccessC d δ i l r → Word
word δ (ret _)        o = []
word δ (choice i l r) o = wordC (decided i δ) δ i l r o
word δ fail           o = []
wordC (just false) δ i l r o           = false ∷ word δ l o
wordC (just true)  δ i l r o           = true ∷ word δ r o
wordC nothing      δ i l r (v , inl d) = false ∷ word ((i , false) ∷ δ) l (v , d)
wordC nothing      δ i l r (v , inr d) = true ∷ word ((i , true) ∷ δ) r (v , d)

private
  behind : {b c : Bool} {u w : Word} → b ∷ u ≡ c ∷ w → u ≡ w
  behind = cong λ { [] → [] ; (_ ∷ w) → w }

  apart : {u w : Word} → false ∷ u ≡ true ∷ w → ⊥
  apart e = subst (λ { [] → ⊤ ; (false ∷ _) → ⊤ ; (true ∷ _) → ⊥ }) e tt

-- It says which derivation it is, whatever the values are.
word-once  : (δ : Decisions) (t : Tree A) (o p : Success δ t) → word δ t o ≡ word δ t p → o ≡ p
word-onceC : (d : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) (o p : SuccessC d δ i l r) → wordC d δ i l r o ≡ wordC d δ i l r p → o ≡ p
word-once δ (ret _)        (_ , refl) (_ , refl) e = refl
word-once δ (choice i l r) o p e = word-onceC (decided i δ) δ i l r o p e
word-once δ fail           (_ , ()) p e
word-onceC (just false) δ i l r o p e = word-once δ l o p (behind e)
word-onceC (just true)  δ i l r o p e = word-once δ r o p (behind e)
word-onceC nothing      δ i l r (v , inl d) (w , inl f) e = cong (on-left δ i l r) (word-once _ l (v , d) (w , f) (behind e))
word-onceC nothing      δ i l r (v , inr d) (w , inr f) e = cong (on-right δ i l r) (word-once _ r (v , d) (w , f) (behind e))
word-onceC nothing      δ i l r (v , inl d) (w , inr f) e = ⊥-elim (apart e)
word-onceC nothing      δ i l r (v , inr d) (w , inl f) e = ⊥-elim (apart (sym e))

------------------------------------------------------------------------
-- The successes of a marked tree are those of the tree, in the same order, with the same
-- prices, each with its word

private
  map-map : {C : Set} (f : B → C) (g : A → B) (xs : List A) → map f (map g xs) ≡ map (λ x → f (g x)) xs
  map-map f g []       = refl
  map-map f g (x ∷ xs) = cong (f (g x) ∷_) (map-map f g xs)

  _⊹_ : {xs ys us ws : List A} → xs ≡ us → ys ≡ ws → xs ++ ys ≡ us ++ ws
  refl ⊹ refl = refl

  map-sides : {X Y X′ Y′ Z Z′ C : Set} (h : Z → C) (h′ : Z′ → C) (f : X → Z) (g : Y → Z) (f′ : X′ → Z′) (g′ : Y′ → Z′)
              {xs : List X} {ys : List Y} {xs′ : List X′} {ys′ : List Y′}
            → map (λ x → h (f x)) xs ≡ map (λ x → h′ (f′ x)) xs′ → map (λ y → h (g y)) ys ≡ map (λ y → h′ (g′ y)) ys′
            → map h (map f xs ++ map g ys) ≡ map h′ (map f′ xs′ ++ map g′ ys′)
  map-sides h h′ f g f′ g′ {xs} {ys} {xs′} {ys′} p q =
    trans (map-++ h (map f xs) (map g ys)) (trans (trans (map-map h f xs) p ⊹ trans (map-map h g ys) q)
      (sym (trans (map-++ h′ (map f′ xs′) (map g′ ys′)) (map-map h′ f′ xs′ ⊹ map-map h′ g′ ys′))))

  one-dearer : {X Y : Set} {xs : List X} {ys : List Y} (p : X → B × Nat) (q : Y → B × Nat) → map p xs ≡ map q ys
             → map (λ x → fst (p x) , suc (snd (p x))) xs ≡ map (λ y → fst (q y) , suc (snd (q y))) ys
  one-dearer {xs = xs} {ys} p q e = trans (sym (map-map up p xs)) (trans (cong (map up) e) (map-map up q ys))
    where
    up : _ × Nat → _ × Nat
    up (b , c) = b , suc c

mark-successes  : (f : Word → A → B) (δ : Decisions) (t : Tree A)
                → map (λ o → fst o , cost δ (mark f t) o) (successes δ (mark f t)) ≡ map (λ o → f (word δ t o) (fst o) , cost δ t o) (successes δ t)
mark-successesC : (f : Word → A → B) (d : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A)
                → let l′ = mark (λ w → f (false ∷ w)) l ; r′ = mark (λ w → f (true ∷ w)) r in
                  map (λ o → fst o , costC d δ i l′ r′ o) (successesC d δ i l′ r′) ≡ map (λ o → f (wordC d δ i l r o) (fst o) , costC d δ i l r o) (successesC d δ i l r)
mark-successes f δ (ret _)        = refl
mark-successes f δ (choice i l r) = mark-successesC f (decided i δ) δ i l r
mark-successes f δ fail           = refl
mark-successesC f (just false) δ i l r = mark-successes (λ w → f (false ∷ w)) δ l
mark-successesC f (just true)  δ i l r = mark-successes (λ w → f (true ∷ w)) δ r
mark-successesC f nothing      δ i l r =
  map-sides (λ o → fst o , costC nothing δ i l′ r′ o) (λ o → f (wordC nothing δ i l r o) (fst o) , costC nothing δ i l r o)
            (on-left δ i l′ r′) (on-right δ i l′ r′) (on-left δ i l r) (on-right δ i l r)
    (one-dearer (λ o → fst o , cost δ₀ l′ o) (λ o → f (false ∷ word δ₀ l o) (fst o) , cost δ₀ l o) (mark-successes (λ w → f (false ∷ w)) δ₀ l))
    (one-dearer (λ o → fst o , cost δ₁ r′ o) (λ o → f (true ∷ word δ₁ r o) (fst o) , cost δ₁ r o) (mark-successes (λ w → f (true ∷ w)) δ₁ r))
  where
  δ₀ = (i , false) ∷ δ
  δ₁ = (i , true) ∷ δ
  l′ = mark (λ w → f (false ∷ w)) l
  r′ = mark (λ w → f (true ∷ w)) r

-- So they are also sorted alike.
mark-sorted : (f : Word → A → B) (key : Nat → Nat) (δ : Decisions) (t : Tree A)
            → map fst (sort (λ o → key (cost δ (mark f t) o)) (successes δ (mark f t))) ≡ map (λ o → f (word δ t o) (fst o)) (sort (λ o → key (cost δ t o)) (successes δ t))
mark-sorted {B = B} f key δ t = trans (through (λ o → fst o , cost δ (mark f t) o) (successes δ (mark f t)))
  (trans (cong (λ xs → map fst (sort (λ x → key (snd x)) xs)) (mark-successes f δ t)) (sym (through (λ o → f (word δ t o) (fst o) , cost δ t o) (successes δ t))))
  where
  through : {X : Set} (h : X → B × Nat) (xs : List X) → map (λ x → fst (h x)) (sort (λ x → key (snd (h x))) xs) ≡ map fst (sort (λ y → key (snd y)) (map h xs))
  through h xs = trans (sym (map-map fst h (sort (λ x → key (snd (h x))) xs))) (cong (map fst) (sym (sort-map (λ y → key (snd y)) h xs)))

------------------------------------------------------------------------
-- The machine doesn't look at the values

change : (A → B) → Tree A → Tree B
change f (ret v)        = ret (f v)
change f (choice i l r) = choice i (change f l) (change f r)
change f fail           = fail

change-mark : {C : Set} (h : B → C) (f : Word → A → B) (t : Tree A) → change h (mark f t) ≡ mark (λ w v → h (f w v)) t
change-mark h f (ret v)        = refl
change-mark h f (choice i l r) = both-sides (change-mark h (λ w → f (false ∷ w)) l) (change-mark h (λ w → f (true ∷ w)) r)
  where
  both-sides : {l l′ r r′ : Tree _} → l ≡ l′ → r ≡ r′ → choice i l r ≡ choice i l′ r′
  both-sides refl refl = refl
change-mark h f fail           = refl

mark-nothing : (t : Tree A) → mark (λ _ v → v) t ≡ t
mark-nothing (ret v)        = refl
mark-nothing (choice i l r) = both-sides (mark-nothing l) (mark-nothing r)
  where
  both-sides : {l l′ r r′ : Tree _} → l ≡ l′ → r ≡ r′ → choice i l r ≡ choice i l′ r′
  both-sides refl refl = refl
mark-nothing fail           = refl

module _ {A B : Set} (f : A → B) where

  itemᶠ : Item A → Item B
  itemᶠ (item n δ t) = item n δ (change f t)

  waitingᶠ : Waiting A → Waiting B
  waitingᶠ (waits δ i l r) = waits δ i (change f l) (change f r)

  stateᶠ : State A → State B
  stateᶠ (state vs k ws) = state (map f vs) (map itemᶠ k) (map waitingᶠ ws)

  searchᶠ : Search A → Search B
  searchᶠ (search′ g σ) = search′ g (stateᶠ σ)

  advance-change  : (vs : List A) (ws : List (Waiting A)) (n : Nat) (δ : Decisions) (t : Tree A) (k : List (Item A))
                  → advance (map f vs) (map waitingᶠ ws) n δ (change f t) (map itemᶠ k) ≡ stateᶠ (advance vs ws n δ t k)
  advanceC-change : (d : Maybe Bool) (vs : List A) (ws : List (Waiting A)) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (k : List (Item A))
                  → advanceC d (map f vs) (map waitingᶠ ws) n δ i (change f l) (change f r) (map itemᶠ k) ≡ stateᶠ (advanceC d vs ws n δ i l r k)
  advance-change vs ws n δ (ret _)        k = refl
  advance-change vs ws n δ (choice i l r) k = advanceC-change (decided i δ) vs ws n δ i l r k
  advance-change vs ws n δ fail           k = refl
  advanceC-change (just false) vs ws n       δ i l r k = refl
  advanceC-change (just true)  vs ws n       δ i l r k = refl
  advanceC-change nothing      vs ws zero    δ i l r k = refl
  advanceC-change nothing      vs ws (suc n) δ i l r k = refl

  opened-change : (g : Nat) (ws : List (Waiting A)) (k : List (Item A)) → opened g (map waitingᶠ ws) (map itemᶠ k) ≡ map itemᶠ (opened g ws k)
  opened-change g []                   k = refl
  opened-change g (waits δ i l r ∷ ws) k = opened-change g ws (item g _ l ∷ item g _ r ∷ k)

  private
    still-change : (t : Tree A) (k : Nat) → still (change f t) k ≡ still t k
    still-change (ret _)        k = refl
    still-change (choice _ _ _) k = refl
    still-change fail           k = refl

    onto-change : (vs ys : List A) → onto (map f vs) (map f ys) ≡ map f (onto vs ys)
    onto-change []       ys = refl
    onto-change (v ∷ vs) ys = onto-change vs (v ∷ ys)

  ask-change : (grow : Nat → Nat) (k q : Nat) (s : Search A) → ask grow k q (searchᶠ s) ≡ searchᶠ (ask grow k q s)
  ask-change grow zero    q       s                                          = refl
  ask-change grow (suc k) zero    s                                          = refl
  ask-change grow (suc k) (suc q) (search′ g (state vs [] []))               = refl
  ask-change grow (suc k) (suc q) (search′ g (state vs [] ws@(_ ∷ _)))       =
    trans (cong (λ p → ask grow (suc k) q (search′ (grow g) (state (map f vs) p []))) (opened-change g ws [])) (ask-change grow (suc k) q _)
  ask-change grow (suc k) (suc q) (search′ g (state vs (item n δ t ∷ p) ws)) =
    trans (same (still-change t k) (advance-change vs ws n δ t p)) (ask-change grow (still t k) q _)
    where
    same : {a b : Nat} {σ ρ : State B} → a ≡ b → σ ≡ ρ → ask grow a q (search′ g σ) ≡ ask grow b q (search′ g ρ)
    same refl refl = refl

  requests-change : (grow : Nat → Nat) (qs : List (Nat × Nat)) (s : Search A) → fst (requests grow qs (searchᶠ s)) ≡ map (map f) (fst (requests grow qs s))
  requests-change grow []             s = refl
  requests-change grow ((k , q) ∷ qs) s = trans (cong after-ask (ask-change grow k q s))
    (joined (onto-change (latest (now′ a)) []) (requests-change grow qs (search′ (gap a) (snd (collect (now′ a))))))
    where
    a = ask grow k q s
    after-ask : Search B → List (List B)
    after-ask a = fst (collect (now′ a)) ∷ fst (requests grow qs (search′ (gap a) (snd (collect (now′ a)))))
    joined : {x y : List B} {xs ys : List (List B)} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
    joined refl refl = refl

------------------------------------------------------------------------
-- What a client is given, with the words

module _ {A : Set} (δ : Decisions) (t : Tree A) (b : Nat) (qs : List (Nat × Nat)) where

  chunks : List (List A)
  chunks = fst (requests by-one qs (opening b 0 δ t))

  marked-chunks : List (List (Word × A))
  marked-chunks = fst (requests by-one qs (opening b 0 δ (marked t)))

  -- The same run: each request is answered with the same values.
  unmarked : map (map snd) marked-chunks ≡ chunks
  unmarked = trans (sym (requests-change snd by-one qs (opening b 0 δ (marked t))))
    (cong (λ t → fst (requests by-one qs (opening b 0 δ t))) (trans (change-mark snd _,_ t) (mark-nothing t)))

  marked-prefix : Σ (List (Word × A)) λ more
                → map (λ o → word δ t o , fst o) (sort (λ o → max b (cost δ t o)) (successes δ t)) ≡ given marked-chunks ++ more
  marked-prefix = let more , e = unit-prefix δ (marked t) b qs in more , trans (sym (mark-sorted _,_ (max b) δ t)) e
