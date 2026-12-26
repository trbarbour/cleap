{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22E, what a page costs. Counted are the looks at a split's key, the prices, the calls of
-- the solver, the rows that the solver made, and those that were read. A solver gives its rows as
-- one list, so a block that is asked is made as a whole here, also if one row is read.
module CA22E.Work where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Project using (size)
open import CA18D.Word using (need)
open import CA19B.Plan
open import CA20B.Shared
open import CA20B.Work using (Noted ; noted ; looks ; prices ; solves ; walked ; walkedC ; beside ; priced)
open import CA22E.Prefix

private variable
  X : Set

record Cost : Set where
  constructor cost
  field
    looked asked solved made read : Nat
open Cost public

free : Cost
free = cost 0 0 0 0 0

infixr 6 _⊕_
_⊕_ : Cost → Cost → Cost
cost a b c d e ⊕ cost a′ b′ c′ d′ e′ = cost (a + a′) (b + b′) (c + c′) (d + d′) (e + e′)

Charged : Set → Set
Charged X = Page X × Cost

look-first : Charged X → Charged X
look-first (P , c) = P , cost 1 0 0 0 0 ⊕ c

onwardᶜ : Charged X → (Nat → Charged X) → Charged X
onwardᶜ (page xs filled      , c) rest = page xs filled , c
onwardᶜ (page xs (ended j s) , c) rest = add (rest (suc j))
  where
  add : Charged _ → Charged _
  add (P , d) = behind xs s P , c ⊕ d

blockᶜ : Blocks → Bool → Nat → Decisions → (n : Nat) → Keys n → Guards n → (Bits n → X) → Charged X
blockᶜ s true  k δ n ks gs g = shareᴸ (s n δ ks gs) λ ρs → page-of k (outcome (map g ρs) exhausted) , cost 0 1 1 (size ρs) (size (few k ρs))
blockᶜ s false k δ n ks gs g = page-of k (outcome [] cut) , cost 0 1 0 0 0

charged  : Blocks → Nat → Nat → Decisions → Plan X → Charged X
chargedC : Blocks → Maybe Bool → Nat → Nat → Decisions → ID → Plan X → Plan X → Charged X
charged s zero    f δ p                 = page [] filled , free
charged s (suc k) f δ (block n ks gs g) = blockᶜ s (enough (need n δ ks) f) (suc k) δ n ks gs g
charged s (suc k) f δ (split i p q)     = look-first (chargedC s (decided i δ) (suc k) f δ i p q)
chargedC s (just false) k f       δ i p q = charged s k f δ p
chargedC s (just true)  k f       δ i p q = charged s k f δ q
chargedC s nothing      k zero    δ i p q = page-of k (outcome [] cut) , free
chargedC s nothing      k (suc f) δ i p q = onwardᶜ (charged s k f ((i , false) ∷ δ) p) λ j → charged s j f ((i , true) ∷ δ) q

------------------------------------------------------------------------
-- The counting changes nothing.

private
  onward-is : (P : Charged X) (Q : Page X) (r : Nat → Charged X) (r′ : Nat → Page X) → fst P ≡ Q → ((j : Nat) → fst (r j) ≡ r′ j) → fst (onwardᶜ P r) ≡ onward Q r′
  onward-is (page xs filled      , c) Q r r′ refl e = refl
  onward-is (page xs (ended j s) , c) Q r r′ refl e = cong (behind xs s) (e (suc j))

charged-is  : (s : Blocks) (p : Plan X) (k f : Nat) (δ : Decisions) → fst (charged s k f δ p) ≡ paged s k f δ p
charged-isC : (s : Blocks) (m : Maybe Bool) (k f : Nat) (δ : Decisions) (i : ID) (p q : Plan X) → fst (chargedC s m k f δ i p q) ≡ pagedC s m k f δ i p q
charged-is s p                 zero    f δ = refl
charged-is s (block n ks gs g) (suc k) f δ = at (enough (need n δ ks) f)
  where
  at : (c : Bool) → fst (blockᶜ s c (suc k) δ n ks gs g) ≡ page-block s c (suc k) δ n ks gs g
  at true  = refl
  at false = refl
charged-is s (split i p q)     (suc k) f δ = charged-isC s (decided i δ) (suc k) f δ i p q
charged-isC s (just false) k f       δ i p q = charged-is s p k f δ
charged-isC s (just true)  k f       δ i p q = charged-is s q k f δ
charged-isC s nothing      k zero    δ i p q = refl
charged-isC s nothing      k (suc f) δ i p q = onward-is (charged s k f _ p) (paged s k f _ p) (λ j → charged s j f _ q) (λ j → paged s j f _ q) (charged-is s p k f _) (λ j → charged-is s q j f _)

------------------------------------------------------------------------
-- The rows that are read are the answers on the page.

private
  size-++ : (xs ys : List X) → size (xs ++ ys) ≡ size xs + size ys
  size-++ []       ys = refl
  size-++ (x ∷ xs) ys = cong suc (size-++ xs ys)

  size-few : {Y : Set} (g : Y → X) (k : Nat) (ys : List Y) → size (few k (map g ys)) ≡ size (few k ys)
  size-few g zero    ys       = refl
  size-few g (suc k) []       = refl
  size-few g (suc k) (y ∷ ys) = cong suc (size-few g k ys)

  Read : Charged X → Set
  Read (P , c) = read c ≡ size (front P)

  read-onward : (P : Charged X) (r : Nat → Charged X) → Read P → ((j : Nat) → Read (r j)) → Read (onwardᶜ P r)
  read-onward (page xs filled      , c) r e e′ = e
  read-onward (page xs (ended j s) , c) r e e′ = trans (plus e (e′ (suc j))) (sym (size-++ xs _))
    where
    plus : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → a + b ≡ a′ + b′
    plus refl refl = refl

read-is  : (s : Blocks) (p : Plan X) (k f : Nat) (δ : Decisions) → Read (charged s k f δ p)
read-isC : (s : Blocks) (m : Maybe Bool) (k f : Nat) (δ : Decisions) (i : ID) (p q : Plan X) → Read (chargedC s m k f δ i p q)
read-is s p                 zero    f δ = refl
read-is s (block n ks gs g) (suc k) f δ = at (enough (need n δ ks) f)
  where
  at : (c : Bool) → Read (blockᶜ s c (suc k) δ n ks gs g)
  at true  = sym (size-few g (suc k) (s n δ ks gs))
  at false = refl
read-is s (split i p q)     (suc k) f δ = read-isC s (decided i δ) (suc k) f δ i p q
read-isC s (just false) k f       δ i p q = read-is s p k f δ
read-isC s (just true)  k f       δ i p q = read-is s q k f δ
read-isC s nothing      zero zero δ i p q = refl
read-isC s nothing      (suc k) zero δ i p q = refl
read-isC s nothing      k (suc f) δ i p q = read-onward (charged s k f _ p) (λ j → charged s j f _ q) (read-is s p k f _) (λ j → read-is s q j f _)

------------------------------------------------------------------------
-- For every quota the page never costs more than CA20B's whole walk: looks, prices, solver calls.

_⊑_ : Cost → Noted X → Set
c ⊑ w = (looked c ≤ looks w) × ((asked c ≤ prices w) × (solved c ≤ solves w))

private
  ≤-plus : (a b c d : Nat) → a ≤ b → c ≤ d → a + c ≤ b + d
  ≤-plus zero    zero    c d p q = q
  ≤-plus zero    (suc b) c d p q = ≤-suc c (b + d) (≤-plus zero b c d tt q)
  ≤-plus (suc a) (suc b) c d p q = ≤-plus a b c d p q

  ≤-more : (a b c : Nat) → a ≤ b → a ≤ b + c
  ≤-more a b c p = subst (_≤ b + c) (+-zero a) (≤-plus a b 0 c p tt)
    where
    +-zero : (a : Nat) → a + 0 ≡ a
    +-zero zero    = refl
    +-zero (suc a) = cong suc (+-zero a)

  onward-⊑ : (P : Charged X) (r : Nat → Charged X) (v w : Noted X) → snd P ⊑ v → ((j : Nat) → snd (r j) ⊑ w) → snd (onwardᶜ P r) ⊑ beside v w
  onward-⊑ (page xs filled      , c) r v w (a , b , d) e = ≤-more (looked c) (looks v) (looks w) a , ≤-more (asked c) (prices v) (prices w) b , ≤-more (solved c) (solves v) (solves w) d
  onward-⊑ (page xs (ended j s) , c) r v w (a , b , d) e = let a′ , b′ , d′ = e (suc j) ; c′ = snd (r (suc j)) in
    ≤-plus (looked c) (looks v) (looked c′) (looks w) a a′ , ≤-plus (asked c) (prices v) (asked c′) (prices w) b b′ , ≤-plus (solved c) (solves v) (solved c′) (solves w) d d′

never-more  : (s : Blocks) (p : Plan X) (k f : Nat) (δ : Decisions) → snd (charged s k f δ p) ⊑ walked s f δ p
never-moreC : (s : Blocks) (m : Maybe Bool) (k f : Nat) (δ : Decisions) (i : ID) (p q : Plan X) → snd (chargedC s m k f δ i p q) ⊑ walkedC s m f δ i p q
never-more s p                 zero    f δ = tt , tt , tt
never-more s (block n ks gs g) (suc k) f δ = at (enough (need n δ ks) f)
  where
  at : (c : Bool) → snd (blockᶜ s c (suc k) δ n ks gs g) ⊑ noted (at-block s c δ n ks gs g) 0 1 (priced c)
  at true  = tt , tt , tt
  at false = tt , tt , tt
never-more s (split i p q)     (suc k) f δ = never-moreC s (decided i δ) (suc k) f δ i p q
never-moreC s (just false) k f       δ i p q = never-more s p k f δ
never-moreC s (just true)  k f       δ i p q = never-more s q k f δ
never-moreC s nothing      k zero    δ i p q = tt , tt , tt
never-moreC s nothing      k (suc f) δ i p q = onward-⊑ (charged s k f _ p) (λ j → charged s j f _ q) (walked s f _ p) (walked s f _ q) (never-more s p k f _) (λ j → never-more s q j f _)

-- A page that is filled on the left costs nothing on the right, whatever stands there.
sibling-free : (s : Blocks) (p q : Plan X) (k f : Nat) (δ : Decisions) (i : ID) → stop (fst (charged s k f ((i , false) ∷ δ) p)) ≡ filled
             → chargedC s nothing k (suc f) δ i p q ≡ charged s k f ((i , false) ∷ δ) p
sibling-free s p q k f δ i e = go (charged s k f ((i , false) ∷ δ) p) e
  where
  go : (P : Charged _) → stop (fst P) ≡ filled → onwardᶜ P (λ j → charged s j f ((i , true) ∷ δ) q) ≡ P
  go (page xs filled , c) e = refl
  go (page xs (ended j t) , c) ()
