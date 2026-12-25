{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15B, the paths of a bounded search and the rows that each one stands for.
module CA15B.Regions where

open import Kics.Base
open import Kics.Bag
open import CA15B.Program

private variable
  A : Set

------------------------------------------------------------------------
-- The account of a search. It has every path, also those that `Kics.Runtime.search`
-- doesn't report: failures, and paths that were stopped, with the program left there.

data End (n : Nat) (A : Set) : Set where
  answer  : A → End n A
  failure : End n A
  waiting : Lazy n A → End n A

-- The bits that a path has read, with their values, and how it ends
Path : Nat → Set → Set
Path n A = Partial n × End n A

paths  : (n f : Nat) → Partial n → Lazy n A → List (Path n A)
pathsC : Maybe Bool → (n f : Nat) → Partial n → Var n → Lazy n A → Lazy n A → List (Path n A)
paths n f σ (leaf a)     = (σ , answer a) ∷ []
paths n f σ dead         = (σ , failure) ∷ []
paths n f σ (read i l r) = pathsC (known n i σ) n f σ i l r
pathsC (just false) n f       σ i l r = paths n f σ l
pathsC (just true)  n f       σ i l r = paths n f σ r
pathsC nothing      n zero    σ i l r = (σ , waiting (read i l r)) ∷ []
pathsC nothing      n (suc f) σ i l r = paths n f (put n i false σ) l ++ paths n f (put n i true σ) r

------------------------------------------------------------------------
-- A row extends a partial assignment in one way at most

_≟ᵇ_ : Discrete Bool
false ≟ᵇ false = yes refl
false ≟ᵇ true  = no λ ()
true  ≟ᵇ false = no λ ()
true  ≟ᵇ true  = yes refl

Has-unique : (m : Maybe Bool) (b : Bool) (p q : Has m b) → p ≡ q
Has-unique nothing  b p q = refl
Has-unique (just c) b p q = unique _≟ᵇ_ p q

pair : {A B : Set} {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → (a , b) ≡ (a′ , b′)
pair refl refl = refl

back : {P Q : Set} → P ≅ Q → Q ≅ P
back e = iso (from e) (to e) (to-from e) (from-to e)

private
  swap : {P Q R : Set} → P × (Q ⊎ R) ≅ (P × Q) ⊎ (P × R)
  swap = iso (λ { (p , inl q) → inl (p , q) ; (p , inr r) → inr (p , r) })
             (λ { (inl (p , q)) → p , inl q ; (inr (p , r)) → p , inr r })
             (λ { (p , inl q) → refl ; (p , inr r) → refl })
             (λ { (inl _) → refl ; (inr _) → refl })

extends-unique : (n : Nat) (σ : Partial n) (ρ : Bits n) (p q : Extends n σ ρ) → p ≡ q
extends-unique zero    σ       ρ       p       q       = refl
extends-unique (suc n) (m , σ) (b , ρ) (h , p) (k , q) = pair (Has-unique m b h k) (extends-unique n σ ρ p q)

-- What `σ` has is what the row has.
agrees : (n : Nat) (σ : Partial n) (ρ : Bits n) (i : Var n) {c : Bool} → known n i σ ≡ just c → Extends n σ ρ → at n i ρ ≡ c
agrees (suc n) (.(just _) , σ) (b , ρ) (inl _) refl (h , _) = sym h
agrees (suc n) (m , σ)         (b , ρ) (inr i) e    (_ , p) = agrees n σ ρ i e p

-- A bit that isn't known divides the region in two.
split : (n : Nat) (σ : Partial n) (ρ : Bits n) (i : Var n) → known n i σ ≡ nothing
      → Extends n σ ρ ≅ Extends n (put n i false σ) ρ ⊎ Extends n (put n i true σ) ρ
split (suc n) (.nothing , σ) (false , ρ) (inl _) refl = iso
  (λ { (_ , p) → inl (refl , p) }) (λ { (inl (_ , p)) → tt , p ; (inr (() , _)) })
  (λ _ → refl) (λ { (inl (h , p)) → cong inl (pair (unique _≟ᵇ_ refl h) refl) ; (inr (() , _)) })
split (suc n) (.nothing , σ) (true , ρ)  (inl _) refl = iso
  (λ { (_ , p) → inr (refl , p) }) (λ { (inl (() , _)) ; (inr (_ , p)) → tt , p })
  (λ _ → refl) (λ { (inl (() , _)) ; (inr (h , p)) → cong inr (pair (unique _≟ᵇ_ refl h) refl) })
split (suc n) (m , σ)        (b , ρ)     (inr i) e    = ×≅ id≅ (split n σ ρ i e) ∘≅ swap

put-at : (n : Nat) (σ : Partial n) (ρ : Bits n) (i : Var n) (b : Bool) → Extends n (put n i b σ) ρ → at n i ρ ≡ b
put-at (suc n) (m , σ) (c , ρ) (inl _) b (h , _) = sym h
put-at (suc n) (m , σ) (c , ρ) (inr i) b (_ , p) = put-at n σ ρ i b p

put-same : (n : Nat) (σ : Partial n) (i : Var n) {c : Bool} → known n i σ ≡ just c → put n i c σ ≡ σ
put-same (suc n) (.(just _) , σ) (inl _) refl = refl
put-same (suc n) (m , σ)         (inr i) e    = cong (m ,_) (put-same n σ i e)

------------------------------------------------------------------------
-- Every row follows exactly one path, whatever the fuel

-- The places in a list of paths whose region has the row
Followed : (n : Nat) → Bits n → List (Path n A) → Set
Followed {A} n ρ ps = Σ (Path n A) λ e → (e ∈ ps) × Extends n (fst e) ρ

private
  followed-one : (n : Nat) (ρ : Bits n) (σ : Partial n) (x : End n A) → Extends n σ ρ ≅ Followed n ρ ((σ , x) ∷ [])
  followed-one n ρ σ x = iso (λ p → (σ , x) , inl refl , p) (λ { (_ , inl refl , p) → p ; (_ , inr () , _) })
    (λ _ → refl) (λ { (_ , inl refl , p) → refl ; (_ , inr () , _) })

  followed-++ : (n : Nat) (ρ : Bits n) (ps qs : List (Path n A)) → Followed n ρ (ps ++ qs) ≅ Followed n ρ ps ⊎ Followed n ρ qs
  followed-++ n ρ ps qs = Σ≅ (λ e → ×≅ (∈-++ ps) id≅) ∘≅ iso
    (λ { (e , inl m , p) → inl (e , m , p) ; (e , inr m , p) → inr (e , m , p) })
    (λ { (inl (e , m , p)) → e , inl m , p ; (inr (e , m , p)) → e , inr m , p })
    (λ { (e , inl m , p) → refl ; (e , inr m , p) → refl })
    (λ { (inl _) → refl ; (inr _) → refl })

-- A row of the region that the search starts from is in the region of one path, at one
-- place, and no other row is in any.
follows  : (n f : Nat) (σ : Partial n) (t : Lazy n A) (ρ : Bits n) → Extends n σ ρ ≅ Followed n ρ (paths n f σ t)
followsC : (m : Maybe Bool) (n f : Nat) (σ : Partial n) (i : Var n) (l r : Lazy n A) (ρ : Bits n)
         → known n i σ ≡ m → Extends n σ ρ ≅ Followed n ρ (pathsC m n f σ i l r)
follows n f σ (leaf a)     ρ = followed-one n ρ σ (answer a)
follows n f σ dead         ρ = followed-one n ρ σ failure
follows n f σ (read i l r) ρ = followsC (known n i σ) n f σ i l r ρ refl
followsC (just false) n f       σ i l r ρ e = follows n f σ l ρ
followsC (just true)  n f       σ i l r ρ e = follows n f σ r ρ
followsC nothing      n zero    σ i l r ρ e = followed-one n ρ σ (waiting (read i l r))
followsC nothing      n (suc f) σ i l r ρ e =
  split n σ ρ i e ∘≅ (follows n f _ l ρ ⊎≅ follows n f _ r ρ) ∘≅ back (followed-++ n ρ (paths n f (put n i false σ) l) _)

-- In words: there is a place, and every other one is the same.
one-path : (n f : Nat) (t : Lazy n A) (ρ : Bits n)
         → Σ (Followed n ρ (paths n f (none n) t)) λ p → (q : Followed n ρ (paths n f (none n) t)) → q ≡ p
one-path n f t ρ = to e start , λ q → trans (sym (to-from e q)) (cong (to e) (extends-unique n (none n) ρ (from e q) start))
  where
  e     = follows n f (none n) t ρ
  start = extends-none n ρ

------------------------------------------------------------------------
-- The end of a path is what the program does under each row of its region

-- What is left of a run when a path has ended
Left : (n : Nat) → End n A → Bits n → Maybe A
Left n (answer a)  ρ = just a
Left n failure     ρ = nothing
Left n (waiting u) ρ = run n u ρ

unread : (n : Nat) → End n A → Bits n → Partial n → Partial n
unread n (answer a)  ρ σ = σ
unread n failure     ρ σ = σ
unread n (waiting u) ρ σ = reads n u ρ σ

module _ (n : Nat) (ρ : Bits n) where

  -- `e` ends as the program does, and has read what the program reads.
  Right : Lazy n A → Partial n → Path n A → Set
  Right t σ e = (run n t ρ ≡ Left n (snd e) ρ) × (reads n t ρ σ ≡ unread n (snd e) ρ (fst e))

  right  : (f : Nat) (σ : Partial n) (t : Lazy n A) (e : Path n A) → e ∈ paths n f σ t → Extends n (fst e) ρ → Right t σ e
  rightC : (m : Maybe Bool) (f : Nat) (σ : Partial n) (i : Var n) (l r : Lazy n A) (e : Path n A) → known n i σ ≡ m
         → e ∈ pathsC m n f σ i l r → Extends n (fst e) ρ → Right (read i l r) σ e
  right f σ (leaf a)     _ (inl refl) p = refl , refl
  right f σ dead         _ (inl refl) p = refl , refl
  right f σ (read i l r) e m p = rightC (known n i σ) f σ i l r e refl m p

  -- Which side a run takes, and what it has read when it takes it
  turn : (i : Var n) (l r : Lazy n A) (σ : Partial n) (e : Path n A) (b : Bool) → at n i ρ ≡ b
       → Right (if b l r) (put n i b σ) e → Right (read i l r) σ e
  turn i l r σ e false h (p , q) = trans (cong (λ b → if b (run n l ρ) (run n r ρ)) h) p
    , trans (cong (λ b → if b (reads n l ρ (put n i false σ)) (reads n r ρ (put n i true σ))) h) q
  turn i l r σ e true  h (p , q) = trans (cong (λ b → if b (run n l ρ) (run n r ρ)) h) p
    , trans (cong (λ b → if b (reads n l ρ (put n i false σ)) (reads n r ρ (put n i true σ))) h) q

  rightC (just false) f σ i l r e h m p = turn i l r σ e false (agrees n σ ρ i h (from (follows n f σ l ρ) (e , m , p)))
    (subst (λ τ → Right l τ e) (sym (put-same n σ i h)) (right f σ l e m p))
  rightC (just true)  f σ i l r e h m p = turn i l r σ e true (agrees n σ ρ i h (from (follows n f σ r ρ) (e , m , p)))
    (subst (λ τ → Right r τ e) (sym (put-same n σ i h)) (right f σ r e m p))
  rightC nothing zero    σ i l r _ h (inl refl) p = refl , refl
  rightC nothing (suc f) σ i l r e h m p with ∈-++⁻ (paths n f (put n i false σ) l) m
  ... | inl k = turn i l r σ e false (put-at n σ ρ i false (from (follows n f _ l ρ) (e , k , p))) (right f _ l e k p)
  ... | inr k = turn i l r σ e true  (put-at n σ ρ i true  (from (follows n f _ r ρ) (e , k , p))) (right f _ r e k p)

------------------------------------------------------------------------
-- How much fuel is enough: one unit for each bit that isn't known. It doesn't matter how
-- often a bit is read, or how large the program is.

free : (n : Nat) → Partial n → Nat
free zero    _             = zero
free (suc n) (nothing , σ) = suc (free n σ)
free (suc n) (just _  , σ) = free n σ

free-put : (n : Nat) (σ : Partial n) (i : Var n) (b : Bool) → known n i σ ≡ nothing → free n σ ≡ suc (free n (put n i b σ))
free-put (suc n) (.nothing , σ) (inl _) b refl = refl
free-put (suc n) (nothing , σ)  (inr i) b e    = cong suc (free-put n σ i b e)
free-put (suc n) (just _ , σ)   (inr i) b e    = free-put n σ i b e

free-none : (n : Nat) → free n (none n) ≡ n
free-none zero    = refl
free-none (suc n) = cong suc (free-none n)

infix 4 _≤_
_≤_ : Nat → Nat → Set
zero  ≤ n     = ⊤
suc m ≤ zero  = ⊥
suc m ≤ suc n = m ≤ n

Ended : (n : Nat) → End n A → Set
Ended n (answer _)  = ⊤
Ended n failure     = ⊤
Ended n (waiting _) = ⊥

ended  : (n f : Nat) (σ : Partial n) (t : Lazy n A) → free n σ ≤ f → (e : Path n A) → e ∈ paths n f σ t → Ended n (snd e)
endedC : (m : Maybe Bool) (n f : Nat) (σ : Partial n) (i : Var n) (l r : Lazy n A) → known n i σ ≡ m → free n σ ≤ f
       → (e : Path n A) → e ∈ pathsC m n f σ i l r → Ended n (snd e)
ended n f σ (leaf a)     h _ (inl refl) = tt
ended n f σ dead         h _ (inl refl) = tt
ended n f σ (read i l r) h e m = endedC (known n i σ) n f σ i l r refl h e m
endedC (just false) n f       σ i l r k h e m = ended n f σ l h e m
endedC (just true)  n f       σ i l r k h e m = ended n f σ r h e m
endedC nothing      n zero    σ i l r k h e m = ⊥-elim (subst (_≤ zero) (free-put n σ i false k) h)
endedC nothing      n (suc f) σ i l r k h e m with ∈-++⁻ (paths n f (put n i false σ) l) m
... | inl p = ended n f _ l (subst (_≤ suc f) (free-put n σ i false k) h) e p
... | inr p = ended n f _ r (subst (_≤ suc f) (free-put n σ i true k) h) e p

------------------------------------------------------------------------
-- A stopped path isn't lost: with its region and the program left there, more fuel goes on.

onward : (n g : Nat) → Path n A → List (Path n A)
onward n g (σ , answer a)  = (σ , answer a) ∷ []
onward n g (σ , failure)   = (σ , failure) ∷ []
onward n g (σ , waiting u) = paths n g σ u

private
  ++-assoc : (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-assoc []       ys zs = refl
  ++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

  ++-[] : (xs : List A) → xs ++ [] ≡ xs
  ++-[] []       = refl
  ++-[] (x ∷ xs) = cong (x ∷_) (++-[] xs)

  _++≡_ : {xs xs′ ys ys′ : List A} → xs ≡ xs′ → ys ≡ ys′ → xs ++ ys ≡ xs′ ++ ys′
  refl ++≡ refl = refl

each-++ : {B : Set} (xs ys : List A) (g : A → List B) → each (xs ++ ys) g ≡ each xs g ++ each ys g
each-++ []       ys g = refl
each-++ (x ∷ xs) ys g = trans (refl ++≡ each-++ xs ys g) (sym (++-assoc (g x) (each xs g) (each ys g)))

resume  : (n f g : Nat) (σ : Partial n) (t : Lazy n A) → each (paths n f σ t) (onward n g) ≡ paths n (f + g) σ t
resumeC : (m : Maybe Bool) (n f g : Nat) (σ : Partial n) (i : Var n) (l r : Lazy n A) → known n i σ ≡ m
        → each (pathsC m n f σ i l r) (onward n g) ≡ pathsC m n (f + g) σ i l r
resume n f g σ (leaf a)     = refl
resume n f g σ dead         = refl
resume n f g σ (read i l r) = resumeC (known n i σ) n f g σ i l r refl
resumeC (just false) n f       g σ i l r e = resume n f g σ l
resumeC (just true)  n f       g σ i l r e = resume n f g σ r
resumeC nothing      n zero    g σ i l r e = trans (++-[] _) (cong (λ m → pathsC m n g σ i l r) e)
resumeC nothing      n (suc f) g σ i l r e = trans (each-++ (paths n f (put n i false σ) l) _ (onward n g))
  (resume n f g _ l ++≡ resume n f g _ r)
