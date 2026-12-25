{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18H: counting over a fresh unknown, for any solver with CA15C's laws. The number
-- of children is what counts (section 1). A free unknown gives that number (section 2).
-- What is possible after hiding needs neither (section 3).
open import CA15C.Signature

module CA18H.Counting (S : Space) (D : Domain S) where

open import Kics.Base
open import Kics.Bag using (Dec; yes; no; Discrete; to; from; ∈-each; each; keep; sym; trans; cong; subst)
open import CA13H.Language using (_⇔_)
open import CA15C.Finite using (Once; size)
open import CA18H.Lists
open import CA18H.Extension S
open Space S
open Domain D

-- `τ` has the children of members of `σ` that satisfy `Q`, and nothing else.
Extends : (Γ : Cxt) → Store Γ → Store (Γ ▹) → (Val (Γ ▹) → Set) → Set
Extends Γ σ τ Q = (ω : Val (Γ ▹)) → In (Γ ▹) ω τ ⇔ (In Γ (restrict Γ ω) σ × Q ω)

fresh-extends : (Γ : Cxt) (σ : Store Γ) → Extends Γ σ (fresh Γ σ) (λ _ → ⊤)
fresh-extends Γ σ ω = let f , g = fresh-law Γ σ ω in (λ m → f m , tt) , λ m → g (fst m)

tell-extends : (Γ : Cxt) (σ : Store Γ) (c : Con (Γ ▹)) → Extends Γ σ (tell (Γ ▹) (fresh Γ σ) c) (λ ω → Sat (Γ ▹) ω c)
tell-extends Γ σ c ω = let f , g = tell-law (Γ ▹) (fresh Γ σ) c ω ; h , k = fresh-law Γ σ ω in
  (λ m → let i , s = f m in h i , s) , λ m → g (k (fst m) , snd m)

------------------------------------------------------------------------
-- 1. Without a word on `add`: the number is the sum of the numbers of children

-- The rows above `ρ` that satisfy `Q`, each once.
record Children (Γ : Cxt) (Q : Val (Γ ▹) → Set) (ρ : Val Γ) : Set where
  field
    rows    : List (Val (Γ ▹))
    members : (ω : Val (Γ ▹)) → (ω ∈ rows) ⇔ (Q ω × (restrict Γ ω ≡ ρ))
    single  : Once rows
open Children public

number : {Γ : Cxt} {Q : Val (Γ ▹) → Set} {ρ : Val Γ} → Children Γ Q ρ → Nat
number c = size (rows c)

module _ {Γ : Cxt} {σ : Store Γ} {τ : Store (Γ ▹)} {Q : Val (Γ ▹) → Set} (ext : Extends Γ σ τ Q) (cs : (ρ : Val Γ) → Children Γ Q ρ) where

  sum-count : (xs : List (Val Γ)) → Lists S D Γ σ xs → Once xs → Counts S D (Γ ▹) τ (total (λ ρ → number (cs ρ)) xs)
  sum-count xs l o = each xs f , listed , each-once xs f (restrict Γ) came o (λ ρ → single (cs ρ)) , size-each xs f
    where
    f = λ ρ → rows (cs ρ)
    came : (ρ : Val Γ) (ω : Val (Γ ▹)) → ω ∈ f ρ → restrict Γ ω ≡ ρ
    came ρ ω m = snd (fst (members (cs ρ) ω) m)
    listed : Lists S D (Γ ▹) τ (each xs f)
    listed ω = (λ m → let ρ , i , k = to (∈-each xs f) m ; q , e = fst (members (cs ρ) ω) k in
                 snd (ext ω) (subst (λ ρ → In Γ ρ σ) (sym e) (fst (l ρ) i) , q))
             , λ m → let i , q = fst (ext ω) m in
                 from (∈-each xs f) (restrict Γ ω , snd (l (restrict Γ ω)) i , snd (members (cs (restrict Γ ω)) ω) (q , refl))

  -- Multiplying is right when each member has the same number of children.
  factor : {n k : Nat} → ((ρ : Val Γ) → In Γ ρ σ → number (cs ρ) ≡ k) → Counts S D Γ σ n → Counts S D (Γ ▹) τ (n * k)
  factor {k = k} h (xs , l , o , refl) = let ys , l′ , o′ , e = sum-count xs l o in
    ys , l′ , o′ , trans e (trans (total-same _ _ xs λ ρ i → h ρ (fst (l ρ) i)) (total-const k xs))

-- With a single member there is no other way: any count is the number of its children.
one-parent : (Γ : Cxt) (σ : Store Γ) (ρ : Val Γ) → ((ρ′ : Val Γ) → In Γ ρ′ σ ⇔ (ρ′ ≡ ρ)) → {k : Nat}
           → Counts S D (Γ ▹) (fresh Γ σ) k → Σ (Children Γ (λ _ → ⊤) ρ) λ c → number c ≡ k
one-parent Γ σ ρ only (xs , l , o , e) = record { rows = xs ; members = at ; single = o } , e
  where
  at : (ω : Val (Γ ▹)) → (ω ∈ xs) ⇔ (⊤ × (restrict Γ ω ≡ ρ))
  at ω = (λ m → tt , fst (only (restrict Γ ω)) (fst (fresh-law Γ σ ω) (fst (l ω) m)))
       , λ m → snd (l ω) (snd (fresh-law Γ σ ω) (snd (only (restrict Γ ω)) (snd m)))

------------------------------------------------------------------------
-- 2. A free unknown with finitely many elements

module _ (F : Free) (es : Every Elem) (same : (Γ : Cxt) → Discrete (Val Γ)) where
  open Read (free-read F)

  -- The elements that `Q` allows above `ρ`. They are elements, and carry no proof of `Q`.
  values : (Γ : Cxt) {Q : Val (Γ ▹) → Set} → ((ω : Val (Γ ▹)) → Dec (Q ω)) → Val Γ → List Elem
  values Γ q? ρ = each (list es) λ a → keep (q? (add Γ ρ a)) a

  free-children : (Γ : Cxt) {Q : Val (Γ ▹) → Set} → ((ω : Val (Γ ▹)) → Dec (Q ω)) → (ρ : Val Γ) → Children Γ Q ρ
  free-children Γ {Q} q? ρ = record { rows = each (list es) f ; members = at ; single = each-once (list es) f (newest Γ) came (once es) λ a → keep-once (same (Γ ▹)) (q? (add Γ ρ a)) (add Γ ρ a) }
    where
    f = λ a → keep (q? (add Γ ρ a)) (add Γ ρ a)
    came : (a : Elem) (ω : Val (Γ ▹)) → ω ∈ f a → newest Γ ω ≡ a
    came a ω m = trans (cong (newest Γ) (sym (snd (keep-out (q? (add Γ ρ a)) m)))) (newest-add Γ ρ a)
    at : (ω : Val (Γ ▹)) → (ω ∈ each (list es) f) ⇔ (Q ω × (restrict Γ ω ≡ ρ))
    at ω = (λ m → let a , _ , k = to (∈-each (list es) f) m ; q , e = keep-out (q? (add Γ ρ a)) k in
             subst Q e q , trans (cong (restrict Γ) (sym e)) (restrict-add Γ ρ a))
         , λ { (q , refl) → from (∈-each (list es) f) (newest Γ ω , all es (newest Γ ω) ,
             keep-in (q? (add Γ ρ (newest Γ ω))) (subst Q (sym (rebuilt Γ ω)) q) (rebuilt Γ ω)) }

  -- There are as many such rows as allowed elements.
  children-values : (Γ : Cxt) {Q : Val (Γ ▹) → Set} (q? : (ω : Val (Γ ▹)) → Dec (Q ω)) (ρ : Val Γ)
                  → number (free-children Γ q? ρ) ≡ size (values Γ q? ρ)
  children-values Γ q? ρ = go (list es)
    where
    alike : {P : Set} (d : Dec P) {A B : Set} {a : A} {b : B} → size (keep d a) ≡ size (keep d b)
    alike (yes _) = refl
    alike (no _)  = refl
    go : (as : List Elem) → size (each as λ a → keep (q? (add Γ ρ a)) (add Γ ρ a)) ≡ size (each as λ a → keep (q? (add Γ ρ a)) a)
    go []       = refl
    go (a ∷ as) = trans (size-++ (keep (q? (add Γ ρ a)) (add Γ ρ a)) _)
      (trans (trans (cong (_+ _) (alike (q? (add Γ ρ a)))) (cong (_ +_) (go as))) (sym (size-++ (keep (q? (add Γ ρ a)) a) _)))

  -- A fresh unknown multiplies by the number of elements, whatever the solver.
  fresh-count : (Γ : Cxt) (σ : Store Γ) {n : Nat} → Counts S D Γ σ n → Counts S D (Γ ▹) (fresh Γ σ) (n * size (list es))
  fresh-count Γ σ = factor (fresh-extends Γ σ) (free-children Γ λ _ → yes tt) λ ρ _ → trans (children-values Γ (λ _ → yes tt) ρ) (go (list es))
    where
    go : (as : List Elem) → size (each as λ a → keep (yes tt) a) ≡ size as
    go []       = refl
    go (_ ∷ as) = cong suc (go as)

  -- A constraint told next gives a sum, with a term for each member.
  told-count : (Γ : Cxt) (σ : Store Γ) (c : Con (Γ ▹)) (sat? : (ω : Val (Γ ▹)) → Dec (Sat (Γ ▹) ω c))
             → (xs : List (Val Γ)) → Lists S D Γ σ xs → Once xs
             → Counts S D (Γ ▹) (tell (Γ ▹) (fresh Γ σ) c) (total (λ ρ → size (values Γ sat? ρ)) xs)
  told-count Γ σ c sat? xs l o = let ys , l′ , o′ , e = sum-count (tell-extends Γ σ c) (free-children Γ sat?) xs l o in
    ys , l′ , o′ , trans e (total-same _ _ xs λ ρ _ → children-values Γ sat? ρ)

  -- It is a product if it allows equally many elements above every member: one for a
  -- forced unknown, none for an impossible one.
  told-factor : (Γ : Cxt) (σ : Store Γ) (c : Con (Γ ▹)) (sat? : (ω : Val (Γ ▹)) → Dec (Sat (Γ ▹) ω c)) {n k : Nat}
              → ((ρ : Val Γ) → In Γ ρ σ → size (values Γ sat? ρ) ≡ k)
              → Counts S D Γ σ n → Counts S D (Γ ▹) (tell (Γ ▹) (fresh Γ σ) c) (n * k)
  told-factor Γ σ c sat? h = factor (tell-extends Γ σ c) (free-children Γ sat?) λ ρ i → trans (children-values Γ sat? ρ) (h ρ i)

------------------------------------------------------------------------
-- 3. Hiding again. These hold in every space, free or not.

-- What stays possible is what had an allowed child, however many.
hide-extends : (Γ : Cxt) (σ : Store Γ) (τ : Store (Γ ▹)) (Q : Val (Γ ▹) → Set) → Extends Γ σ τ Q
             → (ρ : Val Γ) → In Γ ρ (hide Γ τ) ⇔ (In Γ ρ σ × Above S Γ Q ρ)
hide-extends Γ σ τ Q ext ρ =
  (λ m → let ω , i , e = fst (hide-law Γ τ ρ) m ; j , q = fst (ext ω) i in subst (λ ρ → In Γ ρ σ) e j , ω , q , e) ,
  λ { (i , ω , q , e) → snd (hide-law Γ τ ρ) (ω , snd (ext ω) (subst (λ ρ → In Γ ρ σ) (sym e) i , q) , e) }

-- So if every member keeps a child, hiding gives the old members and the old number.
hide-count : (Γ : Cxt) (σ : Store Γ) (τ : Store (Γ ▹)) (Q : Val (Γ ▹) → Set) → Extends Γ σ τ Q
           → ((ρ : Val Γ) → In Γ ρ σ → Above S Γ Q ρ) → {n : Nat} → Counts S D Γ σ n → Counts S D Γ (hide Γ τ) n
hide-count Γ σ τ Q ext some (xs , l , o , e) =
  xs , (λ ρ → let f , g = hide-extends Γ σ τ Q ext ρ in
    (λ m → let i = fst (l ρ) m in g (i , some ρ i)) , λ m → snd (l ρ) (fst (f m))) , o , e

-- And one of the two is empty exactly when the other is.
hide-zero : (Γ : Cxt) (τ : Store (Γ ▹)) → Counts S D (Γ ▹) τ zero ⇔ Counts S D Γ (hide Γ τ) zero
hide-zero Γ τ =
  (λ c → [] , (λ ρ → (λ ()) , λ m → let ω , i , _ = fst (hide-law Γ τ ρ) m in zero-is-empty S D (Γ ▹) τ c ω i) , (λ _ ()) , refl) ,
  λ c → [] , (λ ω → (λ ()) , λ i → zero-is-empty S D Γ (hide Γ τ) c (restrict Γ ω) (snd (hide-law Γ τ (restrict Γ ω)) (ω , i , refl))) , (λ _ ()) , refl
