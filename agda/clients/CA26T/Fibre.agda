{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26T: all possible tuples of a selection have equally many rows of the store. The free
-- names that the selection doesn't depend on are 2 to their number for each of them.
module CA26T.Fibre where

open import Kics.Base
open import Kics.Bag using (Dec ; yes ; no ; sym ; trans ; cong ; subst ; each ; ∈-each ; to)
open import CA13H.Brute using (both-bits)
open import CA13H.Language using (Val ; look ; _⇔_)
open import CA13H.Store using (Form ; Store ; In ; val ; top ; lower ; xor ; not)
open import CA13H.Enumerate using (listed ; extend)
open import CA15B.Count using (tally ; tally-same ; twice^)
open import CA15C.Finite using (Once ; val-discrete ; inl≢inr ; inr-same)
open import CA15D.Rows using (Row ; read)
import CA15D.Rows
open import CA24K.Classes using (older ; mentions ; speaks)
open import CA26T.Prefixes using (unless-seen ; hidden)
open import CA24K.Image

known : {A : Set} → Dec A → Bool
known (yes _) = true
known (no _)  = false

is : (j : Nat) → Val j → Val j → Bool
is j v u = known (val-discrete j u v)

-- The rows of the store that show v
fibre : (w j : Nat) → Store w → Row w j → Val j → Nat
fibre w j σ r v = tally (λ ω → is j v (read w j r ω)) (listed w σ)

private
  one-later : (a b : Nat) → a + suc b ≡ suc (a + b)
  one-later zero    b = refl
  one-later (suc a) b = cong suc (one-later a b)

  pair : {j : Nat} {u v : Val j} {a b : Bool} → u ≡ v → a ≡ b → _≡_ {A = Val (suc j)} (u , a) (v , b)
  pair refl refl = refl

  known-⇔ : {A B : Set} (a : Dec A) (b : Dec B) → A ⇔ B → known a ≡ known b
  known-⇔ (yes a) (yes b) h = refl
  known-⇔ (yes a) (no b)  h = ⊥-elim (b (fst h a))
  known-⇔ (no a)  (yes b) h = ⊥-elim (a (snd h b))
  known-⇔ (no a)  (no b)  h = refl

  -- Turning is its own inverse.
  xor-back : (p b : Bool) → xor p (xor p b) ≡ b
  xor-back true  true  = refl
  xor-back true  false = refl
  xor-back false b     = refl

  turned-back : (w j : Nat) (r : Row (suc w) j) (v : Val j) → turned w j r (turned w j r v) ≡ v
  turned-back w zero    r       v       = refl
  turned-back w (suc j) (r , f) (v , b) = pair (turned-back w j r v) (xor-back (speaks w (top w f)) b)

  turned-read : (w j : Nat) (r : Row (suc w) j) (ω : Val w) → turned w j r (read w j (older w j nought r) ω) ≡ read (suc w) j r (ω , true)
  turned-read w zero    r       ω = refl
  turned-read w (suc j) (r , f) ω = pair (turned-read w j r ω) (one f)
    where
    one : (f : Form (suc w)) → xor (speaks w (top w f)) (val w ω (lower w nought (top w f))) ≡ val (suc w) (ω , true) f
    one (p     , nothing)      = refl
    one (true  , just (inl _)) = refl
    one (false , just (inl _)) = refl
    one (p     , just (inr x)) = refl

  -- Two bits for a free name: each row of the older names twice
  split : {w : Nat} (p : Val (suc w) → Bool) (xs : List (Val w)) → tally p (each xs both-bits) ≡ tally (λ ω → p (ω , false)) xs + tally (λ ω → p (ω , true)) xs
  split p []       = refl
  split p (ω ∷ xs) with p (ω , false) | p (ω , true)
  ... | true  | true  = cong suc (trans (cong suc (split p xs)) (sym (one-later (tally (λ ω → p (ω , false)) xs) _)))
  ... | true  | false = cong suc (split p xs)
  ... | false | true  = trans (cong suc (split p xs)) (sym (one-later (tally (λ ω → p (ω , false)) xs) _))
  ... | false | false = split p xs

  along : {w : Nat} (h : Form w) (p : Val (suc w) → Bool) (xs : List (Val w)) → tally p (each xs (extend w (just h))) ≡ tally (λ ω → p (ω , val w ω h)) xs
  along h p []       = refl
  along {w} h p (ω ∷ xs) with p (ω , val w ω h)
  ... | true  = cong suc (along h p xs)
  ... | false = along h p xs

  none : {A : Set} (p : A → Bool) (xs : List A) → ((x : A) → x ∈ xs → p x ≡ true → ⊥) → tally p xs ≡ 0
  none p []       h = refl
  none p (x ∷ xs) h with p x | h x (inl refl)
  ... | true  | f = ⊥-elim (f refl)
  ... | false | _ = none p xs λ y m → h y (inr m)

  is-true : (j : Nat) (v u : Val j) → is j v u ≡ true → u ≡ v
  is-true j v u e with val-discrete j u v
  is-true j v u e  | yes p = p
  is-true j v u () | no _

  in-store : (w : Nat) (σ : Store w) (ω : Val w) → ω ∈ listed w σ → In w ω σ
  in-store zero    σ             ω m = tt
  in-store (suc w) (σ , just h)  ω m = by (to (∈-each (listed w σ) (extend w (just h))) m)
    where
    by : (Σ (Val w) λ ω′ → (ω′ ∈ listed w σ) × (ω ∈ extend w (just h) ω′)) → In (suc w) ω (σ , just h)
    by (ω′ , l , inl refl) = in-store w σ ω′ l , refl
  in-store (suc w) (σ , nothing) ω m = by (to (∈-each (listed w σ) both-bits) m)
    where
    by : (Σ (Val w) λ ω′ → (ω′ ∈ listed w σ) × (ω ∈ both-bits ω′)) → In (suc w) ω (σ , nothing)
    by (ω′ , l , inl refl)       = in-store w σ ω′ l , tt
    by (ω′ , l , inr (inl refl)) = in-store w σ ω′ l , tt

  two-places : {A : Set} (xs ys : List A) {x : A} (m : x ∈ xs) (l : x ∈ ys) → ∈-++ˡ xs {ys} m ≡ ∈-++ʳ xs l → ⊥
  two-places (x ∷ xs) ys (inl _) l e = inl≢inr e
  two-places (x ∷ xs) ys (inr m) l e = two-places xs ys m l (inr-same e)

  no-turn : (w j : Nat) (r : Row (suc w) j) → mentions w j r ≡ false → (v : Val j) → turned w j r v ≡ v
  no-turn w zero    r       e v       = refl
  no-turn w (suc j) (r , f) e (v , b) = by (speaks w (top w f)) refl e
    where
    by : (c : Bool) → speaks w (top w f) ≡ c → (c || mentions w j r) ≡ false → turned w (suc j) (r , f) (v , b) ≡ (v , b)
    by false d e = pair (no-turn w j r e v) (cong (λ c → xor c b) d)
    by true  d ()

  in-map : {A B : Set} (g : A → B) (xs : List A) {y : B} → y ∈ CA15D.Rows.map g xs → Σ A λ x → (x ∈ xs) × (g x ≡ y)
  in-map g (x ∷ xs) (inl e) = x , inl refl , e
  in-map g (x ∷ xs) (inr m) = let z , i , e = in-map g xs m in z , inr i , e

  to-map : {A B : Set} (g : A → B) (xs : List A) {x : A} → x ∈ xs → g x ∈ CA15D.Rows.map g xs
  to-map g (x ∷ xs) (inl e) = inl (cong g e)
  to-map g (x ∷ xs) (inr m) = inr (to-map g xs m)

-- A tuple that no row shows has no fibre.
impossible : (w j : Nat) (σ : Store w) (r : Row w j) (v : Val j) → (v ∈ image w j σ r → ⊥) → fibre w j σ r v ≡ 0
impossible w j σ r v n = none _ (listed w σ) λ ω m e → n (snd (image-exact w j σ r v) (ω , in-store w σ ω m , is-true j v _ e))

private
  -- With a free name the rows below are asked for v and for v turned.
  two-fibres : (w j : Nat) (σ : Store w) (r : Row (suc w) j) (v : Val j)
             → fibre (suc w) j (σ , nothing) r v ≡ fibre w j σ (older w j nought r) v + fibre w j σ (older w j nought r) (turned w j r v)
  two-fibres w j σ r v = trans (split _ (listed w σ)) (add
    (tally-same _ _ (listed w σ) λ {ω} _ → cong (is j v) (sym (older-read w j nought r ω false refl)))
    (tally-same _ _ (listed w σ) λ {ω} _ → known-⇔ _ _
      ((λ e → trans (sym (turned-back w j r _)) (cong (turned w j r) (trans (turned-read w j r ω) e)))
      , λ e → trans (sym (turned-read w j r ω)) (trans (cong (turned w j r) e) (turned-back w j r v)))))
    where
    add : {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
    add refl refl = refl

-- Every possible tuple has the same number of rows.
uniform : (w j : Nat) (σ : Store w) (r : Row w j) (v : Val j) → v ∈ image w j σ r → fibre w j σ r v ≡ twice^ (hidden w j σ r)
uniform zero j σ r v (inl e) with val-discrete j (read zero j r tt) v
... | yes _ = refl
... | no n  = ⊥-elim (n e)
uniform (suc w) j (σ , just h) r v m = trans (along h _ (listed w σ))
  (trans (tally-same _ _ (listed w σ) λ {ω} _ → cong (is j v) (sym (older-read w j h r ω (val w ω h) refl))) (uniform w j σ (older w j h r) v m))
uniform (suc w) j (σ , nothing) r v = by (mentions w j r) refl
  where
  o  = older w j nought r
  im = image w j σ o
  c  = hidden w j σ o
  by : (b : Bool) → mentions w j r ≡ b → v ∈ both-halves b (turned w j r) im → fibre (suc w) j (σ , nothing) r v ≡ twice^ (unless-seen b c)
  by b e m = trans (two-fibres w j σ r v) (go b e m)
    where
    go : (b : Bool) → mentions w j r ≡ b → v ∈ both-halves b (turned w j r) im → fibre w j σ o v + fibre w j σ o (turned w j r v) ≡ twice^ (unless-seen b c)
    go false e m = trans (cong (λ u → fibre w j σ o v + fibre w j σ o u) (no-turn w j r e v)) (cong (λ k → k + k) (uniform w j σ o v m))
    go true  e m = side (∈-++⁻ im m)
      where
      once : Once (im ++ CA15D.Rows.map (turned w j r) im)
      once = subst (λ b → Once (both-halves b (turned w j r) im)) e (image-once (suc w) j (σ , nothing) r)
      -- Not both of a tuple and its turned one are below.
      apart : (u : Val j) → u ∈ im → turned w j r u ∈ im → ⊥
      apart u p q = two-places im _ p t (once u (∈-++ˡ im p) (∈-++ʳ im t))
        where t = subst (_∈ CA15D.Rows.map (turned w j r) im) (turned-back w j r u) (to-map (turned w j r) im q)
      zero-right : (a : Nat) → a + 0 ≡ a
      zero-right zero    = refl
      zero-right (suc a) = cong suc (zero-right a)
      side : (v ∈ im) ⊎ (v ∈ CA15D.Rows.map (turned w j r) im) → fibre w j σ o v + fibre w j σ o (turned w j r v) ≡ twice^ c
      side (inl p) = trans (cong (fibre w j σ o v +_) (impossible w j σ o (turned w j r v) (apart v p))) (trans (zero-right _) (uniform w j σ o v p))
      side (inr q) = trans (cong (_+ fibre w j σ o (turned w j r v)) (impossible w j σ o v (λ p → apart v p t))) (uniform w j σ o (turned w j r v) t)
        where
        t : turned w j r v ∈ im
        t = let u , l , e = in-map (turned w j r) im q in subst (_∈ im) (trans (sym (turned-back w j r u)) (cong (turned w j r) e)) l
