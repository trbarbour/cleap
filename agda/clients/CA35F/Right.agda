{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35F, the theorems. What is kept of a solved block shows the same tuples as the block, one for each row of its free bits
-- (`Faithful`). So the other block, restricted to it, has as many rows as both blocks have tuples in common (`count-right`). For three
-- solved blocks and a fourth one that is the number of the fresh join of all four (`fourth-right`).
module CA35F.Right where

open import Kics.Base
open import Kics.Bag using (Discrete ; unique ; sym ; trans ; cong ; subst)
open import CA13H.Language using (Val ; Var ; look ; _is_ ; _≐_ ; _≢_ ; Sat ; All ; _⇔_)
open import CA13H.Store using (Form ; Store ; val ; top ; lower ; xor ; not ; solve ; solve-exact ; Exact)
open import CA15C.Finite using (Once ; size ; inl≢inr ; inr-same ; val-discrete)
open import CA15D.Exact using (rest)
open import CA15D.Rows using (Row ; read ; map)
open import CA18C.Exact using (beside ; top-part ; top-beside ; look-top)
open import CA19D.Counts using (look-skip)
open import CA21J.Tuples using (Selection ; picked)
open import CA24K.Classes using (as-row ; older ; mentions ; classes)
open import CA24K.Image using (nought ; as-row-read ; older-read) renaming (Shows to Store-shows)
open import CA27F.Exact using (Shows ; joint-exact ; all-moved ; picked-moved ; all-++ ; rest-beside ; Lists ; shown ; shown-lists ; tuples-right)
open import CA27F.Union using (Block ; block ; joint ; tuples ; moved ; power-of) renaming (older to of-free ; newer to of-block)
open import CA35F.Solved

private variable
  A B : Set
  j   : Nat

-- The tuple of a row of the free bits
tuple-at : (S : Solved j) → Val (free S) → Val j
tuple-at {j} S ρ = read (free S) j (shows S) ρ

Shown-by : Solved j → Val j → Set
Shown-by S v = Σ (Val (free S)) λ ρ → tuple-at S ρ ≡ v

record Faithful (a : Block j) (S : Solved j) : Set where
  field
    same-tuples : (v : Val j) → Shows a v ⇔ Shown-by S v
    one-row     : (ρ ρ′ : Val (free S)) → tuple-at S ρ ≡ tuple-at S ρ′ → ρ ≡ ρ′
open Faithful public

private
  pair : {u v : Val j} {a b : Bool} → u ≡ v → a ≡ b → _≡_ {A = Val (suc j)} (u , a) (v , b)
  pair refl refl = refl

  firsts : {u v : Val j} {a b : Bool} → _≡_ {A = Val (suc j)} (u , a) (v , b) → u ≡ v
  firsts {j} e = cong (λ (p : Val (suc j)) → fst p) e

  lasts : {u v : Val j} {a b : Bool} → _≡_ {A = Val (suc j)} (u , a) (v , b) → a ≡ b
  lasts {j} e = cong (λ (p : Val (suc j)) → snd p) e

  both-bits : (p a b : Bool) → xor p a ≡ xor p b → a ≡ b
  both-bits false a     b     e = e
  both-bits true  true  true  e = refl
  both-bits true  false false e = refl
  both-bits true  true  false ()
  both-bits true  false true  ()

  from-⇔ : {P Q : Set} → P ⇔ Q → P → Q
  from-⇔ = fst

------------------------------------------------------------------------
-- 1. One more free bit

-- The positions are read in the names and in the free bits alike.
more-read : (w c j : Nat) (r : Row (suc w) j) (q : Row c j) (ω : Val w) (ρ : Val c) (b : Bool) →
            read c j q ρ ≡ read w j (older w j nought r) ω → read (suc c) j (more-shown w c j r q) (ρ , b) ≡ read (suc w) j r (ω , b)
more-read w c zero    r       q       ω ρ b e = refl
more-read w c (suc j) (r , f) (q , g) ω ρ b e = pair (more-read w c j r q ω ρ b (firsts e)) (one f g (lasts e))
  where
  one : (f : Form (suc w)) (g : Form c) → val c ρ g ≡ val w ω (lower w nought (top w f)) → val (suc c) (ρ , b) (one-more (top w f) g) ≡ val (suc w) (ω , b) f
  one (p , just (inl _)) g             e = refl
  one (p , nothing)      (_ , nothing) e = e
  one (p , nothing)      (_ , just _)  e = e
  one (p , just (inr x)) (_ , nothing) e = e
  one (p , just (inr x)) (_ , just _)  e = e

private
  -- A position that depends on the new bit tells it.
  tells : (w c j : Nat) (r : Row (suc w) j) (q : Row c j) → mentions w j r ≡ true → (ρ ρ′ : Val c) (b b′ : Bool) →
          read (suc c) j (more-shown w c j r q) (ρ , b) ≡ read (suc c) j (more-shown w c j r q) (ρ′ , b′) → b ≡ b′
  tells w c zero    r                      q       ()
  tells w c (suc j) (r , (p , just (inl _))) (q , g) m ρ ρ′ b b′ e = both-bits p b b′ (lasts e)
  tells w c (suc j) (r , (p , nothing))      (q , g) m ρ ρ′ b b′ e = tells w c j r q m ρ ρ′ b b′ (firsts e)
  tells w c (suc j) (r , (p , just (inr _))) (q , g) m ρ ρ′ b b′ e = tells w c j r q m ρ ρ′ b b′ (firsts e)

  -- The other positions show what they showed. One that depends on the new bit was fixed before.
  others : (w c j : Nat) (r : Row (suc w) j) (q : Row c j) (ω ω′ : Val w) (ρ ρ′ : Val c) (b b′ : Bool) →
           read c j q ρ ≡ read w j (older w j nought r) ω → read c j q ρ′ ≡ read w j (older w j nought r) ω′ →
           read (suc c) j (more-shown w c j r q) (ρ , b) ≡ read (suc c) j (more-shown w c j r q) (ρ′ , b′) → read c j q ρ ≡ read c j q ρ′
  others w c zero    r       q       ω ω′ ρ ρ′ b b′ h h′ e = refl
  others w c (suc j) (r , f) (q , g) ω ω′ ρ ρ′ b b′ h h′ e = pair (others w c j r q ω ω′ ρ ρ′ b b′ (firsts h) (firsts h′) (firsts e)) (one f g (lasts h) (lasts h′) (lasts e))
    where
    one : (f : Form (suc w)) (g : Form c) → val c ρ g ≡ val w ω (lower w nought (top w f)) → val c ρ′ g ≡ val w ω′ (lower w nought (top w f)) →
          val (suc c) (ρ , b) (one-more (top w f) g) ≡ val (suc c) (ρ′ , b′) (one-more (top w f) g) → val c ρ g ≡ val c ρ′ g
    one (p , just (inl _)) g             h h′ e = trans h (sym h′)
    one (p , nothing)      (_ , nothing) h h′ e = e
    one (p , nothing)      (_ , just _)  h h′ e = e
    one (p , just (inr x)) (_ , nothing) h h′ e = e
    one (p , just (inr x)) (_ , just _)  h h′ e = e

  -- A name on which no position depends can have any bit.
  unseen : (w j : Nat) (r : Row (suc w) j) → mentions w j r ≡ false → (ω : Val w) (b : Bool) → read w j (older w j nought r) ω ≡ read (suc w) j r (ω , b)
  unseen w zero    r                        m ω b = refl
  unseen w (suc j) (r , (p , just (inl _))) ()
  unseen w (suc j) (r , (p , nothing))      m ω b = pair (unseen w j r m ω b) refl
  unseen w (suc j) (r , (p , just (inr _))) m ω b = pair (unseen w j r m ω b) refl

------------------------------------------------------------------------
-- 2. What is kept of a store

forms-show : (w j : Nat) (σ : Store w) (r : Row w j) (v : Val j) → Store-shows w j σ r v ⇔ Shown-by (forms w j σ r) v
forms-show zero    j σ             r v = (λ { (ω , _ , e) → tt , e }) , λ { (ρ , e) → tt , tt , e }
forms-show (suc w) j (σ , just h)  r v =
    (λ { ((ω , b) , (i , d) , e) → fst (forms-show w j σ (older w j h r) v) (ω , i , trans (older-read w j h r ω b d) e) })
  , λ s → let ω , i , e = snd (forms-show w j σ (older w j h r) v) s in (ω , val w ω h) , (i , refl) , trans (sym (older-read w j h r ω (val w ω h) refl)) e
forms-show (suc w) j (σ , nothing) r v = by (mentions w j r) refl
  where
  S = forms w j σ (older w j nought r)
  before = forms-show w j σ (older w j nought r)
  by : (m : Bool) → mentions w j r ≡ m → Store-shows (suc w) j (σ , nothing) r v ⇔ Shown-by (if-shown m r S) v
  by true  _ = (λ { ((ω , b) , (i , _) , e) → let ρ , f = fst (before _) (ω , i , refl) in (ρ , b) , trans (more-read w (free S) j r (shows S) ω ρ b f) e })
             , λ { ((ρ , b) , e) → let ω , i , f = snd (before _) (ρ , refl) in (ω , b) , (i , tt) , trans (sym (more-read w (free S) j r (shows S) ω ρ b (sym f))) e }
  by false m = (λ { ((ω , b) , (i , _) , e) → fst (before v) (ω , i , trans (unseen w j r m ω b) e) })
             , λ s → let ω , i , e = snd (before v) s in (ω , false) , (i , tt) , trans (sym (unseen w j r m ω false)) e

forms-once : (w j : Nat) (σ : Store w) (r : Row w j) (ρ ρ′ : Val (free (forms w j σ r))) → tuple-at (forms w j σ r) ρ ≡ tuple-at (forms w j σ r) ρ′ → ρ ≡ ρ′
forms-once zero    j σ             r ρ ρ′ e = refl
forms-once (suc w) j (σ , just h)  r        = forms-once w j σ (older w j h r)
forms-once (suc w) j (σ , nothing) r        = by (mentions w j r) refl
  where
  S = forms w j σ (older w j nought r)
  by : (m : Bool) → mentions w j r ≡ m → (ρ ρ′ : Val (free (if-shown m r S))) → tuple-at (if-shown m r S) ρ ≡ tuple-at (if-shown m r S) ρ′ → ρ ≡ ρ′
  by false _ ρ       ρ′        e = forms-once w j σ (older w j nought r) ρ ρ′ e
  by true  m (ρ , b) (ρ′ , b′) e = pair (forms-once w j σ (older w j nought r) ρ ρ′ (others w (free S) j r (shows S) (fst here) (fst there) ρ ρ′ b b′ (sym (snd (snd here))) (sym (snd (snd there))) e))
                                        (tells w (free S) j r (shows S) m ρ ρ′ b b′ e)
    where
    here  = snd (forms-show w j σ (older w j nought r) (tuple-at S ρ)) (ρ , refl)
    there = snd (forms-show w j σ (older w j nought r) (tuple-at S ρ′)) (ρ′ , refl)

forms-free : (w j : Nat) (σ : Store w) (r : Row w j) → free (forms w j σ r) ≡ classes w j σ r
forms-free zero    j σ             r = refl
forms-free (suc w) j (σ , just h)  r = forms-free w j σ (older w j h r)
forms-free (suc w) j (σ , nothing) r = by (mentions w j r)
  where
  by : (m : Bool) → free (if-shown m r (forms w j σ (older w j nought r))) ≡ CA24K.Classes.if-seen m (classes w j σ (older w j nought r))
  by true  = cong suc (forms-free w j σ (older w j nought r))
  by false = forms-free w j σ (older w j nought r)

------------------------------------------------------------------------
-- 3. A solved block

-- With no result the block shows nothing.
Solves : Block j → Maybe (Solved j) → Set
Solves a nothing  = (v : Val _) → Shows a v → ⊥
Solves a (just S) = Faithful a S

solve-right : (a : Block j) → Solves a (solve-block a)
solve-right {j} a@(block w s ds) = by (solve w ds) refl
  where
  exact : (r : Maybe (Store w)) → solve w ds ≡ r → Exact w r (λ θ → All w θ ds)
  exact r e = subst (λ r → Exact w r (λ θ → All w θ ds)) e (solve-exact w ds)
  by : (r : Maybe (Store w)) → solve w ds ≡ r → Solves a (kept w j s r)
  by nothing  e = λ { v (θ , all , _) → exact nothing e θ all }
  by (just σ) e = record
    { same-tuples = λ v → (λ { (θ , all , f) → fst (forms-show w j σ (as-row w j s) v) (θ , snd (exact (just σ) e θ) all , trans (as-row-read w j s θ) f) })
                        , λ t → let θ , i , f = snd (forms-show w j σ (as-row w j s) v) t in θ , fst (exact (just σ) e θ) i , trans (sym (as-row-read w j s θ)) f
    ; one-row     = forms-once w j σ (as-row w j s) }

-- And its number comes with it.
number-right : (a : Block j) → number-of (solve-block a) ≡ tuples a
number-right {j} (block w s ds) with solve w ds
... | nothing = refl
... | just σ  = cong power-of (forms-free w j σ (as-row w j s))

------------------------------------------------------------------------
-- 4. Another block, restricted

private
  link-means : (c w : Nat) (f : Form c) (x : Var w) (ψ : Val (w + c)) → Sat (w + c) ψ (link {c} {w} f x) ⇔ (look w (top-part c w ψ) x ≡ val c (rest w c ψ) f)
  link-means c w (p , nothing) x ψ = (λ e → trans (sym (look-top c w x ψ)) e) , λ e → trans (look-top c w x ψ) e
  link-means c w (false , just k) x ψ = (λ e → trans (sym (look-top c w x ψ)) (trans e (look-skip w ψ k))) , λ e → trans (look-top c w x ψ) (trans e (sym (look-skip w ψ k)))
  link-means c w (true , just k) x ψ = (λ n → differ _ _ λ e → n (trans (look-top c w x ψ) (trans e (sym (look-skip w ψ k)))))
                                     , λ e n → no-not _ (trans (sym e) (trans (sym (look-top c w x ψ)) (trans n (look-skip w ψ k))))
    where
    differ : (a b : Bool) → (a ≡ b → ⊥) → a ≡ not b
    differ true  true  h = ⊥-elim (h refl)
    differ true  false h = refl
    differ false true  h = refl
    differ false false h = ⊥-elim (h refl)
    no-not : (b : Bool) → not b ≡ b → ⊥
    no-not true  ()
    no-not false ()

  links-mean : (c w j : Nat) (r : Row c j) (s : Selection w j) (ψ : Val (w + c)) → All (w + c) ψ (links c w j r s) ⇔ (picked w j s (top-part c w ψ) ≡ read c j r (rest w c ψ))
  links-mean c w zero    r       s       ψ = (λ _ → refl) , λ _ → tt
  links-mean c w (suc j) (r , f) (s , x) ψ = (λ (l , ls) → pair (fst (links-mean c w j r s ψ) ls) (fst (link-means c w f x ψ) l))
                                           , λ e → snd (link-means c w f x ψ) (lasts e) , snd (links-mean c w j r s ψ) (firsts e)

  each-picked : (c : Nat) (ρ : Val c) → picked c c (each-name c) ρ ≡ ρ
  each-picked zero    ρ       = refl
  each-picked (suc c) (ρ , b) = pair (trans (picked-moved inr (ρ , b) ρ (λ _ → refl) c (each-name c)) (each-picked c ρ)) refl

restricted-shows : (S : Solved j) (e : Block j) (ρ : Val (free S)) → Shows (restricted S e) ρ ⇔ Shows e (tuple-at S ρ)
restricted-shows {j} S@(solved c r) (block w s ds) ρ = to , from
  where
  old : (ψ : Val (w + c)) → picked (w + c) c (moved (of-free c w) c (each-name c)) ψ ≡ rest w c ψ
  old ψ = trans (picked-moved (of-free c w) ψ (rest w c ψ) (look-skip w ψ) c (each-name c)) (each-picked c (rest w c ψ))
  to : Shows (restricted S (block w s ds)) ρ → Shows (block w s ds) (tuple-at S ρ)
  to (ψ , all , e) = let ls , rs = fst (all-++ (w + c) ψ (links c w j r s) _) all in
    top-part c w ψ , fst (all-moved (of-block c w) ψ _ (λ x → look-top c w x ψ) ds) rs , trans (fst (links-mean c w j r s ψ) ls) (cong (read c j r) (trans (sym (old ψ)) e))
  from : Shows (block w s ds) (tuple-at S ρ) → Shows (restricted S (block w s ds)) ρ
  from (θ , all , e) = ψ , snd (all-++ (w + c) ψ (links c w j r s) _)
      ( snd (links-mean c w j r s ψ) (trans (cong (picked w j s) (top-beside c w θ ρ)) (trans e (cong (read c j r) (sym (rest-beside c w θ ρ)))))
      , snd (all-moved (of-block c w) ψ θ (λ x → trans (look-top c w x ψ) (cong (λ θ → look w θ x) (top-beside c w θ ρ))) ds) all)
    , trans (old ψ) (rest-beside c w θ ρ)
    where
    ψ = beside c w θ ρ

private
  in-map : (g : A → B) (xs : List A) {y : B} → y ∈ map g xs → Σ A λ x → (x ∈ xs) × (g x ≡ y)
  in-map g (x ∷ xs) (inl e) = x , inl refl , e
  in-map g (x ∷ xs) (inr m) = let z , i , e = in-map g xs m in z , inr i , e

  to-map : (g : A → B) (xs : List A) {x : A} → x ∈ xs → g x ∈ map g xs
  to-map g (x ∷ xs) (inl e) = inl (cong g e)
  to-map g (x ∷ xs) (inr m) = inr (to-map g xs m)

  map-once : Discrete B → (g : A → B) → ((x y : A) → g x ≡ g y → x ≡ y) → (xs : List A) → Once xs → Once (map g xs)
  map-once d g i (x ∷ xs) o y (inl e) (inl f) = cong inl (unique d e f)
  map-once d g i (x ∷ xs) o y (inl e) (inr m) = let z , k , f = in-map g xs m in ⊥-elim (inl≢inr (o z (inl (i x z (trans e (sym f)))) (inr k)))
  map-once d g i (x ∷ xs) o y (inr m) (inl e) = let z , k , f = in-map g xs m in ⊥-elim (inl≢inr (o z (inl (i x z (trans e (sym f)))) (inr k)))
  map-once d g i (x ∷ xs) o y (inr p) (inr q) = cong inr (map-once d g i xs (λ a p q → inr-same (o a (inr p) (inr q))) y p q)

  size-map : (g : A → B) (xs : List A) → size (map g xs) ≡ size xs
  size-map g []       = refl
  size-map g (_ ∷ xs) = cong suc (size-map g xs)

-- The restricted block has as many rows as the two blocks have tuples in common.
count-right : (a : Block j) (S : Solved j) → Faithful a S → (e : Block j) → tuples (restricted S e) ≡ tuples (joint a e)
count-right {j} a S h e = trans (sym (tuples-right (restricted S e) rows (shown-lists (restricted S e)))) (trans (sym (size-map (tuple-at S) rows)) (tuples-right (joint a e) (map (tuple-at S) rows) all))
  where
  rows : List (Val (free S))
  rows = shown (restricted S e)
  once = fst (shown-lists (restricted S e))
  in-rows = snd (shown-lists (restricted S e))
  all : Lists (Shows (joint a e)) (map (tuple-at S) rows)
  all = map-once (val-discrete j) (tuple-at S) (one-row h) rows once , λ v →
      (λ m → let ρ , i , f = in-map (tuple-at S) rows m in snd (joint-exact a e v) (snd (same-tuples h v) (ρ , f) , subst (Shows e) f (fst (restricted-shows S e ρ) (fst (in-rows ρ) i))))
    , λ t → let p , q = fst (joint-exact a e v) t ; ρ , f = fst (same-tuples h v) p in
            subst (_∈ map (tuple-at S) rows) f (to-map (tuple-at S) rows (snd (in-rows ρ) (snd (restricted-shows S e ρ) (subst (Shows e) (sym f) q))))

------------------------------------------------------------------------
-- 5. The fourth intersection from three solved blocks

fourth-right : (a : Block j) (e : Block j) → with-solved (solve-block a) e ≡ tuples (joint a e)
fourth-right a e = by (solve-block a) (solve-right a)
  where
  by : (r : Maybe (Solved _)) → Solves a r → with-solved r e ≡ tuples (joint a e)
  by nothing  no = none (shown (joint a e)) (shown-lists (joint a e)) (tuples-right (joint a e) (shown (joint a e)) (shown-lists (joint a e)))
    where
    none : (vs : List (Val _)) → Lists (Shows (joint a e)) vs → size vs ≡ tuples (joint a e) → 0 ≡ tuples (joint a e)
    none []       _       n = n
    none (v ∷ vs) (_ , h) _ = ⊥-elim (no v (fst (fst (joint-exact a e v) (fst (h v) (inl refl)))))
  by (just S) h = count-right a S h e
