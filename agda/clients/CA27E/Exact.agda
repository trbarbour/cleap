{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27E, the theorems, for all conditions and selections. A tuple that some row shows and a
-- bit for each hidden name are the same thing as a row that satisfies the conditions: `extension`
-- and `choices` are inverse to each other, both ways.
module CA27E.Exact where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst ; ∈-each ; to ; from)
open import CA13H.Brute using (every ; both-bits)
open import CA13H.Enumerate using (models)
open import CA13H.Language using (Val ; Problem ; All ; look ; _⇔_)
open import CA13H.Store using (Form ; Store ; In ; val ; top ; lower ; xor ; not ; solve ; Exact ; solve-exact)
open import CA15B.Count using (twice^)
open import CA15C.Finite using (size)
open import CA15D.Rows using (Row ; read ; map)
open import CA18H.Lists using (total)
open import CA21J.Tuples using (Selection ; picked)
open import CA24K.Classes using (as-row ; older ; mentions ; speaks ; classes ; if-seen)
open import CA24K.Exact using (Attainable)
open import CA24K.Image using (nought ; turned ; Shows ; as-row-read ; older-read)
open import CA27E.Extend

private
  pair : {j : Nat} {u v : Val j} {a b : Bool} → u ≡ v → a ≡ b → _≡_ {A = Val (suc j)} (u , a) (v , b)
  pair refl refl = refl

  xor-back : (p b : Bool) → xor p (xor p b) ≡ b
  xor-back true  true  = refl
  xor-back true  false = refl
  xor-back false b     = refl

------------------------------------------------------------------------
-- 1. The newest name, if it is free

  turned-back : (w j : Nat) (r : Row (suc w) j) (v : Val j) → turned w j r (turned w j r v) ≡ v
  turned-back w zero    r       v       = refl
  turned-back w (suc j) (r , f) (v , b) = pair (turned-back w j r v) (xor-back (speaks w (top w f)) b)

  turn-twice : (b : Bool) (w j : Nat) (r : Row (suc w) j) (v : Val j) → turn-if b w j r (turn-if b w j r v) ≡ v
  turn-twice true  w j r v = turned-back w j r v
  turn-twice false w j r v = refl

  -- A row's tuple, from the tuple that it would have with `false` there
  turned-read : (w j : Nat) (r : Row (suc w) j) (ω : Val w) (b : Bool) → read (suc w) j r (ω , b) ≡ turn-if b w j r (read w j (older w j nought r) ω)
  turned-read w j r ω false = sym (older-read w j nought r ω false refl)
  turned-read w j r ω true  = sym (go j r)
    where
    one : (f : Form (suc w)) → xor (speaks w (top w f)) (val w ω (lower w nought (top w f))) ≡ val (suc w) (ω , true) f
    one (p     , nothing)      = refl
    one (true  , just (inl _)) = refl
    one (false , just (inl _)) = refl
    one (p     , just (inr x)) = refl
    go : (j : Nat) (r : Row (suc w) j) → turned w j r (read w j (older w j nought r) ω) ≡ read (suc w) j r (ω , true)
    go zero    r       = refl
    go (suc j) (r , f) = pair (go j r) (one f)

  -- If no coordinate depends on it, its bit changes nothing.
  unseen : (b : Bool) (w j : Nat) (r : Row (suc w) j) → mentions w j r ≡ false → (v : Val j) → turn-if b w j r v ≡ v
  unseen false w j r e v = refl
  unseen true  w j r e v = go j r e v
    where
    go : (j : Nat) (r : Row (suc w) j) → mentions w j r ≡ false → (v : Val j) → turned w j r v ≡ v
    go zero    r       e v       = refl
    go (suc j) (r , f) e (v , b) = by (speaks w (top w f)) refl e
      where
      by : (c : Bool) → speaks w (top w f) ≡ c → (c || mentions w j r) ≡ false → turned w (suc j) (r , f) (v , b) ≡ (v , b)
      by false d e = pair (go j r e v) (cong (λ c → xor c b) d)
      by true  d ()

  -- If one does, its bit can be read there, also from a negated coordinate.
  bit-read : (w j : Nat) (r : Row (suc w) j) → mentions w j r ≡ true → (ω : Val w) (b : Bool) → shown-bit w j r (read (suc w) j r (ω , b)) ≡ b
  bit-read w (suc j) (r , (p , just (inl _))) e ω b = xor-back p b
  bit-read w (suc j) (r , (p , nothing))      e ω b = bit-read w j r e ω b
  bit-read w (suc j) (r , (p , just (inr _))) e ω b = bit-read w j r e ω b

------------------------------------------------------------------------
-- 2. For a store. The first two hold for EVERY tuple, also one that no row shows.

in-store : (w j : Nat) (σ : Store w) (r : Row w j) (v : Val j) (c : Val (hidden w j σ r)) → In w (extension w j σ r v c) σ
in-store zero    j σ             r v c = tt
in-store (suc w) j (σ , just h)  r v c = in-store w j σ (older w j h r) v c , refl
in-store (suc w) j (σ , nothing) r v c = by (mentions w j r) c
  where
  by : (m : Bool) (c : Val (unless-seen m (hidden w j σ (older w j nought r)))) → In (suc w) (extension′ m w j σ r v c) (σ , nothing)
  by true  c       = in-store w j σ (older w j nought r) (turn-if (shown-bit w j r v) w j r v) c , tt
  by false (c , b) = in-store w j σ (older w j nought r) v c , tt

-- THE FIRST INVERSE LAW: the hidden bits come back.
choices-extension : (w j : Nat) (σ : Store w) (r : Row w j) (v : Val j) (c : Val (hidden w j σ r)) → choices w j σ r (extension w j σ r v c) ≡ c
choices-extension zero    j σ             r v c = refl
choices-extension (suc w) j (σ , just h)  r v c = choices-extension w j σ (older w j h r) v c
choices-extension (suc w) j (σ , nothing) r v c = by (mentions w j r) c
  where
  o = older w j nought r
  by : (m : Bool) (c : Val (unless-seen m (hidden w j σ o))) → choices′ m w j σ r (fst (extension′ m w j σ r v c)) (snd (extension′ m w j σ r v c)) ≡ c
  by true  c       = choices-extension w j σ o (turn-if (shown-bit w j r v) w j r v) c
  by false (c , b) = pair (choices-extension w j σ o v c) refl

-- THE SECOND INVERSE LAW: a row of the store comes back from its tuple and its hidden bits.
extension-choices : (w j : Nat) (σ : Store w) (r : Row w j) (θ : Val w) → In w θ σ → extension w j σ r (read w j r θ) (choices w j σ r θ) ≡ θ
extension-choices zero    j σ             r θ       i       = refl
extension-choices (suc w) j (σ , just h)  r (ω , b) (i , d) =
  trans (cong (with-value h) (trans (cong (λ v → extension w j σ o v (choices w j σ o ω)) (sym (older-read w j h r ω b d))) (extension-choices w j σ o ω i))) (pair refl (sym d))
  where o = older w j h r
extension-choices (suc w) j (σ , nothing) r (ω , b) (i , _) = by (mentions w j r) refl
  where
  o = older w j nought r
  below : extension w j σ o (read w j o ω) (choices w j σ o ω) ≡ ω
  below = extension-choices w j σ o ω i
  by : (m : Bool) → mentions w j r ≡ m → extension′ m w j σ r (read (suc w) j r (ω , b)) (choices′ m w j σ r ω b) ≡ (ω , b)
  by true  e = trans (cong (λ a → seen-bit a w j σ r (read (suc w) j r (ω , b)) (choices w j σ o ω)) (bit-read w j r e ω b))
    (pair (trans (cong (λ v → extension w j σ o v (choices w j σ o ω)) (trans (cong (turn-if b w j r) (turned-read w j r ω b)) (turn-twice b w j r _))) below) refl)
  by false e = pair (trans (cong (λ v → extension w j σ o v (choices w j σ o ω)) (trans (turned-read w j r ω b) (unseen b w j r e _))) below) refl

-- An extension shows the tuple that it was made from, if any row does.
extension-shows : (w j : Nat) (σ : Store w) (r : Row w j) (v : Val j) (c : Val (hidden w j σ r)) → Shows w j σ r v → read w j r (extension w j σ r v c) ≡ v
extension-shows w j σ r v c (θ , i , refl) = go w j σ r θ i c
  where
  go : (w j : Nat) (σ : Store w) (r : Row w j) (θ : Val w) → In w θ σ → (c : Val (hidden w j σ r)) → read w j r (extension w j σ r (read w j r θ) c) ≡ read w j r θ
  go zero    j σ             r θ       i       c = refl
  go (suc w) j (σ , just h)  r (ω , b) (i , d) c =
    trans (cong (λ v → read (suc w) j r (with-value h (extension w j σ o v c))) (sym (older-read w j h r ω b d)))
    (trans (sym (older-read w j h r _ _ refl)) (trans (go w j σ o ω i c) (older-read w j h r ω b d)))
    where o = older w j h r
  go (suc w) j (σ , nothing) r (ω , b) (i , _) c = by (mentions w j r) refl c
    where
    o = older w j nought r
    V = read (suc w) j r (ω , b)
    by : (m : Bool) → mentions w j r ≡ m → (c : Val (unless-seen m (hidden w j σ o))) → read (suc w) j r (extension′ m w j σ r V c) ≡ V
    by true  e c = trans (cong (λ a → read (suc w) j r (seen-bit a w j σ r V c)) (bit-read w j r e ω b)) (trans (turned-read w j r _ b)
      (trans (cong (turn-if b w j r) (trans (cong (λ v → read w j o (extension w j σ o v c)) (trans (cong (turn-if b w j r) (turned-read w j r ω b)) (turn-twice b w j r _))) (go w j σ o ω i c)))
        (sym (turned-read w j r ω b))))
    by false e (c , a) = trans (turned-read w j r _ a) (trans (unseen a w j r e _)
      (trans (cong (λ v → read w j o (extension w j σ o v c)) same) (trans (go w j σ o ω i c) (sym same))))
      where
      same : V ≡ read w j o ω
      same = trans (turned-read w j r ω b) (unseen b w j r e _)

-- So one extension tells whether a tuple is shown at all.
shown-test : (w j : Nat) (σ : Store w) (r : Row w j) (v : Val j) (c : Val (hidden w j σ r)) → (read w j r (extension w j σ r v c) ≡ v) ⇔ Shows w j σ r v
shown-test w j σ r v c = (λ e → extension w j σ r v c , in-store w j σ r v c , e) , extension-shows w j σ r v c

------------------------------------------------------------------------
-- 3. Against the conditions: `ds` are any conditions whose store is `σ`.

module _ (w j : Nat) (s : Selection w j) (ds : Problem w) (σ : Store w) (e : solve w ds ≡ just σ) where

  private
    r = as-row w j s
    H = hidden w j σ r
    stored : (θ : Val w) → All w θ ds ⇔ In w θ σ
    stored θ = let i , a = subst (λ m → Exact w m (λ θ → All w θ ds)) e (solve-exact w ds) θ in a , i
    shows : {v : Val j} → Attainable w j s ds v → Shows w j σ r v
    shows (θ , a , p) = θ , fst (stored θ) a , trans (as-row-read w j s θ) p

  full-row : (v : Val j) (c : Val H) → All w (extension w j σ r v c) ds
  full-row v c = snd (stored _) (in-store w j σ r v c)

  shows-tuple : (v : Val j) → Attainable w j s ds v → (c : Val H) → picked w j s (extension w j σ r v c) ≡ v
  shows-tuple v a c = trans (sym (as-row-read w j s _)) (extension-shows w j σ r v c (shows a))

  row-back : (θ : Val w) → All w θ ds → extension w j σ r (picked w j s θ) (choices w j σ r θ) ≡ θ
  row-back θ a = trans (cong (λ v → extension w j σ r v (choices w j σ r θ)) (sym (as-row-read w j s θ))) (extension-choices w j σ r θ (fst (stored θ) a))

  bits-back : (v : Val j) (c : Val H) → choices w j σ r (extension w j σ r v c) ≡ c
  bits-back = choices-extension w j σ r

  -- Different choices are different rows.
  different : (v : Val j) (c d : Val H) → extension w j σ r v c ≡ extension w j σ r v d → c ≡ d
  different v c d p = trans (sym (bits-back v c)) (trans (cong (choices w j σ r) p) (bits-back v d))

  private
    in-every : (n : Nat) (c : Val n) → c ∈ every n
    in-every zero    c           = inl refl
    in-every (suc n) (c , false) = from (∈-each (every n) both-bits) (c , in-every n c , inl refl)
    in-every (suc n) (c , true)  = from (∈-each (every n) both-bits) (c , in-every n c , inr (inl refl))

    to-map : {A B : Set} (g : A → B) (xs : List A) {x : A} → x ∈ xs → g x ∈ map g xs
    to-map g (x ∷ xs) (inl p) = inl (cong g p)
    to-map g (x ∷ xs) (inr m) = inr (to-map g xs m)

    of-map : {A B : Set} (g : A → B) (xs : List A) {y : B} → y ∈ map g xs → Σ A λ x → g x ≡ y
    of-map g (x ∷ xs) (inl p) = x , p
    of-map g (x ∷ xs) (inr m) = of-map g xs m

  -- The list has exactly the satisfying rows with this tuple.
  extensions-exact : (v : Val j) → Attainable w j s ds v → (θ : Val w) → θ ∈ extensions w j σ r v ⇔ (All w θ ds × (picked w j s θ ≡ v))
  extensions-exact v a θ = (λ m → let c , p = of-map (extension w j σ r v) (every H) m in subst (λ θ → All w θ ds × (picked w j s θ ≡ v)) p (full-row v c , shows-tuple v a c))
    , λ { (b , refl) → subst (_∈ extensions w j σ r v) (row-back θ b) (to-map (extension w j σ r v) (every H) (in-every H (choices w j σ r θ))) }

------------------------------------------------------------------------
-- 4. Two numbers, kept apart: CA24K's for the tuples, and one for the rows of each tuple

private
  add : {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
  add refl refl = refl

  one-later : (a b : Nat) → a + suc b ≡ suc (a + b)
  one-later zero    b = refl
  one-later (suc a) b = cong suc (one-later a b)

  each-twice : {A : Set} (xs : List A) → size (Kics.Bag.each xs both-bits) ≡ size xs + size xs
  each-twice []       = refl
  each-twice (x ∷ xs) = cong suc (trans (cong suc (each-twice xs)) (sym (one-later (size xs) (size xs))))

  every-size : (n : Nat) → size (every n) ≡ twice^ n
  every-size zero    = refl
  every-size (suc n) = trans (each-twice (every n)) (add (every-size n) (every-size n))

  map-size : {A B : Set} (g : A → B) (xs : List A) → size (map g xs) ≡ size xs
  map-size g []       = refl
  map-size g (x ∷ xs) = cong suc (map-size g xs)

-- The same for each tuple
extensions-size : (w j : Nat) (σ : Store w) (r : Row w j) (v : Val j) → size (extensions w j σ r v) ≡ twice^ (hidden w j σ r)
extensions-size w j σ r v = trans (map-size (extension w j σ r v) (every (hidden w j σ r))) (every-size (hidden w j σ r))

-- Together they are all rows of the store. Each free name is counted in one of the two.
all-rows : (w j : Nat) (σ : Store w) (r : Row w j) → models w σ ≡ twice^ (classes w j σ r + hidden w j σ r)
all-rows zero    j σ             r = refl
all-rows (suc w) j (σ , just h)  r = all-rows w j σ (older w j h r)
all-rows (suc w) j (σ , nothing) r = by (mentions w j r)
  where
  C = classes w j σ (older w j nought r)
  H = hidden w j σ (older w j nought r)
  both : models w σ + models w σ ≡ twice^ (suc (C + H))
  both = add (all-rows w j σ (older w j nought r)) (all-rows w j σ (older w j nought r))
  by : (m : Bool) → models w σ + models w σ ≡ twice^ (if-seen m C + unless-seen m H)
  by true  = both
  by false = trans both (cong twice^ (sym (one-later C H)))

------------------------------------------------------------------------
-- 5. Weights from outside. If all rows of a tuple weigh the same, the tuple weighs 2^hidden times that.

weight-of : (w j : Nat) (σ : Store w) (r : Row w j) → (Val w → Nat) → Val j → Nat
weight-of w j σ r weight v = total weight (extensions w j σ r v)

times : Nat → Nat → Nat
times zero    k = 0
times (suc n) k = k + times n k

equal-weights : (w j : Nat) (σ : Store w) (r : Row w j) (weight : Val w → Nat) (v : Val j) (k : Nat) → ((c : Val (hidden w j σ r)) → weight (extension w j σ r v c) ≡ k)
              → weight-of w j σ r weight v ≡ times (twice^ (hidden w j σ r)) k
equal-weights w j σ r weight v k h = trans (go (every (hidden w j σ r))) (cong (λ n → times n k) (every-size (hidden w j σ r)))
  where
  go : (cs : List (Val (hidden w j σ r))) → total weight (map (extension w j σ r v) cs) ≡ times (size cs) k
  go []       = refl
  go (c ∷ cs) = add (h c) (go cs)
